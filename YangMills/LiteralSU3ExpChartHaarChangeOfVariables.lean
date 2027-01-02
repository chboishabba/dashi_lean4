import YangMills.LiteralSU3ExpChartHaarLowerBound
import YangMills.LiteralSU3FiniteCubeTaylorChain

/-!
# SU(3) Exponential-Chart Haar-to-Lebesgue Change of Variables

Inhabits `SU3ExpChartHaarChangeOfVariables r` for `0 < r` and `r ≤ 1 / 6` by proving:
1. `NormedSpace.exp` on `SU3Op` has explicit power-series Fréchet derivative
   `∑' n, (n! : ℂ)⁻¹ • ∑ i < n, A^(n - 1 - i) * B * A^i`, and `su3ExpChart` is `HasStrictFDerivAt`.
2. On `‖su3ToOp (su3HermMatrix v)‖ < π / 3` (which holds for all `v ∈ su3LogCoords '' su3ClassCostBall r`
   when `r ≤ 1 / 6`), the left-trivialized differential `su3LeftTrivializedDExp v` is injective
   (hence a linear equivalence on `Fin 8 → ℝ`) by spectral diagonalization of `su3HermMatrix v`
   and `|λ_j - λ_k| < 2π / 3 < 2π`.
3. By `Unitary.openPartialHomeomorph` and `HasStrictFDerivAt.toOpenPartialHomeomorph`,
   `x ↦ su3LogCoords (g * su3ExpChart x)` is locally `C¹` with invertible derivative on
   `{x ∈ V | g * su3ExpChart x ∈ su3ClassCostBall r}`.
4. By `lintegral_image_eq_lintegral_abs_det_fderiv_mul`, right-invariance of compact Haar measure
   `compactGroupNativeHaar SU3Matrix`, and Tonelli's theorem, the pushforward of Haar measure
   restricted to `su3ClassCostBall r` under `su3LogCoords` is absolutely continuous with respect to
   8D Lebesgue `volume`.
5. Radon-Nikodym (`Measure.withDensity_rnDeriv_eq`) then yields `haar_restrict_eq_map`.

## Source Attribution
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
  2nd ed., Graduate Texts in Mathematics 222, Springer, 2015,
  DOI `10.1007/978-3-319-13467-3` (differential of the matrix exponential and Haar density).
- Mathlib `MeasureTheory.Function.Jacobian`, `MeasureTheory.Measure.Decomposition.RadonNikodym`,
  `Analysis.CStarAlgebra.Unitary.Connected`, and `Analysis.Normed.Algebra.Exponential`.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators Topology
open MeasureTheory NormedSpace ContinuousLinearMap

section ExpDerivAndInvertibility

private lemma su3_exp_hasStrictFDerivAt (A : SU3Op) :
    ∃ f' : SU3Op →L[ℂ] SU3Op, HasStrictFDerivAt (NormedSpace.exp : SU3Op → SU3Op) f' A := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  have ha : AnalyticAt ℂ (NormedSpace.exp : SU3Op → SU3Op) A := exp_analytic A
  rcases ha with ⟨p, hp⟩
  exact ⟨_, hp.hasStrictFDerivAt⟩

private lemma su3_hasDerivAt_add_smul_pow (A B : SU3Op) (n : ℕ) (t : ℂ) :
    HasDerivAt (fun z : ℂ => (A + z • B) ^ n)
      (∑ i ∈ Finset.range n, (A + t • B) ^ i * B * (A + t • B) ^ (n - 1 - i)) t := by
  induction n with
  | zero =>
    simpa using hasDerivAt_const t (1 : SU3Op)
  | succ n ih =>
    have hlin : HasDerivAt (fun z : ℂ => A + z • B) B t := by
      simpa using ((hasDerivAt_id t).smul_const B).const_add A
    have hmul := ih.mul hlin
    simp only [pow_succ]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hsub : n - i = (n - 1 - i) + 1 := by omega
    rw [hsub, pow_succ, mul_assoc, mul_assoc]

private lemma su3_exp_add_smul_hasDerivAt (A B : SU3Op) :
    HasDerivAt (fun z : ℂ => NormedSpace.exp (A + z • B))
      (∑' n : ℕ, (n.factorial : ℂ)⁻¹ •
        (∑ i ∈ Finset.range n, A ^ i * B * A ^ (n - 1 - i))) 0 := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  let R : ℝ := ‖A‖ + ‖B‖ + 1
  have hR : 0 < R := by positivity
  let f : ℕ → ℂ → SU3Op := fun n z => (n.factorial : ℂ)⁻¹ • (A + z • B) ^ n
  let f' : ℕ → ℂ → SU3Op := fun n z =>
    (n.factorial : ℂ)⁻¹ •
      (∑ i ∈ Finset.range n, (A + z • B) ^ i * B * (A + z • B) ^ (n - 1 - i))
  let u : ℕ → ℝ := fun n => (n.factorial : ℝ)⁻¹ * (n : ℝ) * (R ^ (n - 1) * ‖B‖)
  have hu : Summable u := by
    have hrx : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * R ^ k) := by
      simpa [Real.norm_of_nonneg hR.le, smul_eq_mul] using
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) R)
    rw [← summable_nat_add_iff 1]
    refine (hrx.mul_right ‖B‖).congr fun k => ?_
    dsimp [u]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hf : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (f n) (f' n z) z := by
    intro n z _
    exact (su3_hasDerivAt_add_smul_pow A B n z).const_smul ((n.factorial : ℂ)⁻¹)
  have hf' : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f' n z‖ ≤ u n := by
    intro n z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hAz : ‖A + z • B‖ ≤ R := by
      calc ‖A + z • B‖ ≤ ‖A‖ + ‖z • B‖ := norm_add_le _ _
        _ = ‖A‖ + ‖z‖ * ‖B‖ := by rw [norm_smul]
        _ ≤ ‖A‖ + 1 * ‖B‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))
        _ ≤ R := by dsimp [R]; linarith
    dsimp [f', u]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ i ∈ Finset.range n, (A + z • B) ^ i * B * (A + z • B) ^ (n - 1 - i)‖ ≤
        (n : ℝ) * (R ^ (n - 1) * ‖B‖) := by
      calc ‖∑ i ∈ Finset.range n, (A + z • B) ^ i * B * (A + z • B) ^ (n - 1 - i)‖
          ≤ ∑ i ∈ Finset.range n, ‖(A + z • B) ^ i * B * (A + z • B) ^ (n - 1 - i)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, R ^ (n - 1) * ‖B‖ := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            have h1 : ‖(A + z • B) ^ i * B * (A + z • B) ^ (n - 1 - i)‖ ≤
                ‖(A + z • B) ^ i‖ * ‖B‖ * ‖(A + z • B) ^ (n - 1 - i)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            have hp1 : ‖(A + z • B) ^ i‖ ≤ R ^ i := by
              rcases Nat.eq_zero_or_pos i with h0 | hpos
              · simp [h0]
              · exact (norm_pow_le' _ hpos).trans (pow_le_pow_left₀ (norm_nonneg _) hAz _)
            have hp2 : ‖(A + z • B) ^ (n - 1 - i)‖ ≤ R ^ (n - 1 - i) := by
              rcases Nat.eq_zero_or_pos (n - 1 - i) with h0 | hpos
              · simp [h0]
              · exact (norm_pow_le' _ hpos).trans (pow_le_pow_left₀ (norm_nonneg _) hAz _)
            have hexp : i + (n - 1 - i) = n - 1 := by omega
            calc ‖(A + z • B) ^ i * B * (A + z • B) ^ (n - 1 - i)‖
                ≤ ‖(A + z • B) ^ i‖ * ‖B‖ * ‖(A + z • B) ^ (n - 1 - i)‖ := h1
              _ ≤ R ^ i * ‖B‖ * R ^ (n - 1 - i) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hp1 (norm_nonneg B)) hp2
                    (norm_nonneg _) (by positivity)
              _ = R ^ (i + (n - 1 - i)) * ‖B‖ := by rw [pow_add]; ring
              _ = R ^ (n - 1) * ‖B‖ := by rw [hexp]
        _ = (n : ℝ) * (R ^ (n - 1) * ‖B‖) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (n.factorial : ℝ)⁻¹ *
          ‖∑ i ∈ Finset.range n, (A + z • B) ^ i * B * (A + z • B) ^ (n - 1 - i)‖
        ≤ (n.factorial : ℝ)⁻¹ * ((n : ℝ) * (R ^ (n - 1) * ‖B‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (n.factorial : ℝ)⁻¹ * (n : ℝ) * (R ^ (n - 1) * ‖B‖) := by ring
  have hf0 : Summable (fun n => f n 0) := by
    dsimp [f]
    simpa [zero_smul ℂ B] using (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) A).of_norm
  have h := hasDerivAt_tsum_of_isPreconnected hu (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
    (convex_ball (0 : ℂ) 1).isPreconnected hf hf' (Metric.mem_ball_self zero_lt_one) hf0
    (Metric.mem_ball_self zero_lt_one)
  have hfun : (fun z => ∑' n : ℕ, f n z) = (fun z => NormedSpace.exp (A + z • B)) := by
    funext z
    rw [NormedSpace.exp_eq_tsum ℂ]
  simpa [f', hfun, zero_smul ℂ B] using h

private lemma cov_basis_vec_norm (j : Fin 3) :
    ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin 3))‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : (∑ i : Fin 3, ‖(Pi.single j (1 : ℂ) : Fin 3 → ℂ) i‖ ^ 2) = 1 := by
    fin_cases j <;> simp [Fin.sum_univ_three]
  rw [hsum, Real.sqrt_one]

private lemma cov_entry_norm_le_op_norm (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    ‖M i j‖ ≤ ‖su3ToOp M‖ := by
  let ej : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := cov_basis_vec_norm j
  have hact : (su3ToOp M ej) i = M i j := by
    simp [ej, Matrix.ofLp_toEuclideanCLM, Matrix.col_apply]
  have h1 : ‖M i j‖ ^ 2 ≤ ‖su3ToOp M ej‖ ^ 2 := by
    rw [← hact, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ)]
    exact Finset.single_le_sum (f := fun k => ‖(su3ToOp M ej) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖su3ToOp M ej‖ ≤ ‖su3ToOp M‖ := by
    simpa [hej] using (su3ToOp M).le_opNorm ej
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2))

private def su3ExpHermOp (u : Fin 8 → ℝ) : SU3Op :=
  Complex.I • su3ToOp (su3HermMatrix u)

private lemma su3_expHermOp_sub (u₁ u₂ : Fin 8 → ℝ) :
    su3ExpHermOp (u₁ - u₂) = su3ExpHermOp u₁ - su3ExpHermOp u₂ := by
  dsimp [su3ExpHermOp]; rw [map_sub, map_sub, smul_sub]

private lemma su3_expHermOp_smul (c : ℝ) (u : Fin 8 → ℝ) :
    su3ExpHermOp (c • u) = (c : ℂ) • su3ExpHermOp u := by
  dsimp [su3ExpHermOp]
  have hH : su3HermMatrix (c • u) = (c : ℂ) • su3HermMatrix u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su3HermMatrix]
  rw [hH, map_smul, smul_comm]

private lemma su3_expHermOp_norm_le (w : Fin 8 → ℝ) :
    ‖su3ExpHermOp w‖ ≤ 5 * ‖w‖ := by
  have hB : ∀ k : Fin 8, |w k| ≤ ‖w‖ := fun k => norm_le_pi_norm w k
  have hfrob : su3FrobeniusSq (su3HermMatrix w) ≤ 18 * ‖w‖ ^ 2 :=
    su3_herm_matrix_frobenius_sq_le w hB
  have hop : ‖su3ToOp (su3HermMatrix w)‖ ^ 2 ≤ (5 * ‖w‖) ^ 2 := by
    calc ‖su3ToOp (su3HermMatrix w)‖ ^ 2 ≤ su3FrobeniusSq (su3HermMatrix w) :=
          su3_op_norm_sq_le_frobenius_sq _
      _ ≤ 18 * ‖w‖ ^ 2 := hfrob
      _ ≤ (5 * ‖w‖) ^ 2 := by nlinarith [sq_nonneg ‖w‖]
  have hle : ‖su3ToOp (su3HermMatrix w)‖ ≤ 5 * ‖w‖ := le_of_sq_le_sq hop (by positivity)
  dsimp [su3ExpHermOp]
  rwa [norm_smul, Complex.norm_I, one_mul]

private lemma su3_expHermOp_continuous : Continuous su3ExpHermOp := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / 5, by positivity, fun w hw => ?_⟩
  rw [dist_eq_norm] at hw ⊢
  rw [← su3_expHermOp_sub]
  calc ‖su3ExpHermOp (w - u)‖ ≤ 5 * ‖w - u‖ := su3_expHermOp_norm_le (w - u)
    _ < 5 * (ε / 5) := by linarith
    _ = ε := by ring

private lemma su3_expChart_op_eq' (u : Fin 8 → ℝ) :
    su3ToOp (su3ExpChart u).1 = NormedSpace.exp (su3ExpHermOp u) := by
  unfold su3ExpChart
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

private lemma su3_toOp_symm_norm_le (T : SU3Op) :
    ‖fun i j => su3ToOp.symm T i j‖ ≤ ‖T‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg T)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg T)]
  intro j
  have h := su3ToOp.apply_symm_apply T
  simpa [h] using cov_entry_norm_le_op_norm (su3ToOp.symm T) i j

private def su3ExpChartDF (f' : SU3Op →L[ℂ] SU3Op) : (Fin 8 → ℝ) →L[ℝ] (Fin 3 → Fin 3 → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun w i j => su3ToOp.symm (f' (su3ExpHermOp w)) i j
      map_add' := fun w₁ w₂ => by
        ext i j
        have h : su3ExpHermOp (w₁ + w₂) = su3ExpHermOp w₁ + su3ExpHermOp w₂ := by
          dsimp [su3ExpHermOp]; rw [map_add, map_add, smul_add]
        rw [h, map_add, map_add]
      map_smul' := fun c w => by
        ext i j
        rw [su3_expHermOp_smul, map_smul]
        have h : su3ToOp.symm ((c : ℂ) • f' (su3ExpHermOp w)) =
            (c : ℂ) • su3ToOp.symm (f' (su3ExpHermOp w)) := map_smul _ _ _
        rw [h]; rfl }
    (‖f'‖ * 5)
    (fun w => by
      change ‖fun i j => su3ToOp.symm (f' (su3ExpHermOp w)) i j‖ ≤ (‖f'‖ * 5) * ‖w‖
      calc ‖fun i j => su3ToOp.symm (f' (su3ExpHermOp w)) i j‖
          ≤ ‖f' (su3ExpHermOp w)‖ := su3_toOp_symm_norm_le _
        _ ≤ ‖f'‖ * ‖su3ExpHermOp w‖ := f'.le_opNorm _
        _ ≤ ‖f'‖ * (5 * ‖w‖) := mul_le_mul_of_nonneg_left (su3_expHermOp_norm_le w) (norm_nonneg f')
        _ = (‖f'‖ * 5) * ‖w‖ := by ring)

private lemma su3_expChart_mat_hasStrictFDerivAt (v : Fin 8 → ℝ) :
    ∃ df : (Fin 8 → ℝ) →L[ℝ] (Fin 3 → Fin 3 → ℂ),
      HasStrictFDerivAt (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) df v := by
  obtain ⟨f', hf'⟩ := su3_exp_hasStrictFDerivAt (su3ExpHermOp v)
  refine ⟨su3ExpChartDF f', ?_⟩
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hf'_ev := (Asymptotics.isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp hf'))
    (c := c / 5) (by positivity)
  have hcont : Filter.Tendsto (fun p : (Fin 8 → ℝ) × (Fin 8 → ℝ) => (su3ExpHermOp p.1, su3ExpHermOp p.2))
      (𝓝 (v, v)) (𝓝 (su3ExpHermOp v, su3ExpHermOp v)) :=
    (su3_expHermOp_continuous.prodMap su3_expHermOp_continuous).continuousAt
  refine (hcont.eventually hf'_ev).mono fun p hp => ?_
  have h1 : (su3ExpChart p.1).1 = su3ToOp.symm (NormedSpace.exp (su3ExpHermOp p.1)) := by
    rw [← su3_expChart_op_eq' p.1, StarAlgEquiv.symm_apply_apply]
  have h2 : (su3ExpChart p.2).1 = su3ToOp.symm (NormedSpace.exp (su3ExpHermOp p.2)) := by
    rw [← su3_expChart_op_eq' p.2, StarAlgEquiv.symm_apply_apply]
  have h_eq : (fun i j => (su3ExpChart p.1).1 i j) - (fun i j => (su3ExpChart p.2).1 i j) -
      su3ExpChartDF f' (p.1 - p.2) =
      fun i j => su3ToOp.symm (NormedSpace.exp (su3ExpHermOp p.1) -
        NormedSpace.exp (su3ExpHermOp p.2) - f' (su3ExpHermOp (p.1 - p.2))) i j := by
    ext i j
    have h3 : (su3ExpChartDF f') p.1 i j - (su3ExpChartDF f') p.2 i j =
        su3ToOp.symm (f' (su3ExpHermOp (p.1 - p.2))) i j := by
      have hsub : (su3ExpChartDF f') p.1 - (su3ExpChartDF f') p.2 =
          (su3ExpChartDF f') (p.1 - p.2) := (map_sub (su3ExpChartDF f') p.1 p.2).symm
      rw [← Matrix.sub_apply]
      change ((su3ExpChartDF f') p.1 - (su3ExpChartDF f') p.2) i j = _
      rw [hsub]
      rfl
    simp only [Pi.sub_apply, h1, h2, map_sub, Matrix.sub_apply, h3]
  rw [h_eq]
  calc ‖fun i j => su3ToOp.symm (NormedSpace.exp (su3ExpHermOp p.1) -
          NormedSpace.exp (su3ExpHermOp p.2) - f' (su3ExpHermOp (p.1 - p.2))) i j‖
      ≤ ‖NormedSpace.exp (su3ExpHermOp p.1) - NormedSpace.exp (su3ExpHermOp p.2) -
          f' (su3ExpHermOp (p.1 - p.2))‖ := su3_toOp_symm_norm_le _
    _ = ‖NormedSpace.exp (su3ExpHermOp p.1) - NormedSpace.exp (su3ExpHermOp p.2) -
          f' (su3ExpHermOp p.1 - su3ExpHermOp p.2)‖ := by rw [su3_expHermOp_sub]
    _ ≤ (c / 5) * ‖su3ExpHermOp p.1 - su3ExpHermOp p.2‖ := hp
    _ = (c / 5) * ‖su3ExpHermOp (p.1 - p.2)‖ := by rw [su3_expHermOp_sub]
    _ ≤ (c / 5) * (5 * ‖p.1 - p.2‖) :=
        mul_le_mul_of_nonneg_left (su3_expHermOp_norm_le (p.1 - p.2)) (by positivity)
    _ = c * ‖p.1 - p.2‖ := by ring

private lemma su3_toOp_mat_norm_le (M : Fin 3 → Fin 3 → ℂ) :
    ‖su3ToOp (Matrix.of M)‖ ≤ 3 * ‖M‖ := by
  have h : ‖su3ToOp (Matrix.of M)‖ ^ 2 ≤ (3 * ‖M‖) ^ 2 := by
    have hfrob : su3FrobeniusSq (Matrix.of M) ≤ 9 * ‖M‖ ^ 2 := by
      unfold su3FrobeniusSq
      have hle : ∀ i j : Fin 3, (Matrix.of M i j).re ^ 2 + (Matrix.of M i j).im ^ 2 ≤ ‖M‖ ^ 2 := fun i j => by
        have hns : (Matrix.of M i j).re ^ 2 + (Matrix.of M i j).im ^ 2 = ‖M i j‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          change (M i j).re ^ 2 + (M i j).im ^ 2 = (M i j).re * (M i j).re + (M i j).im * (M i j).im
          ring
        rw [hns]
        have h1 : ‖M i j‖ ≤ ‖M‖ := (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ∑ i : Fin 3, ∑ j : Fin 3, ((Matrix.of M i j).re ^ 2 + (Matrix.of M i j).im ^ 2)
          ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖M‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
        _ = 9 * ‖M‖ ^ 2 := by simp [Finset.sum_const]; ring
    calc ‖su3ToOp (Matrix.of M)‖ ^ 2 ≤ su3FrobeniusSq (Matrix.of M) :=
          su3_op_norm_sq_le_frobenius_sq _
      _ ≤ 9 * ‖M‖ ^ 2 := hfrob
      _ = (3 * ‖M‖) ^ 2 := by ring
  exact le_of_sq_le_sq h (by positivity)

private lemma su3_expChart_dir_deriv (v w : Fin 8 → ℝ) :
    su3ToOp (Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w)) =
      ∑' n : ℕ, (n.factorial : ℂ)⁻¹ •
        (∑ i ∈ Finset.range n, (su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)) := by
  obtain ⟨df, hdf⟩ := su3_expChart_mat_hasStrictFDerivAt v
  have hfderiv : fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v = df :=
    hdf.hasFDerivAt.fderiv
  rw [hfderiv]
  have h0 : HasDerivAt (fun t : ℝ => v + t • w) w (0 : ℝ) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    simpa using h
  have hline : HasDerivAt (fun t : ℝ => fun i j => (su3ExpChart (v + t • w)).1 i j) (df w) (0 : ℝ) := by
    have hdf0 : HasFDerivAt (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) df (v + (0 : ℝ) • w) := by
      simpa using hdf.hasFDerivAt
    have h1 := hdf0.comp_hasDerivAt (0 : ℝ) h0
    simpa using h1
  let L : SU3Op := ∑' n : ℕ, (n.factorial : ℂ)⁻¹ •
    (∑ i ∈ Finset.range n, (su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i))
  have h2_op : HasDerivAt (fun z : ℂ => NormedSpace.exp (su3ExpHermOp v + z • su3ExpHermOp w)) L (0 : ℂ) :=
    su3_exp_add_smul_hasDerivAt (su3ExpHermOp v) (su3ExpHermOp w)
  have h2_mat : HasDerivAt (fun t : ℝ => fun i j => (su3ExpChart (v + t • w)).1 i j)
      (fun i j => su3ToOp.symm L i j) (0 : ℝ) := by
    rw [hasDerivAt_iff_isLittleO]
    have h2_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp h2_op)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h2_ev := h2_o (c := c) hc
    have hcont : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt
    refine (hcont.eventually h2_ev).mono fun t ht => ?_
    have h_op_t : su3ToOp (su3ExpChart (v + t • w)).1 =
        NormedSpace.exp (su3ExpHermOp v + (t : ℂ) • su3ExpHermOp w) := by
      rw [su3_expChart_op_eq']
      congr 1
      have hadd : su3ExpHermOp (v + t • w) = su3ExpHermOp v + su3ExpHermOp (t • w) := by
        dsimp [su3ExpHermOp]; rw [map_add, map_add, smul_add]
      rw [hadd, su3_expHermOp_smul]
    have h_op_0 : su3ToOp (su3ExpChart (v + (0 : ℝ) • w)).1 =
        NormedSpace.exp (su3ExpHermOp v + (0 : ℂ) • su3ExpHermOp w) := by
      rw [su3_expChart_op_eq']
      congr 1
      rw [zero_smul ℝ w, zero_smul ℂ (su3ExpHermOp w), add_zero, add_zero]
    have h_mat_eq : (fun i j => (su3ExpChart (v + t • w)).1 i j) -
        (fun i j => (su3ExpChart (v + (0 : ℝ) • w)).1 i j) - t • (fun i j => su3ToOp.symm L i j) =
        fun i j => su3ToOp.symm (NormedSpace.exp (su3ExpHermOp v + (t : ℂ) • su3ExpHermOp w) -
          NormedSpace.exp (su3ExpHermOp v + (0 : ℂ) • su3ExpHermOp w) - (t : ℂ) • L) i j := by
      ext i j
      have ht1 : (su3ExpChart (v + t • w)).1 =
          su3ToOp.symm (NormedSpace.exp (su3ExpHermOp v + (t : ℂ) • su3ExpHermOp w)) := by
        rw [← h_op_t, StarAlgEquiv.symm_apply_apply]
      have ht0 : (su3ExpChart (v + (0 : ℝ) • w)).1 =
          su3ToOp.symm (NormedSpace.exp (su3ExpHermOp v + (0 : ℂ) • su3ExpHermOp w)) := by
        rw [← h_op_0, StarAlgEquiv.symm_apply_apply]
      have hsmul : su3ToOp.symm ((t : ℂ) • L) = (t : ℂ) • su3ToOp.symm L := map_smul _ _ _
      simp only [Pi.sub_apply, Pi.smul_apply, ht1, ht0, map_sub, Matrix.sub_apply, hsmul]
      rfl
    rw [sub_zero, h_mat_eq]
    rw [sub_zero] at ht
    calc ‖fun i j => su3ToOp.symm (NormedSpace.exp (su3ExpHermOp v + (t : ℂ) • su3ExpHermOp w) -
            NormedSpace.exp (su3ExpHermOp v + (0 : ℂ) • su3ExpHermOp w) - (t : ℂ) • L) i j‖
        ≤ ‖NormedSpace.exp (su3ExpHermOp v + (t : ℂ) • su3ExpHermOp w) -
            NormedSpace.exp (su3ExpHermOp v + (0 : ℂ) • su3ExpHermOp w) - (t : ℂ) • L‖ :=
          su3_toOp_symm_norm_le _
      _ ≤ c * ‖(t : ℂ)‖ := ht
      _ = c * ‖t‖ := by rw [Complex.norm_real]
  have huniq : df w = fun i j => su3ToOp.symm L i j := hline.unique h2_mat
  have hmat : Matrix.of (df w) = su3ToOp.symm L := by
    ext i j
    exact congrFun (congrFun huniq i) j
  rw [hmat, StarAlgEquiv.apply_symm_apply]

private lemma su3_expChart_inv_mul_deriv_isSkewHermitian (v w : Fin 8 → ℝ) :
    let D : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w)
    Matrix.conjTranspose ((su3ExpChart v)⁻¹.1 * D) = -((su3ExpChart v)⁻¹.1 * D) := by
  intro D
  obtain ⟨df, hdf⟩ := su3_expChart_mat_hasStrictFDerivAt v
  have hfderiv : fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v = df :=
    hdf.hasFDerivAt.fderiv
  have hD : D = Matrix.of (df w) := by dsimp [D]; rw [hfderiv]
  have h0 : HasDerivAt (fun t : ℝ => v + t • w) w (0 : ℝ) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    simpa using h
  have hline : HasDerivAt (fun t : ℝ => fun i j => (su3ExpChart (v + t • w)).1 i j) (df w) (0 : ℝ) := by
    have hdf0 : HasFDerivAt (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) df (v + (0 : ℝ) • w) := by
      simpa using hdf.hasFDerivAt
    have h1 := hdf0.comp_hasDerivAt (0 : ℝ) h0
    simpa using h1
  have hentry : ∀ i j : Fin 3,
      HasDerivAt (fun t : ℝ => (su3ExpChart (v + t • w)).1 i j) (df w i j) (0 : ℝ) := fun i j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hline i) j
  have hzero_entry : ∀ i j : Fin 3,
      (Matrix.conjTranspose (Matrix.of (df w)) * (su3ExpChart v).1 +
        Matrix.conjTranspose (su3ExpChart v).1 * Matrix.of (df w)) i j = 0 := by
    intro i j
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ k : Fin 3,
          star ((su3ExpChart (v + t • w)).1 k i) * (su3ExpChart (v + t • w)).1 k j)
        (∑ k : Fin 3,
          (star (df w k i) * (su3ExpChart v).1 k j +
            star ((su3ExpChart v).1 k i) * df w k j)) (0 : ℝ) := by
      refine HasDerivAt.sum (u := Finset.univ)
        (A := fun k t => star ((su3ExpChart (v + t • w)).1 k i) * (su3ExpChart (v + t • w)).1 k j)
        (A' := fun k => star (df w k i) * (su3ExpChart v).1 k j +
          star ((su3ExpChart v).1 k i) * df w k j) fun k _ => ?_
      have hk1 : HasDerivAt (fun t : ℝ => star ((su3ExpChart (v + t • w)).1 k i))
          (star (df w k i)) (0 : ℝ) := by
        rw [hasDerivAt_iff_isLittleO (𝕜 := ℝ)]
        have hk_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (hentry k i))
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        refine (hk_o (c := c) hc).mono fun t ht => ?_
        have h_eq : star ((su3ExpChart (v + t • w)).1 k i) -
            star ((su3ExpChart (v + (0 : ℝ) • w)).1 k i) - (t - 0) • star (df w k i) =
            star ((su3ExpChart (v + t • w)).1 k i -
              (su3ExpChart (v + (0 : ℝ) • w)).1 k i - (t - 0) • df w k i) := by
          simp only [star_sub, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [h_eq, norm_star]
        exact ht
      have hk2 := hentry k j
      simpa [zero_smul, add_zero] using hk1.mul hk2
    have hconst : (fun t : ℝ => ∑ k : Fin 3,
        star ((su3ExpChart (v + t • w)).1 k i) * (su3ExpChart (v + t • w)).1 k j) =
        fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
      funext t
      have hu : (Matrix.conjTranspose (su3ExpChart (v + t • w)).1 * (su3ExpChart (v + t • w)).1) i j =
          (1 : Matrix (Fin 3) (Fin 3) ℂ) i j :=
        congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp (su3ExpChart (v + t • w)).prop.1) i) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hu
    rw [hconst] at hsum
    have hz := hsum.unique (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j))
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_add_distrib] using hz
  have hzero : Matrix.conjTranspose (Matrix.of (df w)) * (su3ExpChart v).1 +
      Matrix.conjTranspose (su3ExpChart v).1 * Matrix.of (df w) = 0 := by
    ext i j; exact hzero_entry i j
  have hinv_eq : ((su3ExpChart v)⁻¹).1 = Matrix.conjTranspose (su3ExpChart v).1 := rfl
  have hconj_inv : Matrix.conjTranspose ((su3ExpChart v)⁻¹).1 = (su3ExpChart v).1 := by
    rw [hinv_eq, Matrix.conjTranspose_conjTranspose]
  rw [hD, Matrix.conjTranspose_mul, hconj_inv]
  rw [← hinv_eq] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

private lemma su3_expHermOp_pow_spectral
    {v : Fin 8 → ℝ} (n : ℕ) :
    let hH := su3_herm_matrix_isHermitian v
    let U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
    let lam := hH.eigenvalues
    (su3ExpHermOp v) ^ n =
      su3ToOp (U * Matrix.diagonal (fun j => (Complex.I * (lam j : ℂ)) ^ n) * star U) := by
  intro hH U lam
  have hU_mul : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
  have hU_mul' : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
  have hspec : su3HermMatrix v = U * Matrix.diagonal (Complex.ofReal ∘ lam) * star U := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have h1 : su3ExpHermOp v = su3ToOp (U * Matrix.diagonal (fun j => Complex.I * (lam j : ℂ)) * star U) := by
    dsimp [su3ExpHermOp]
    rw [hspec]
    have hdiag : Complex.I • (U * Matrix.diagonal (Complex.ofReal ∘ lam) * star U) =
        U * Matrix.diagonal (fun j => Complex.I * (lam j : ℂ)) * star U := by
      rw [← smul_mul_assoc Complex.I (U * Matrix.diagonal (Complex.ofReal ∘ lam)) (star U),
        ← mul_smul_comm Complex.I U (Matrix.diagonal (Complex.ofReal ∘ lam))]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [← map_smul, hdiag]
  induction n with
  | zero =>
    simp [Matrix.diagonal_one, hU_mul']
  | succ n ih =>
    rw [pow_succ, ih, h1, ← map_mul]
    congr 1
    calc (U * Matrix.diagonal (fun j => (Complex.I * (lam j : ℂ)) ^ n) * star U) *
          (U * Matrix.diagonal (fun j => Complex.I * (lam j : ℂ)) * star U)
        = U * (Matrix.diagonal (fun j => (Complex.I * (lam j : ℂ)) ^ n) * (star U * U) *
            Matrix.diagonal (fun j => Complex.I * (lam j : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => (Complex.I * (lam j : ℂ)) ^ (n + 1)) * star U := by
          rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          simp [pow_succ]

private def su3SpectralEntryCLM (U : Matrix (Fin 3) (Fin 3) ℂ) (j k : Fin 3) : SU3Op →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T => (star U * su3ToOp.symm T * U) j k
      map_add' := fun T₁ T₂ => by
        simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c T => by
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
    (∑ a : Fin 3, ∑ b : Fin 3, ‖(star U) j a‖ * ‖U b k‖)
    (fun T => by
      change ‖(star U * su3ToOp.symm T * U) j k‖ ≤ _
      have hexp : (star U * su3ToOp.symm T * U) j k =
          ∑ a : Fin 3, ∑ b : Fin 3, (star U) j a * su3ToOp.symm T a b * U b k := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hexp]
      calc ‖∑ a : Fin 3, ∑ b : Fin 3, (star U) j a * su3ToOp.symm T a b * U b k‖
          ≤ ∑ a : Fin 3, ‖∑ b : Fin 3, (star U) j a * su3ToOp.symm T a b * U b k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖(star U) j a * su3ToOp.symm T a b * U b k‖ :=
            Finset.sum_le_sum fun a _ => norm_sum_le _ _
        _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, (‖(star U) j a‖ * ‖U b k‖) * ‖T‖ := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have hT : ‖su3ToOp.symm T a b‖ ≤ ‖T‖ := by
              have h := su3ToOp.apply_symm_apply T
              simpa [h] using cov_entry_norm_le_op_norm (su3ToOp.symm T) a b
            rw [norm_mul, norm_mul]
            calc ‖(star U) j a‖ * ‖su3ToOp.symm T a b‖ * ‖U b k‖
                ≤ ‖(star U) j a‖ * ‖T‖ * ‖U b k‖ := by gcongr
              _ = ‖(star U) j a‖ * ‖U b k‖ * ‖T‖ := by ring
        _ = (∑ a : Fin 3, ∑ b : Fin 3, ‖(star U) j a‖ * ‖U b k‖) * ‖T‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm)

private lemma su3_expChart_spectral {v : Fin 8 → ℝ} :
    let hH := su3_herm_matrix_isHermitian v
    let U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
    let lam := hH.eigenvalues
    (su3ExpChart v).1 =
      U * Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ))) * star U := by
  intro hH U lam
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  have hU_mul : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
  have hU_mul' : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
  have h_eq_conj : star U * (su3ExpChart v).1 * U =
      Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ))) := by
    ext j k
    have h_tsum : su3ToOp (su3ExpChart v).1 =
        ∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (su3ExpHermOp v) ^ n := by
      rw [su3_expChart_op_eq', NormedSpace.exp_eq_tsum ℂ]
    have h_summ : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (su3ExpHermOp v) ^ n) :=
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (su3ExpHermOp v)).of_norm
    have h1 : (star U * (su3ExpChart v).1 * U) j k =
        su3SpectralEntryCLM U j k (su3ToOp (su3ExpChart v).1) := by
      change (star U * (su3ExpChart v).1 * U) j k =
        (star U * su3ToOp.symm (su3ToOp (su3ExpChart v).1) * U) j k
      rw [StarAlgEquiv.symm_apply_apply]
    rw [h1, h_tsum, (su3SpectralEntryCLM U j k).map_tsum h_summ]
    have hterm : ∀ n : ℕ,
        su3SpectralEntryCLM U j k ((n.factorial : ℂ)⁻¹ • (su3ExpHermOp v) ^ n) =
          (n.factorial : ℂ)⁻¹ *
            ((Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n)) j k) := by
      intro n
      change (star U * su3ToOp.symm ((n.factorial : ℂ)⁻¹ • (su3ExpHermOp v) ^ n) * U) j k = _
      rw [map_smul, su3_expHermOp_pow_spectral n, StarAlgEquiv.symm_apply_apply,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      congr 1
      calc (star U * (U * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n) * star U) * U) j k
          = ((star U * U) * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n) * (star U * U)) j k := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n)) j k := by
            rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hterm]
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.diagonal_apply_eq]
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      simp [smul_eq_mul]
    · simp only [Matrix.diagonal_apply_ne _ hjk, mul_zero, tsum_zero]
  calc (su3ExpChart v).1
      = (U * star U) * (su3ExpChart v).1 * (U * star U) := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
    _ = U * (star U * (su3ExpChart v).1 * U) * star U := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ))) * star U := by rw [h_eq_conj]

private lemma su3_exp_neg_spectral {v : Fin 8 → ℝ} :
    let hH := su3_herm_matrix_isHermitian v
    let U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
    let lam := hH.eigenvalues
    (su3ExpChart v)⁻¹.1 =
      U * Matrix.diagonal (fun j => Complex.exp (-Complex.I * (lam j : ℂ))) * star U := by
  intro hH U lam
  have hinv_eq : ((su3ExpChart v)⁻¹).1 = Matrix.conjTranspose (su3ExpChart v).1 := rfl
  rw [hinv_eq, su3_expChart_spectral]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hstar : star U = Matrix.conjTranspose U := rfl
  have hdiag : (Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ)))).conjTranspose =
      Matrix.diagonal (fun j => Complex.exp (-Complex.I * (lam j : ℂ))) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
        ← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij), hij]
  have hstar' : (star U).conjTranspose = U := by
    rw [hstar, Matrix.conjTranspose_conjTranspose]
  rw [hstar', hdiag, ← hstar, Matrix.mul_assoc]

private lemma su3_spectral_series_summable (a b : ℂ) :
    Summable (fun n : ℕ =>
      (n.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) := by
  let R : ℝ := ‖a‖ + ‖b‖ + 1
  have hR : 0 < R := by positivity
  have hrx : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * R ^ k) := by
    simpa [Real.norm_of_nonneg hR.le, smul_eq_mul] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) R)
  have hu : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (n : ℝ) * R ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine hrx.congr fun k => ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  refine Summable.of_norm_bounded hu fun n => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖ ≤ (n : ℝ) * R ^ (n - 1) := by
    calc ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖
        ≤ ∑ i ∈ Finset.range n, ‖a ^ i * b ^ (n - 1 - i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range n, R ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [norm_mul, norm_pow, norm_pow]
          have ha : ‖a‖ ≤ R := by dsimp [R]; linarith [norm_nonneg b]
          have hb : ‖b‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a]
          calc ‖a‖ ^ i * ‖b‖ ^ (n - 1 - i)
              ≤ R ^ i * R ^ (n - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _)
                  (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)
            _ = R ^ (i + (n - 1 - i)) := (pow_add R i (n - 1 - i)).symm
            _ = R ^ (n - 1) := by congr 1; omega
      _ = (n : ℝ) * R ^ (n - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (n.factorial : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖
      ≤ (n.factorial : ℝ)⁻¹ * ((n : ℝ) * R ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (n.factorial : ℝ)⁻¹ * (n : ℝ) * R ^ (n - 1) := by ring

private lemma su3_spectral_series_diag (a : ℂ) :
    Complex.exp (-a) *
      (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range n, a ^ i * a ^ (n - 1 - i)) = 1 := by
  have hterm : ∀ n : ℕ,
      (n.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range n, a ^ i * a ^ (n - 1 - i) =
        (n.factorial : ℂ)⁻¹ * ((n : ℂ) * a ^ (n - 1)) := by
    intro n
    congr 1
    rcases n with _ | m
    · simp
    · have h1 : ∀ i ∈ Finset.range (m + 1), a ^ i * a ^ (m + 1 - 1 - i) = a ^ m := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp
  simp_rw [hterm]
  have hs : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ * ((n : ℂ) * a ^ (n - 1))) := by
    simpa [← hterm] using su3_spectral_series_summable a a
  rw [hs.tsum_eq_zero_add]
  have h0 : ((0 : ℕ).factorial : ℂ)⁻¹ * (((0 : ℕ) : ℂ) * a ^ (0 - 1)) = 0 := by simp
  rw [h0, zero_add]
  have hshift : (∑' m : ℕ, ((m + 1).factorial : ℂ)⁻¹ * (((m + 1 : ℕ) : ℂ) * a ^ (m + 1 - 1))) =
      Complex.exp a := by
    have hcongr : ∀ m : ℕ,
        ((m + 1).factorial : ℂ)⁻¹ * (((m + 1 : ℕ) : ℂ) * a ^ (m + 1 - 1)) =
          (m.factorial : ℂ)⁻¹ * a ^ m := by
      intro m
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      field_simp
    simp_rw [hcongr]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    simp [smul_eq_mul]
  rw [hshift, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma su3_spectral_series_ne_zero {x y : ℝ}
    (hx : |x| < Real.pi / 3) (hy : |y| < Real.pi / 3) :
    Complex.exp (-Complex.I * (x : ℂ)) *
      (∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
        ∑ i ∈ Finset.range n, (Complex.I * (x : ℂ)) ^ i * (Complex.I * (y : ℂ)) ^ (n - 1 - i)) ≠ 0 := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : Complex.exp (-Complex.I * (x : ℂ)) *
        (∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
          ∑ i ∈ Finset.range n, (Complex.I * (x : ℂ)) ^ i * (Complex.I * (x : ℂ)) ^ (n - 1 - i)) = 1 := by
      simpa [neg_mul] using su3_spectral_series_diag (Complex.I * (x : ℂ))
    rw [h1]
    exact one_ne_zero
  · let a : ℂ := Complex.I * (x : ℂ)
    let b : ℂ := Complex.I * (y : ℂ)
    have hab : a - b ≠ 0 := by
      intro h
      apply hxy
      have him := congrArg Complex.im h
      simp [a, b] at him
      linarith
    have hexp_ne : Complex.exp a - Complex.exp b ≠ 0 := by
      intro h
      have heq : Complex.exp (a - b) = 1 := by
        rw [Complex.exp_sub, sub_eq_zero.mp h, div_self (Complex.exp_ne_zero b)]
      rcases Complex.exp_eq_one_iff.mp heq with ⟨m, hm⟩
      have hm_real : x - y = (m : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hm
        simp [a, b] at him
        exact him
      have hdiff_lt : |x - y| < 2 * Real.pi := by
        calc |x - y| ≤ |x| + |y| := abs_sub x y
          _ < Real.pi / 3 + Real.pi / 3 := add_lt_add hx hy
          _ < 2 * Real.pi := by linarith [Real.pi_pos]
      have hm0 : m = 0 := by
        by_contra hne
        have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hge : 2 * Real.pi ≤ |x - y| := by
          rw [hm_real, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
          calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
            _ ≤ |(m : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right habs (by positivity)
        linarith
      apply hxy
      rw [hm0] at hm_real
      simp at hm_real
      linarith
    have hgeom : ∀ n : ℕ, (a - b) * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) = a ^ n - b ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
        have h1 : ∑ i ∈ Finset.range n, a ^ i * b ^ (n - i) =
            b * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hsub : n - i = (n - 1 - i) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [h1, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ih]
        ring
    have hs := su3_spectral_series_summable a b
    have hmul_tsum : (a - b) * (∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
        ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) = Complex.exp a - Complex.exp b := by
      rw [← tsum_mul_left]
      have hterm : ∀ n : ℕ,
          (a - b) * ((n.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) =
            (n.factorial : ℂ)⁻¹ * a ^ n - (n.factorial : ℂ)⁻¹ * b ^ n := fun n => by
        rw [mul_left_comm, hgeom n, mul_sub]
      simp_rw [hterm]
      have hsa : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ * a ^ n) := by
        simpa [smul_eq_mul] using (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) a).of_norm
      have hsb : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ * b ^ n) := by
        simpa [smul_eq_mul] using (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) b).of_norm
      rw [hsa.tsum_sub hsb]
      have ha_exp : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * a ^ n) = Complex.exp a := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]; simp [smul_eq_mul]
      have hb_exp : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * b ^ n) = Complex.exp b := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]; simp [smul_eq_mul]
      rw [ha_exp, hb_exp]
    intro h0
    have h1 : Complex.exp (-a) = 0 ∨
        (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) = 0 := by
      simpa [a, b, neg_mul, mul_eq_zero] using h0
    rcases h1 with hexp0 | hsum0
    · exact Complex.exp_ne_zero (-a) hexp0
    · rw [hsum0, mul_zero] at hmul_tsum
      exact hexp_ne hmul_tsum.symm

/-- On `‖su3ToOp (su3HermMatrix v)‖ < π / 3`, the left-trivialized exponential differential
`su3LeftTrivializedDExp v` is injective (hence a linear isomorphism on `Fin 8 → ℝ`). -/
theorem su3_leftTrivializedDExp_injective
    {v : Fin 8 → ℝ} (hv : ‖su3ToOp (su3HermMatrix v)‖ < Real.pi / 3) :
    Function.Injective (su3LeftTrivializedDExp v) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  let H := su3HermMatrix v
  let hH := su3_herm_matrix_isHermitian v
  let U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  let lam := hH.eigenvalues
  have hU_mul : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
  have hU_mul' : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
  let D : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w)
  let M : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I) • ((su3ExpChart v)⁻¹.1 * D)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp [M]
    have hskew : Matrix.conjTranspose ((su3ExpChart v)⁻¹.1 * D) = -((su3ExpChart v)⁻¹.1 * D) :=
      su3_expChart_inv_mul_deriv_isSkewHermitian v w
    rw [Matrix.conjTranspose_smul, hskew, smul_neg, neg_smul]
    simp
  have h_dir_summ : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ •
      ∑ i ∈ Finset.range n, (su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)) := by
    let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
    let R : ℝ := ‖su3ExpHermOp v‖ + 1
    have hR : 0 < R := by positivity
    have hrx : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * R ^ k) := by
      simpa [Real.norm_of_nonneg hR.le, smul_eq_mul] using
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) R)
    have hu : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (n : ℝ) * (R ^ (n - 1) * ‖su3ExpHermOp w‖)) := by
      rw [← summable_nat_add_iff 1]
      refine (hrx.mul_right ‖su3ExpHermOp w‖).congr fun k => ?_
      rw [Nat.factorial_succ]; push_cast; field_simp
    refine Summable.of_norm_bounded hu fun n => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ i ∈ Finset.range n,
        (su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)‖ ≤
        (n : ℝ) * (R ^ (n - 1) * ‖su3ExpHermOp w‖) := by
      calc ‖∑ i ∈ Finset.range n,
              (su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)‖
          ≤ ∑ i ∈ Finset.range n,
              ‖(su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, R ^ (n - 1) * ‖su3ExpHermOp w‖ := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            have h1 : ‖(su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)‖ ≤
                ‖(su3ExpHermOp v) ^ i‖ * ‖su3ExpHermOp w‖ * ‖(su3ExpHermOp v) ^ (n - 1 - i)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            have hp1 : ‖(su3ExpHermOp v) ^ i‖ ≤ R ^ i := by
              rcases Nat.eq_zero_or_pos i with h0 | hpos
              · simp [h0]
              · exact (norm_pow_le' _ hpos).trans (pow_le_pow_left₀ (norm_nonneg _) (by dsimp [R]; linarith) _)
            have hp2 : ‖(su3ExpHermOp v) ^ (n - 1 - i)‖ ≤ R ^ (n - 1 - i) := by
              rcases Nat.eq_zero_or_pos (n - 1 - i) with h0 | hpos
              · simp [h0]
              · exact (norm_pow_le' _ hpos).trans (pow_le_pow_left₀ (norm_nonneg _) (by dsimp [R]; linarith) _)
            have hexp : i + (n - 1 - i) = n - 1 := by omega
            calc ‖(su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)‖
                ≤ R ^ i * ‖su3ExpHermOp w‖ * R ^ (n - 1 - i) :=
                  h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)) hp2 (norm_nonneg _)
                    (mul_nonneg (pow_nonneg hR.le _) (norm_nonneg _)))
              _ = R ^ (i + (n - 1 - i)) * ‖su3ExpHermOp w‖ := by rw [pow_add]; ring
              _ = R ^ (n - 1) * ‖su3ExpHermOp w‖ := by rw [hexp]
        _ = (n : ℝ) * (R ^ (n - 1) * ‖su3ExpHermOp w‖) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (n.factorial : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n,
            (su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)‖
        ≤ (n.factorial : ℝ)⁻¹ * ((n : ℝ) * (R ^ (n - 1) * ‖su3ExpHermOp w‖)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (n.factorial : ℝ)⁻¹ * (n : ℝ) * (R ^ (n - 1) * ‖su3ExpHermOp w‖) := by ring
  let W := su3HermMatrix w
  let W' : Matrix (Fin 3) (Fin 3) ℂ := star U * (Complex.I • W) * U
  have hD_conj : ∀ j k : Fin 3,
      (star U * D * U) j k =
        (∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
          ∑ i ∈ Finset.range n, (Complex.I * (lam j : ℂ)) ^ i * (Complex.I * (lam k : ℂ)) ^ (n - 1 - i)) *
          W' j k := by
    intro j k
    have h1 : (star U * D * U) j k = su3SpectralEntryCLM U j k (su3ToOp D) := by
      change (star U * D * U) j k = (star U * su3ToOp.symm (su3ToOp D) * U) j k
      rw [StarAlgEquiv.symm_apply_apply]
    rw [h1, su3_expChart_dir_deriv v w, (su3SpectralEntryCLM U j k).map_tsum h_dir_summ]
    have hterm : ∀ n : ℕ,
        su3SpectralEntryCLM U j k ((n.factorial : ℂ)⁻¹ •
          ∑ i ∈ Finset.range n, (su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)) =
          ((n.factorial : ℂ)⁻¹ *
            ∑ i ∈ Finset.range n, (Complex.I * (lam j : ℂ)) ^ i * (Complex.I * (lam k : ℂ)) ^ (n - 1 - i)) *
            W' j k := by
      intro n
      change (star U * su3ToOp.symm ((n.factorial : ℂ)⁻¹ •
        ∑ i ∈ Finset.range n, (su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)) * U) j k = _
      rw [map_smul, map_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_sum, Matrix.sum_mul, Finset.sum_apply, Finset.sum_apply]
      rw [Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h_op_prod : su3ToOp.symm ((su3ExpHermOp v) ^ i * (su3ExpHermOp w) * (su3ExpHermOp v) ^ (n - 1 - i)) =
          (U * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ i) * star U) *
            (Complex.I • W) *
            (U * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ (n - 1 - i)) * star U) := by
        rw [map_mul, map_mul, su3_expHermOp_pow_spectral i, su3_expHermOp_pow_spectral (n - 1 - i),
          StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
        congr 2
        dsimp [su3ExpHermOp]
        rw [map_smul, StarAlgEquiv.symm_apply_apply]
      rw [h_op_prod]
      have hconj_eq : star U *
          ((U * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ i) * star U) *
            (Complex.I • W) *
            (U * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ (n - 1 - i)) * star U)) * U =
          Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ i) * W' *
            Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ (n - 1 - i)) := by
        dsimp [W']
        calc star U *
              ((U * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ i) * star U) *
                (Complex.I • W) *
                (U * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ (n - 1 - i)) * star U)) * U
            = (star U * U) * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ i) *
                (star U * (Complex.I • W) * U) *
                Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ (n - 1 - i)) * (star U * U) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ i) * (star U * (Complex.I • W) * U) *
                Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ (n - 1 - i)) := by
              rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hconj_eq]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq]
      ring
    simp_rw [hterm, tsum_mul_right]
  have hM_conj : ∀ j k : Fin 3,
      (star U * M * U) j k =
        (-Complex.I) * (Complex.exp (-Complex.I * (lam j : ℂ)) *
          (∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
            ∑ i ∈ Finset.range n, (Complex.I * (lam j : ℂ)) ^ i * (Complex.I * (lam k : ℂ)) ^ (n - 1 - i))) *
          W' j k := by
    intro j k
    have hsplit : star U * ((su3ExpChart v)⁻¹.1 * D) * U =
        (star U * (su3ExpChart v)⁻¹.1 * U) * (star U * D * U) := by
      calc star U * ((su3ExpChart v)⁻¹.1 * D) * U
          = star U * (su3ExpChart v)⁻¹.1 * 1 * D * U := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = star U * (su3ExpChart v)⁻¹.1 * (U * star U) * D * U := by
            rw [hU_mul']
        _ = (star U * (su3ExpChart v)⁻¹.1 * U) * (star U * D * U) := by
            simp only [Matrix.mul_assoc]
    have h_inv_diag : star U * (su3ExpChart v)⁻¹.1 * U =
        Matrix.diagonal (fun m => Complex.exp (-Complex.I * (lam m : ℂ))) := by
      rw [su3_exp_neg_spectral]
      calc star U * (U * Matrix.diagonal (fun m => Complex.exp (-Complex.I * (lam m : ℂ))) * star U) * U
          = (star U * U) * Matrix.diagonal (fun m => Complex.exp (-Complex.I * (lam m : ℂ))) * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun m => Complex.exp (-Complex.I * (lam m : ℂ))) := by
            rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    dsimp [M]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hsplit, h_inv_diag]
    have hdiag_mul : (Matrix.diagonal (fun m => Complex.exp (-Complex.I * (lam m : ℂ))) *
        (star U * D * U)) j k =
        Complex.exp (-Complex.I * (lam j : ℂ)) * (star U * D * U) j k := by
      rw [Matrix.mul_apply]
      simp [Matrix.diagonal_apply]
    rw [hdiag_mul, hD_conj j k]
    ring
  have hM_tr : M.trace = 0 := by
    have htr1 : M.trace = (star U * M * U).trace := by
      rw [Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul]
    have htr2 : (star U * M * U).trace = (star U * W * U).trace := by
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hM_conj j j, show Complex.exp (-Complex.I * (lam j : ℂ)) *
          (∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
            ∑ i ∈ Finset.range n, (Complex.I * (lam j : ℂ)) ^ i * (Complex.I * (lam j : ℂ)) ^ (n - 1 - i)) = 1
          from by simpa [neg_mul] using su3_spectral_series_diag (Complex.I * (lam j : ℂ)), mul_one]
      dsimp [W']
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
    have htr3 : (star U * W * U).trace = W.trace := by
      rw [Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul]
    rw [htr1, htr2, htr3]
    exact su3_herm_matrix_trace w
  have hM_zero : M = 0 := by
    have hcoords : su3CoordsOfMatrix M = 0 := hw
    have heq := su3_herm_matrix_coords_eq hM_herm hM_tr
    rw [hcoords, map_zero] at heq
    exact heq.symm
  have h_eig_le : ∀ j : Fin 3, |lam j| ≤ ‖su3ToOp H‖ := fun j => by
    have hspec : H = U * Matrix.diagonal (Complex.ofReal ∘ lam) * star U := by
      have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      exact hs
    have hdiag_eq : Matrix.diagonal (Complex.ofReal ∘ lam) = star U * H * U := by
      calc Matrix.diagonal (Complex.ofReal ∘ lam)
          = (star U * U) * Matrix.diagonal (Complex.ofReal ∘ lam) * (star U * U) := by
            rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
        _ = star U * (U * Matrix.diagonal (Complex.ofReal ∘ lam) * star U) * U := by
            simp only [Matrix.mul_assoc]
        _ = star U * H * U := by rw [← hspec]
    have h1 := cov_entry_norm_le_op_norm (Matrix.diagonal (Complex.ofReal ∘ lam)) j j
    have h2 : ‖su3ToOp (Matrix.diagonal (Complex.ofReal ∘ lam))‖ ≤ ‖su3ToOp H‖ := by
      rw [hdiag_eq, map_mul, map_mul]
      have hU_norm : ‖su3ToOp U‖ ≤ 1 := by
        have hsq : ‖su3ToOp U‖ * ‖su3ToOp U‖ ≤ 1 := by
          rw [← CStarRing.norm_star_mul_self, ← map_star, ← map_mul, hU_mul, map_one, norm_one]
        nlinarith [norm_nonneg (su3ToOp U)]
      have hu1 : ‖su3ToOp (star U)‖ ≤ 1 := by
        rw [map_star]
        have hsq : ‖star (su3ToOp U)‖ * ‖star (su3ToOp U)‖ ≤ 1 := by
          rw [← CStarRing.norm_star_mul_self, star_star, ← map_star, ← map_mul, hU_mul', map_one, norm_one]
        nlinarith [norm_nonneg (star (su3ToOp U))]
      have hu2 : ‖su3ToOp U‖ ≤ 1 := hU_norm
      calc ‖su3ToOp (star U) * su3ToOp H * su3ToOp U‖
          ≤ ‖su3ToOp (star U) * su3ToOp H‖ * ‖su3ToOp U‖ := norm_mul_le _ _
        _ ≤ (‖su3ToOp (star U)‖ * ‖su3ToOp H‖) * ‖su3ToOp U‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * ‖su3ToOp H‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hu1 (norm_nonneg _)) hu2 (norm_nonneg _) (by positivity)
        _ = ‖su3ToOp H‖ := by ring
    simpa [Matrix.diagonal_apply_eq, Complex.norm_real] using h1.trans h2
  have hW'_zero : W' = 0 := by
    ext j k
    have h0 : (star U * M * U) j k = 0 := by rw [hM_zero]; simp
    rw [hM_conj j k] at h0
    have hj_lt : |lam j| < Real.pi / 3 := (h_eig_le j).trans_lt hv
    have hk_lt : |lam k| < Real.pi / 3 := (h_eig_le k).trans_lt hv
    have hc_ne : Complex.exp (-Complex.I * (lam j : ℂ)) *
        (∑' n : ℕ, (n.factorial : ℂ)⁻¹ *
          ∑ i ∈ Finset.range n, (Complex.I * (lam j : ℂ)) ^ i * (Complex.I * (lam k : ℂ)) ^ (n - 1 - i)) ≠ 0 :=
      su3_spectral_series_ne_zero hj_lt hk_lt
    have hI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    rcases mul_eq_zero.mp h0 with hleft | hWjk
    · rcases mul_eq_zero.mp hleft with hI0 | hc0
      · exact absurd hI0 hI_ne
      · exact absurd hc0 hc_ne
    · exact hWjk
  have hW_zero : W = 0 := by
    have h1 : Complex.I • W = U * W' * star U := by
      dsimp [W']
      calc Complex.I • W = (U * star U) * (Complex.I • W) * (U * star U) := by
            rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
        _ = U * (star U * (Complex.I • W) * U) * star U := by simp only [Matrix.mul_assoc]
    rw [hW'_zero, Matrix.mul_zero, Matrix.zero_mul] at h1
    have h2 := congrArg ((-Complex.I) • ·) h1
    simpa [smul_smul, Complex.I_sq] using h2
  have hw_eq : su3CoordsOfMatrix W = w := su3_coords_of_su3_herm_matrix w
  rw [← hw_eq, hW_zero]
  ext k; fin_cases k <;> simp [su3CoordsOfMatrix]

end ExpDerivAndInvertibility

section LocalDiffeomorphismAndAC

private lemma su3_herm_op_norm_le_five_norm (v : Fin 8 → ℝ) :
    ‖su3ToOp (su3HermMatrix v)‖ ≤ 5 * ‖v‖ := by
  simpa [su3ExpHermOp, norm_smul, Complex.norm_I, one_mul] using su3_expHermOp_norm_le v

private def covMatrixToUnitary (U : SU3Matrix) : unitary SU3Op :=
  ⟨su3ToOp U.1, by
    rw [Unitary.mem_iff]
    constructor
    · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff').mp U.prop.1, map_one]
    · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff).mp U.prop.1, map_one]⟩

private lemma cov_unitary_op_norm_le {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : star M * M = 1) :
    ‖su3ToOp M‖ ≤ 1 := by
  have hsq : ‖su3ToOp M‖ * ‖su3ToOp M‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, ← map_star, ← map_mul, hM, map_one, norm_one]
  nlinarith [norm_nonneg (su3ToOp M)]

private lemma cov_hermitian_eig_le {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (j : Fin 3) :
    |hH.eigenvalues j| ≤ ‖su3ToOp H‖ := by
  let V : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  let lam := hH.eigenvalues
  have hV_mul : star V * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
  have hV_mul' : V * star V = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
  have hspec : H = V * Matrix.diagonal (Complex.ofReal ∘ lam) * star V := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hdiag_eq : Matrix.diagonal (Complex.ofReal ∘ lam) = star V * H * V := by
    calc Matrix.diagonal (Complex.ofReal ∘ lam)
        = (star V * V) * Matrix.diagonal (Complex.ofReal ∘ lam) * (star V * V) := by
          rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
      _ = star V * (V * Matrix.diagonal (Complex.ofReal ∘ lam) * star V) * V := by
          simp only [Matrix.mul_assoc]
      _ = star V * H * V := by rw [← hspec]
  have h1 := cov_entry_norm_le_op_norm (Matrix.diagonal (Complex.ofReal ∘ lam)) j j
  have hV_norm : ‖su3ToOp V‖ ≤ 1 := cov_unitary_op_norm_le hV_mul
  have hv1 : ‖su3ToOp (star V)‖ ≤ 1 := cov_unitary_op_norm_le (by simpa using hV_mul')
  have h2 : ‖su3ToOp (Matrix.diagonal (Complex.ofReal ∘ lam))‖ ≤ ‖su3ToOp H‖ := by
    rw [hdiag_eq, map_mul, map_mul]
    calc ‖su3ToOp (star V) * su3ToOp H * su3ToOp V‖
        ≤ ‖su3ToOp (star V) * su3ToOp H‖ * ‖su3ToOp V‖ := norm_mul_le _ _
      _ ≤ (‖su3ToOp (star V)‖ * ‖su3ToOp H‖) * ‖su3ToOp V‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖su3ToOp H‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)) hV_norm (norm_nonneg _)
            (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖su3ToOp H‖ := by ring
  simpa [Matrix.diagonal_apply_eq, Complex.norm_real] using h1.trans h2

private lemma cov_small_hermitian_trace_zero
    (U : SU3Matrix) (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian)
    (hH_op : ‖su3ToOp H‖ < Real.pi / 3)
    (hU_eq : U.1 = su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp H))) :
    H.trace = 0 := by
  let V := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  let lam := hH.eigenvalues
  have hV_mul : star V * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
  have hV_mul' : V * star V = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
  have hspec : H = V * Matrix.diagonal (Complex.ofReal ∘ lam) * star V := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have h_tr_lam : H.trace = ((∑ i : Fin 3, lam i : ℝ) : ℂ) := by
    rw [hspec, Matrix.trace_mul_cycle, hV_mul, Matrix.one_mul]
    simp [Matrix.trace_diagonal]
  have h_exp_spec : su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp H)) =
      V * Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ))) * star V := by
    let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
    have h_eq_conj : star V * su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp H)) * V =
        Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ))) := by
      ext j k
      have h_tsum : NormedSpace.exp (Complex.I • su3ToOp H) =
          ∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (Complex.I • su3ToOp H) ^ n := by
        rw [NormedSpace.exp_eq_tsum ℂ]
      have h_summ : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (Complex.I • su3ToOp H) ^ n) :=
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (Complex.I • su3ToOp H)).of_norm
      have h1 : (star V * su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp H)) * V) j k =
          su3SpectralEntryCLM V j k (NormedSpace.exp (Complex.I • su3ToOp H)) := rfl
      rw [h1, h_tsum, (su3SpectralEntryCLM V j k).map_tsum h_summ]
      have hpow : ∀ n : ℕ, (Complex.I • su3ToOp H) ^ n =
          su3ToOp (V * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n) * star V) := by
        intro n
        induction n with
        | zero => simp [Matrix.diagonal_one, hV_mul']
        | succ n ih =>
          rw [pow_succ, ih]
          have h1' : Complex.I • su3ToOp H =
              su3ToOp (V * Matrix.diagonal (fun m => Complex.I * (lam m : ℂ)) * star V) := by
            rw [hspec]
            have hd : Complex.I • (V * Matrix.diagonal (Complex.ofReal ∘ lam) * star V) =
                V * Matrix.diagonal (fun m => Complex.I * (lam m : ℂ)) * star V := by
              rw [← smul_mul_assoc Complex.I (V * Matrix.diagonal (Complex.ofReal ∘ lam)) (star V),
                ← mul_smul_comm Complex.I V (Matrix.diagonal (Complex.ofReal ∘ lam))]
              congr 2; ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal, hab]
            rw [← map_smul, hd]
          rw [h1', ← map_mul]
          congr 1
          calc (V * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n) * star V) *
                (V * Matrix.diagonal (fun m => Complex.I * (lam m : ℂ)) * star V)
              = V * (Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n) * (star V * V) *
                  Matrix.diagonal (fun m => Complex.I * (lam m : ℂ))) * star V := by
                simp only [Matrix.mul_assoc]
            _ = V * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ (n + 1)) * star V := by
                rw [hV_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                simp [pow_succ]
      have hterm : ∀ n : ℕ,
          su3SpectralEntryCLM V j k ((n.factorial : ℂ)⁻¹ • (Complex.I • su3ToOp H) ^ n) =
            (n.factorial : ℂ)⁻¹ *
              ((Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n)) j k) := by
        intro n
        change (star V * su3ToOp.symm ((n.factorial : ℂ)⁻¹ • (Complex.I • su3ToOp H) ^ n) * V) j k = _
        rw [map_smul, hpow n, StarAlgEquiv.symm_apply_apply,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        congr 1
        calc (star V * (V * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n) * star V) * V) j k
            = ((star V * V) * Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n) * (star V * V)) j k := by
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun m => (Complex.I * (lam m : ℂ)) ^ n)) j k := by
              rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
      simp_rw [hterm]
      by_cases hjk : j = k
      · subst hjk
        simp only [Matrix.diagonal_apply_eq]
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
        simp [smul_eq_mul]
      · simp only [Matrix.diagonal_apply_ne _ hjk, mul_zero, tsum_zero]
    calc su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp H))
        = (V * star V) * su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp H)) * (V * star V) := by
          rw [hV_mul', Matrix.one_mul, Matrix.mul_one]
      _ = V * (star V * su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp H)) * V) * star V := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ))) * star V := by
          rw [h_eq_conj]
  have hdet_one : Complex.exp (Complex.I * ((∑ i : Fin 3, lam i : ℝ) : ℂ)) = 1 := by
    have hdetU : U.1.det = 1 := U.prop.2
    rw [hU_eq, h_exp_spec, Matrix.det_mul, Matrix.det_mul, mul_assoc,
      mul_comm (Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ)))).det (star V).det,
      ← mul_assoc, ← Matrix.det_mul, hV_mul', Matrix.det_one, one_mul, Matrix.det_diagonal,
      ← Complex.exp_sum] at hdetU
    simpa [Finset.mul_sum] using hdetU
  rcases Complex.exp_eq_one_iff.mp hdet_one with ⟨m, hm⟩
  have hm_real : ∑ i : Fin 3, lam i = (m : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    simpa using him
  have h_eig_le : ∀ j : Fin 3, |lam j| ≤ ‖su3ToOp H‖ := cov_hermitian_eig_le hH
  have hsum_abs : |∑ i : Fin 3, lam i| < Real.pi := by
    calc |∑ i : Fin 3, lam i| ≤ ∑ i : Fin 3, |lam i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, ‖su3ToOp H‖ := Finset.sum_le_sum fun i _ => h_eig_le i
      _ = 3 * ‖su3ToOp H‖ := by simp [Finset.sum_const]
      _ < 3 * (Real.pi / 3) := by linarith
      _ = Real.pi := by ring
  have hm0 : m = 0 := by
    by_contra hne
    have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hge : 2 * Real.pi ≤ |∑ i : Fin 3, lam i| := by
      rw [hm_real, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
        _ ≤ |(m : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right habs (by positivity)
    linarith [Real.pi_pos]
  rw [h_tr_lam, hm_real, hm0, Int.cast_zero, zero_mul, Complex.ofReal_zero]

private lemma su3_logCoords_op_norm_lt_pi_div_three
    {U : SU3Matrix} (hU : U ∈ su3ClassCostBall ((1 : ℝ) / 6)) :
    ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ < Real.pi / 3 := by
  have hfrob : su3FrobeniusSq (U.1 - 1) < 1 := by
    have hcost : su3ClassCost U < 1 / 6 := hU
    rw [su3_frobenius_sq_sub_one_eq_six_class_cost]
    linarith
  let u : unitary SU3Op := covMatrixToUnitary U
  have hu_norm_sq : ‖(u : SU3Op) - 1‖ ^ 2 < 1 := by
    have h1 : (u : SU3Op) - 1 = su3ToOp (U.1 - 1) := by
      simp [u, covMatrixToUnitary, map_sub, map_one]
    rw [h1]
    exact (su3_op_norm_sq_le_frobenius_sq (U.1 - 1)).trans_lt hfrob
  have hu_norm_lt_one : ‖(u : SU3Op) - 1‖ < 1 := by
    nlinarith [norm_nonneg ((u : SU3Op) - 1)]
  have hu_norm_lt_two : ‖(u : SU3Op) - 1‖ < 2 := hu_norm_lt_one.trans (by norm_num)
  let x : selfAdjoint SU3Op := Unitary.argSelfAdjoint u
  have hx_cos : 2 * (1 - Real.cos ‖(x : SU3Op)‖) = ‖(u : SU3Op) - 1‖ ^ 2 := by
    have h := Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint hu_norm_lt_two
    rwa [AddSubgroupClass.coe_norm] at h
  have hcos_gt : (1 : ℝ) / 2 < Real.cos ‖(x : SU3Op)‖ := by linarith
  have hx_le_pi : ‖(x : SU3Op)‖ ≤ Real.pi := by
    have h := Unitary.norm_argSelfAdjoint_le_pi u
    rwa [AddSubgroupClass.coe_norm] at h
  have hx_lt_pi_div_three : ‖(x : SU3Op)‖ < Real.pi / 3 := by
    by_contra hge
    have hle : Real.pi / 3 ≤ ‖(x : SU3Op)‖ := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, Real.cos_pi_div_three] at hcos_gt; linarith
    · have hcos_lt : Real.cos ‖(x : SU3Op)‖ < Real.cos (Real.pi / 3) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hx_le_pi hlt
      rw [Real.cos_pi_div_three] at hcos_lt; linarith
  let H : Matrix (Fin 3) (Fin 3) ℂ := su3ToOp.symm (x : SU3Op)
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    dsimp [H]
    rw [← map_star, x.prop.star_eq]
  have hH_op : ‖su3ToOp H‖ < Real.pi / 3 := by
    dsimp [H]
    rwa [StarAlgEquiv.apply_symm_apply]
  have h_trace : H.trace = 0 := by
    have hx_exp : selfAdjoint.expUnitary x = u := expUnitary_argSelfAdjoint hu_norm_lt_two
    have hU_eq : U.1 = su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp H)) := by
      have hx_op : (x : SU3Op) = su3ToOp H := by dsimp [H]; exact (StarAlgEquiv.apply_symm_apply _ _).symm
      have h_exp : ((selfAdjoint.expUnitary x : unitary SU3Op) : SU3Op) =
          NormedSpace.exp (Complex.I • su3ToOp H) := by
        change NormedSpace.exp (Complex.I • (x : SU3Op)) = _
        rw [hx_op]
      rw [← h_exp, hx_exp]
      dsimp [u, covMatrixToUnitary]
      exact (StarAlgEquiv.symm_apply_apply su3ToOp U.1).symm
    exact cov_small_hermitian_trace_zero U H hH hH_op hU_eq
  have hHermEq : su3HermMatrix (su3CoordsOfMatrix H) = H := su3_herm_matrix_coords_eq hH h_trace
  change ‖su3ToOp (su3HermMatrix (su3CoordsOfMatrix H))‖ < Real.pi / 3
  rw [hHermEq]
  exact hH_op

private lemma su3_logCoords_continuousOn :
    ContinuousOn su3LogCoords (su3ClassCostBall ((1 : ℝ) / 6)) := by
  have h_arg : ContinuousOn (fun U : SU3Matrix =>
      ((Unitary.argSelfAdjoint (covMatrixToUnitary U) : selfAdjoint SU3Op) : SU3Op))
      (su3ClassCostBall ((1 : ℝ) / 6)) := by
    have h_map : Set.MapsTo covMatrixToUnitary (su3ClassCostBall ((1 : ℝ) / 6))
        (Unitary.openPartialHomeomorph (A := SU3Op)).source := by
      intro U hU
      have hfrob : su3FrobeniusSq (U.1 - 1) < 1 := by
        have hcost : su3ClassCost U < 1 / 6 := hU
        rw [su3_frobenius_sq_sub_one_eq_six_class_cost]
        linarith
      have h1 : ((covMatrixToUnitary U : unitary SU3Op) : SU3Op) - 1 = su3ToOp (U.1 - 1) := by
        simp [covMatrixToUnitary, map_sub, map_one]
      have hnorm : ‖((covMatrixToUnitary U : unitary SU3Op) : SU3Op) - 1‖ < 2 := by
        have hsq : ‖((covMatrixToUnitary U : unitary SU3Op) : SU3Op) - 1‖ ^ 2 < 1 := by
          rw [h1]; exact (su3_op_norm_sq_le_frobenius_sq (U.1 - 1)).trans_lt hfrob
        have hlt1 : ‖((covMatrixToUnitary U : unitary SU3Op) : SU3Op) - 1‖ < 1 := by
          nlinarith [norm_nonneg (((covMatrixToUnitary U : unitary SU3Op) : SU3Op) - 1)]
        linarith
      simpa [Unitary.openPartialHomeomorph, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hnorm
    have h_u_cont : Continuous covMatrixToUnitary := by
      refine Continuous.subtype_mk ?_ _
      have h_toOp_cont : Continuous (fun M : Fin 3 → Fin 3 → ℂ => su3ToOp (Matrix.of M)) := by
        rw [Metric.continuous_iff]
        intro M ε hε
        refine ⟨ε / 3, by positivity, fun N hN => ?_⟩
        rw [dist_eq_norm] at hN ⊢
        have hdiff : su3ToOp (Matrix.of N) - su3ToOp (Matrix.of M) = su3ToOp (Matrix.of (N - M)) := by
          rw [← map_sub]; rfl
        rw [hdiff]
        calc ‖su3ToOp (Matrix.of (N - M))‖ ≤ 3 * ‖N - M‖ := su3_toOp_mat_norm_le _
          _ < 3 * (ε / 3) := mul_lt_mul_of_pos_left hN (by norm_num)
          _ = ε := by ring
      exact h_toOp_cont.comp continuous_subtype_val
    exact continuous_subtype_val.comp_continuousOn
      ((Unitary.openPartialHomeomorph (A := SU3Op)).continuousOn_toFun.comp h_u_cont.continuousOn h_map)
  have h_mat : ContinuousOn (fun U : SU3Matrix =>
      fun i j => su3ToOp.symm ((Unitary.argSelfAdjoint (covMatrixToUnitary U) : selfAdjoint SU3Op) : SU3Op) i j)
      (su3ClassCostBall ((1 : ℝ) / 6)) := by
    have h_symm_cont : Continuous (fun T : SU3Op => fun i j => su3ToOp.symm T i j) := by
      rw [Metric.continuous_iff]
      intro T ε hε
      refine ⟨ε, hε, fun S hS => ?_⟩
      rw [dist_eq_norm] at hS ⊢
      have hdiff : (fun i j => su3ToOp.symm S i j) - (fun i j => su3ToOp.symm T i j) =
          fun i j => su3ToOp.symm (S - T) i j := by
        ext i j; simp [map_sub]
      rw [hdiff]
      exact (su3_toOp_symm_norm_le (S - T)).trans_lt hS
    exact h_symm_cont.comp_continuousOn h_arg
  change ContinuousOn (fun U : SU3Matrix => su3CoordsOfMatrix (Matrix.of (fun i j =>
    su3ToOp.symm ((Unitary.argSelfAdjoint (covMatrixToUnitary U) : selfAdjoint SU3Op) : SU3Op) i j)))
    (su3ClassCostBall ((1 : ℝ) / 6))
  rw [continuousOn_pi]
  intro k
  fin_cases k <;> dsimp [su3CoordsOfMatrix] <;> fun_prop

private lemma su3_classCostBall_logCoords_open {r : ℝ} (hr_le : r ≤ 1 / 6) :
    IsOpen (su3LogCoords '' su3ClassCostBall r) := by
  have hsub : su3ClassCostBall r ⊆ su3ClassCostBall ((1 : ℝ) / 6) :=
    fun U hU => lt_of_lt_of_le hU hr_le
  have heq : su3LogCoords '' su3ClassCostBall r =
      {v : Fin 8 → ℝ | ‖su3ToOp (su3HermMatrix v)‖ < Real.pi} ∩
        su3ExpChart ⁻¹' su3ClassCostBall r := by
    ext v
    constructor
    · rintro ⟨U, hU, rfl⟩
      refine ⟨?_, ?_⟩
      · exact (su3_logCoords_op_norm_lt_pi_div_three (hsub hU)).trans (by linarith [Real.pi_pos])
      · rw [Set.mem_preimage, (su3_expChart_su3LogCoords_eq (hsub hU)).1]
        exact hU
    · rintro ⟨hv_norm, hv_ball⟩
      refine ⟨su3ExpChart v, hv_ball, su3_logCoords_su3ExpChart_eq hv_norm⟩
  rw [heq]
  have hopen1 : IsOpen {v : Fin 8 → ℝ | ‖su3ToOp (su3HermMatrix v)‖ < Real.pi} := by
    refine isOpen_lt ?_ continuous_const
    rw [Metric.continuous_iff]
    intro v ε hε
    refine ⟨ε / 5, by positivity, fun w hw => ?_⟩
    rw [Real.dist_eq]
    have h1 : |‖su3ToOp (su3HermMatrix w)‖ - ‖su3ToOp (su3HermMatrix v)‖| ≤
        ‖su3ToOp (su3HermMatrix w) - su3ToOp (su3HermMatrix v)‖ :=
      abs_norm_sub_norm_le _ _
    have h2 : ‖su3ToOp (su3HermMatrix w) - su3ToOp (su3HermMatrix v)‖ =
        ‖su3ToOp (su3HermMatrix (w - v))‖ := by
      rw [← map_sub, ← map_sub]
    calc |‖su3ToOp (su3HermMatrix w)‖ - ‖su3ToOp (su3HermMatrix v)‖|
        ≤ ‖su3ToOp (su3HermMatrix (w - v))‖ := h1.trans_eq h2
      _ ≤ 5 * ‖w - v‖ := su3_herm_op_norm_le_five_norm (w - v)
      _ < 5 * (ε / 5) := by rw [← dist_eq_norm]; linarith
      _ = ε := by ring
  have h_exp_cont : Continuous su3ExpChart := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    rw [Metric.continuous_iff]
    intro v ε hε
    refine ⟨ε / 5, by positivity, fun w hw => ?_⟩
    have hB : ∀ k : Fin 8, |(w - v) k| ≤ dist w v := fun k => by
      change |w k - v k| ≤ dist w v
      rw [← Real.dist_eq]
      exact dist_le_pi_dist w v k
    have hop : ‖su3ToOp ((su3ExpChart w).1 - (su3ExpChart v).1)‖ ≤ 5 * dist w v :=
      (su3_expChart_op_norm_sub_le w v).trans (by
        have := su3_herm_op_norm_le_five_norm (w - v)
        have hnw : ‖w - v‖ ≤ dist w v := by
          rw [pi_norm_le_iff_of_nonneg dist_nonneg]
          exact hB
        linarith)
    have hentry : ‖((su3ExpChart w).1 - (su3ExpChart v).1) i j‖ ≤
        ‖su3ToOp ((su3ExpChart w).1 - (su3ExpChart v).1)‖ :=
      cov_entry_norm_le_op_norm _ i j
    rw [dist_eq_norm]
    calc ‖(su3ExpChart w).1 i j - (su3ExpChart v).1 i j‖
        ≤ 5 * dist w v := hentry.trans hop
      _ < 5 * (ε / 5) := by linarith
      _ = ε := by ring
  exact hopen1.inter ((isOpen_su3_class_cost_ball r).preimage h_exp_cont)

private noncomputable def su3CoordsCLM : (Fin 3 → Fin 3 → ℂ) →L[ℝ] (Fin 8 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => su3CoordsOfMatrix (Matrix.of M)
      map_add' := fun M₁ M₂ => by
        ext k; fin_cases k <;> simp [su3CoordsOfMatrix]
      map_smul' := fun c M => by
        ext k; fin_cases k <;> simp [su3CoordsOfMatrix] }

private noncomputable def su3LeftMulCLM (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (Fin 3 → Fin 3 → ℂ) →L[ℝ] (Fin 3 → Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i j => ((-Complex.I) • (A * Matrix.of M)) i j
      map_add' := fun M₁ M₂ => by
        ext i j
        change ((-Complex.I) • (A * (Matrix.of M₁ + Matrix.of M₂))) i j = _
        rw [Matrix.mul_add, smul_add]
      map_smul' := fun c M => by
        ext i j
        change ((-Complex.I) • (A * ((c : ℂ) • Matrix.of M))) i j = _
        rw [Matrix.mul_smul, smul_comm (-Complex.I) (c : ℂ)]
        simp [Complex.real_smul] }

private lemma su3_leftTrivialized_chart_hasStrictFDerivAt
    (v₀ : Fin 8 → ℝ) (hv₀ : ‖su3ToOp (su3HermMatrix v₀)‖ < Real.pi / 3) :
    ∃ E : (Fin 8 → ℝ) ≃L[ℝ] (Fin 8 → ℝ),
      HasStrictFDerivAt
        (fun v : Fin 8 → ℝ =>
          su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v₀)⁻¹.1 * (su3ExpChart v).1)))
        (E : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) v₀ := by
  obtain ⟨df, hdf⟩ := su3_expChart_mat_hasStrictFDerivAt v₀
  have hcomp : HasStrictFDerivAt
      (fun v : Fin 8 → ℝ =>
        su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v₀)⁻¹.1 * (su3ExpChart v).1)))
      (su3CoordsCLM.comp ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).comp df)) v₀ :=
    (su3CoordsCLM.hasStrictFDerivAt.comp _ ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).hasStrictFDerivAt.comp _ hdf))
  have hlin_eq : (su3CoordsCLM.comp ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).comp df) :
      (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = su3LeftTrivializedDExp v₀ := by
    ext w k
    have hfderiv : fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v₀ = df :=
      hdf.hasFDerivAt.fderiv
    dsimp [su3LeftTrivializedDExp, su3CoordsCLM, su3LeftMulCLM]
    rw [hfderiv]
    rfl
  have hinj : Function.Injective (su3CoordsCLM.comp ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).comp df)) := by
    change Function.Injective (su3CoordsCLM.comp ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).comp df) :
      (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))
    rw [hlin_eq]
    exact su3_leftTrivializedDExp_injective hv₀
  let e : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) :=
    LinearEquiv.ofInjectiveEndo _ hinj
  let E : (Fin 8 → ℝ) ≃L[ℝ] (Fin 8 → ℝ) := e.toContinuousLinearEquiv
  refine ⟨E, ?_⟩
  convert hcomp using 1

private lemma su3_leftTrivialized_chart_hasStrictFDerivAt_exact
    (v₀ : Fin 8 → ℝ) (hv₀ : ‖su3ToOp (su3HermMatrix v₀)‖ < Real.pi / 3) :
    ∃ E : (Fin 8 → ℝ) ≃L[ℝ] (Fin 8 → ℝ),
      (E : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = su3LeftTrivializedDExp v₀ ∧
      HasStrictFDerivAt
        (fun v : Fin 8 → ℝ =>
          su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v₀)⁻¹.1 * (su3ExpChart v).1)))
        (E : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) v₀ := by
  obtain ⟨df, hdf⟩ := su3_expChart_mat_hasStrictFDerivAt v₀
  have hcomp : HasStrictFDerivAt
      (fun v : Fin 8 → ℝ =>
        su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v₀)⁻¹.1 * (su3ExpChart v).1)))
      (su3CoordsCLM.comp ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).comp df)) v₀ :=
    (su3CoordsCLM.hasStrictFDerivAt.comp _ ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).hasStrictFDerivAt.comp _ hdf))
  have hlin_eq : (su3CoordsCLM.comp ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).comp df) :
      (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = su3LeftTrivializedDExp v₀ := by
    ext w k
    have hfderiv : fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v₀ = df :=
      hdf.hasFDerivAt.fderiv
    dsimp [su3LeftTrivializedDExp, su3CoordsCLM, su3LeftMulCLM]
    rw [hfderiv]
    rfl
  have hinj : Function.Injective (su3CoordsCLM.comp ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).comp df)) := by
    change Function.Injective (su3CoordsCLM.comp ((su3LeftMulCLM (su3ExpChart v₀)⁻¹.1).comp df) :
      (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))
    rw [hlin_eq]
    exact su3_leftTrivializedDExp_injective hv₀
  let e : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) :=
    LinearEquiv.ofInjectiveEndo _ hinj
  let E : (Fin 8 → ℝ) ≃L[ℝ] (Fin 8 → ℝ) := e.toContinuousLinearEquiv
  have hE_eq : (E : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = su3LeftTrivializedDExp v₀ := by
    apply LinearMap.ext
    intro w
    rw [← hlin_eq]
    dsimp [E, e]
  refine ⟨E, hE_eq, ?_⟩
  convert hcomp using 1

private lemma su3_left_mul_expChart_hasFDerivAt
    (g : SU3Matrix) {r : ℝ} (hr_le : r ≤ 1 / 6)
    {x₀ : Fin 8 → ℝ} (hx₀ : x₀ ∈ Metric.ball (0 : Fin 8 → ℝ) (1 / 10))
    (hgx₀ : g * su3ExpChart x₀ ∈ su3ClassCostBall r) :
    ∃ L : (Fin 8 → ℝ) ≃L[ℝ] (Fin 8 → ℝ),
      HasFDerivAt (fun x : Fin 8 → ℝ => su3LogCoords (g * su3ExpChart x))
        (L : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) x₀ := by
  have hsub : su3ClassCostBall r ⊆ su3ClassCostBall ((1 : ℝ) / 6) :=
    fun U hU => lt_of_lt_of_le hU hr_le
  let h₀ : SU3Matrix := g * su3ExpChart x₀
  let v₀ : Fin 8 → ℝ := su3LogCoords h₀
  have hv₀_norm : ‖su3ToOp (su3HermMatrix v₀)‖ < Real.pi / 3 :=
    su3_logCoords_op_norm_lt_pi_div_three (hsub hgx₀)
  have hx₀_norm : ‖su3ToOp (su3HermMatrix x₀)‖ < Real.pi / 3 := by
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    have h1 : ‖su3ToOp (su3HermMatrix x₀)‖ ≤ 5 * ‖x₀‖ := su3_herm_op_norm_le_five_norm x₀
    have h2 : (1 : ℝ) / 2 < Real.pi / 3 := by linarith [Real.pi_gt_three]
    linarith
  let P : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun v =>
    su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v₀)⁻¹.1 * (su3ExpChart v).1))
  let R : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x =>
    su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart x₀)⁻¹.1 * (su3ExpChart x).1))
  obtain ⟨E_v₀, hP⟩ := su3_leftTrivialized_chart_hasStrictFDerivAt v₀ hv₀_norm
  obtain ⟨E_x₀, hR⟩ := su3_leftTrivialized_chart_hasStrictFDerivAt x₀ hx₀_norm
  let Q : (Fin 8 → ℝ) → (Fin 8 → ℝ) := hP.localInverse P E_v₀ v₀
  have hQ : HasStrictFDerivAt Q (E_v₀.symm : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) (P v₀) :=
    hP.to_localInverse
  have hQP : ∀ᶠ v in 𝓝 v₀, Q (P v) = v := hP.eventually_left_inverse
  have hmul_cont : Continuous (fun x : Fin 8 → ℝ => g * su3ExpChart x) :=
    continuous_const.mul su3_expChart_continuous
  have h_in_ball : ∀ᶠ x in 𝓝 x₀, g * su3ExpChart x ∈ su3ClassCostBall ((1 : ℝ) / 6) :=
    (hmul_cont.continuousAt.preimage_mem_nhds ((isOpen_su3_class_cost_ball (1 / 6)).mem_nhds (hsub hgx₀)))
  have h_phi_cont : ContinuousAt (fun x : Fin 8 → ℝ => su3LogCoords (g * su3ExpChart x)) x₀ :=
    ContinuousAt.comp (f := fun x : Fin 8 → ℝ => g * su3ExpChart x) (g := su3LogCoords)
      (su3_logCoords_continuousOn.continuousAt
        ((isOpen_su3_class_cost_ball (1 / 6)).mem_nhds (hsub hgx₀)))
      hmul_cont.continuousAt
  have h_QP_phi : ∀ᶠ x in 𝓝 x₀, Q (P (su3LogCoords (g * su3ExpChart x))) = su3LogCoords (g * su3ExpChart x) :=
    h_phi_cont.eventually hQP
  have h_eq_QR : ∀ᶠ x in 𝓝 x₀, su3LogCoords (g * su3ExpChart x) = Q (R x) := by
    filter_upwards [h_in_ball, h_QP_phi] with x hx_ball hx_QP
    have hexp_eq : su3ExpChart (su3LogCoords (g * su3ExpChart x)) = g * su3ExpChart x :=
      (su3_expChart_su3LogCoords_eq hx_ball).1
    have hv₀_eq : su3ExpChart v₀ = g * su3ExpChart x₀ :=
      (su3_expChart_su3LogCoords_eq (hsub hgx₀)).1
    have hP_eq_R : P (su3LogCoords (g * su3ExpChart x)) = R x := by
      dsimp [P, R]
      rw [hexp_eq, hv₀_eq, mul_inv_rev]
      congr 2
      change ((su3ExpChart x₀)⁻¹.1 * g⁻¹.1) * (g.1 * (su3ExpChart x).1) =
        (su3ExpChart x₀)⁻¹.1 * (su3ExpChart x).1
      have hg_inv : g⁻¹.1 * g.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp g.prop.1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc g⁻¹.1 g.1, hg_inv, Matrix.one_mul]
    rw [← hx_QP, hP_eq_R]
  have hPR0 : R x₀ = P v₀ := by
    have hv₀_eq : su3ExpChart v₀ = g * su3ExpChart x₀ :=
      (su3_expChart_su3LogCoords_eq (hsub hgx₀)).1
    dsimp [P, R]
    rw [hv₀_eq]
    have h1 : (su3ExpChart x₀)⁻¹.1 * (su3ExpChart x₀).1 = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (su3ExpChart x₀).prop.1
    have h2 : (g * su3ExpChart x₀)⁻¹.1 * (g * su3ExpChart x₀).1 = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (g * su3ExpChart x₀).prop.1
    rw [h1, h2]
  have hQ' : HasStrictFDerivAt Q (E_v₀.symm : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) (R x₀) := by
    rwa [hPR0]
  have hcomp := (hQ'.comp x₀ hR).hasFDerivAt.congr_of_eventuallyEq h_eq_QR
  refine ⟨E_x₀.trans E_v₀.symm, ?_⟩
  convert hcomp using 1

private lemma su3_left_mul_expChart_hasFDerivAt_exact
    (g : SU3Matrix) {r : ℝ} (hr_le : r ≤ 1 / 6)
    {x₀ : Fin 8 → ℝ} (hx₀ : x₀ ∈ Metric.ball (0 : Fin 8 → ℝ) (1 / 10))
    (hgx₀ : g * su3ExpChart x₀ ∈ su3ClassCostBall r) :
    ∃ (E_x₀ E_v₀ : (Fin 8 → ℝ) ≃L[ℝ] (Fin 8 → ℝ)),
      (E_x₀ : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = su3LeftTrivializedDExp x₀ ∧
      (E_v₀ : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) =
        su3LeftTrivializedDExp (su3LogCoords (g * su3ExpChart x₀)) ∧
      HasFDerivAt (fun x : Fin 8 → ℝ => su3LogCoords (g * su3ExpChart x))
        ((E_x₀.trans E_v₀.symm : (Fin 8 → ℝ) ≃L[ℝ] (Fin 8 → ℝ)) :
          (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) x₀ := by
  have hsub : su3ClassCostBall r ⊆ su3ClassCostBall ((1 : ℝ) / 6) :=
    fun U hU => lt_of_lt_of_le hU hr_le
  let h₀ : SU3Matrix := g * su3ExpChart x₀
  let v₀ : Fin 8 → ℝ := su3LogCoords h₀
  have hv₀_norm : ‖su3ToOp (su3HermMatrix v₀)‖ < Real.pi / 3 :=
    su3_logCoords_op_norm_lt_pi_div_three (hsub hgx₀)
  have hx₀_norm : ‖su3ToOp (su3HermMatrix x₀)‖ < Real.pi / 3 := by
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    have h1 : ‖su3ToOp (su3HermMatrix x₀)‖ ≤ 5 * ‖x₀‖ := su3_herm_op_norm_le_five_norm x₀
    have h2 : (1 : ℝ) / 2 < Real.pi / 3 := by linarith [Real.pi_gt_three]
    linarith
  let P : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun v =>
    su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v₀)⁻¹.1 * (su3ExpChart v).1))
  let R : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x =>
    su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart x₀)⁻¹.1 * (su3ExpChart x).1))
  obtain ⟨E_v₀, hE_v₀, hP⟩ := su3_leftTrivialized_chart_hasStrictFDerivAt_exact v₀ hv₀_norm
  obtain ⟨E_x₀, hE_x₀, hR⟩ := su3_leftTrivialized_chart_hasStrictFDerivAt_exact x₀ hx₀_norm
  let Q : (Fin 8 → ℝ) → (Fin 8 → ℝ) := hP.localInverse P E_v₀ v₀
  have hQ : HasStrictFDerivAt Q (E_v₀.symm : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) (P v₀) :=
    hP.to_localInverse
  have hQP : ∀ᶠ v in 𝓝 v₀, Q (P v) = v := hP.eventually_left_inverse
  have hmul_cont : Continuous (fun x : Fin 8 → ℝ => g * su3ExpChart x) :=
    continuous_const.mul su3_expChart_continuous
  have h_in_ball : ∀ᶠ x in 𝓝 x₀, g * su3ExpChart x ∈ su3ClassCostBall ((1 : ℝ) / 6) :=
    (hmul_cont.continuousAt.preimage_mem_nhds ((isOpen_su3_class_cost_ball (1 / 6)).mem_nhds (hsub hgx₀)))
  have h_phi_cont : ContinuousAt (fun x : Fin 8 → ℝ => su3LogCoords (g * su3ExpChart x)) x₀ :=
    ContinuousAt.comp (f := fun x : Fin 8 → ℝ => g * su3ExpChart x) (g := su3LogCoords)
      (su3_logCoords_continuousOn.continuousAt
        ((isOpen_su3_class_cost_ball (1 / 6)).mem_nhds (hsub hgx₀)))
      hmul_cont.continuousAt
  have h_QP_phi : ∀ᶠ x in 𝓝 x₀, Q (P (su3LogCoords (g * su3ExpChart x))) = su3LogCoords (g * su3ExpChart x) :=
    h_phi_cont.eventually hQP
  have h_eq_QR : ∀ᶠ x in 𝓝 x₀, su3LogCoords (g * su3ExpChart x) = Q (R x) := by
    filter_upwards [h_in_ball, h_QP_phi] with x hx_ball hx_QP
    have hexp_eq : su3ExpChart (su3LogCoords (g * su3ExpChart x)) = g * su3ExpChart x :=
      (su3_expChart_su3LogCoords_eq hx_ball).1
    have hv₀_eq : su3ExpChart v₀ = g * su3ExpChart x₀ :=
      (su3_expChart_su3LogCoords_eq (hsub hgx₀)).1
    have hP_eq_R : P (su3LogCoords (g * su3ExpChart x)) = R x := by
      dsimp [P, R]
      rw [hexp_eq, hv₀_eq, mul_inv_rev]
      congr 2
      change ((su3ExpChart x₀)⁻¹.1 * g⁻¹.1) * (g.1 * (su3ExpChart x).1) =
        (su3ExpChart x₀)⁻¹.1 * (su3ExpChart x).1
      have hg_inv : g⁻¹.1 * g.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp g.prop.1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc g⁻¹.1 g.1, hg_inv, Matrix.one_mul]
    rw [← hx_QP, hP_eq_R]
  have hPR0 : R x₀ = P v₀ := by
    have hv₀_eq : su3ExpChart v₀ = g * su3ExpChart x₀ :=
      (su3_expChart_su3LogCoords_eq (hsub hgx₀)).1
    dsimp [P, R]
    rw [hv₀_eq]
    have h1 : (su3ExpChart x₀)⁻¹.1 * (su3ExpChart x₀).1 = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (su3ExpChart x₀).prop.1
    have h2 : (g * su3ExpChart x₀)⁻¹.1 * (g * su3ExpChart x₀).1 = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (g * su3ExpChart x₀).prop.1
    rw [h1, h2]
  have hQ' : HasStrictFDerivAt Q (E_v₀.symm : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)) (R x₀) := by
    rwa [hPR0]
  have hcomp := (hQ'.comp x₀ hR).hasFDerivAt.congr_of_eventuallyEq h_eq_QR
  refine ⟨E_x₀, E_v₀, hE_x₀, hE_v₀, ?_⟩
  convert hcomp using 1

private lemma su3_compact_haar_mul_right_invariant (g : SU3Matrix) :
    Measure.map (· * g)
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix) =
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix) := by
  let μ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  haveI : Measure.IsMulLeftInvariant μ :=
    ⟨fun a => compact_group_native_haar_left_invariant SU3Matrix a⟩
  let ν : Measure SU3Matrix := Measure.map (· * g) μ
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (continuous_mul_right g).measurable.aemeasurable
  haveI : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun a => ?_⟩
    dsimp [ν]
    rw [Measure.map_map (continuous_mul_left a).measurable (continuous_mul_right g).measurable]
    have hcomp : (fun x : SU3Matrix => a * x) ∘ (fun x : SU3Matrix => x * g) =
        (fun x : SU3Matrix => x * g) ∘ (fun x : SU3Matrix => a * x) := by
      funext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map (continuous_mul_right g).measurable (continuous_mul_left a).measurable,
      MeasureTheory.map_mul_left_eq_self μ a]
  exact compact_group_left_invariant_probability_unique ν μ

private lemma su3_logCoords_indicator_measurable :
    Measurable (letI := Classical.propDecidable;
      Set.indicator (su3ClassCostBall ((1 : ℝ) / 6)) su3LogCoords) := by
  classical
  have hopen : IsOpen (su3ClassCostBall ((1 : ℝ) / 6)) := isOpen_su3_class_cost_ball (1 / 6)
  exact ContinuousOn.measurable_piecewise su3_logCoords_continuousOn continuous_zero.continuousOn
    hopen.measurableSet

/-! Public same-object export for downstream chart-weight consumers.  The
indicator is the measurable representative used on the chart ball; no global
measurability of the logarithm outside that ball is asserted. -/
theorem su3_logCoords_indicator_measurable_public :
    Measurable (letI := Classical.propDecidable;
      Set.indicator (su3ClassCostBall ((1 : ℝ) / 6)) su3LogCoords) := by
  exact su3_logCoords_indicator_measurable

/-! Public restricted-measurability export used by the collar fibre.  This
statement is deliberately restricted to the chart ball; it does not assert
global measurability of `su3LogCoords`. -/
theorem su3_logCoords_aemeasurable_on_ball_public
    {r : ℝ} (hr_le : r ≤ 1 / 6)
    (μ : Measure SU3Matrix) :
    AEMeasurable su3LogCoords (μ.restrict (su3ClassCostBall r)) := by
  exact su3_logCoords_aemeasurable_on_ball hr_le μ

private lemma su3_logCoords_aemeasurable_on_ball {r : ℝ} (hr_le : r ≤ 1 / 6)
    (μ : Measure SU3Matrix) :
    AEMeasurable su3LogCoords (μ.restrict (su3ClassCostBall r)) := by
  classical
  refine su3_logCoords_indicator_measurable.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (isOpen_su3_class_cost_ball r).measurableSet] with U hU
  have hU' : U ∈ su3ClassCostBall ((1 : ℝ) / 6) := lt_of_lt_of_le hU hr_le
  exact Set.indicator_of_mem hU' su3LogCoords

private lemma su3_expChart_image_eq_preimage_inter {r : ℝ} (hr_le : r ≤ 1 / 6)
    (E : Set (Fin 8 → ℝ)) :
    letI := Classical.propDecidable
    su3ExpChart '' (E ∩ (su3LogCoords '' su3ClassCostBall r)) =
      su3ClassCostBall r ∩ ((su3ClassCostBall ((1 : ℝ) / 6)).indicator su3LogCoords) ⁻¹' E := by
  classical
  have hsub : su3ClassCostBall r ⊆ su3ClassCostBall ((1 : ℝ) / 6) :=
    fun U hU => lt_of_lt_of_le hU hr_le
  ext U
  constructor
  · rintro ⟨v, ⟨hvE, ⟨V, hV, rfl⟩⟩, rfl⟩
    rw [(su3_expChart_su3LogCoords_eq (hsub hV)).1]
    refine ⟨hV, ?_⟩
    rw [Set.mem_preimage, Set.indicator_of_mem (hsub hV)]
    exact hvE
  · rintro ⟨hUr, hUE⟩
    rw [Set.mem_preimage, Set.indicator_of_mem (hsub hUr)] at hUE
    refine ⟨su3LogCoords U, ⟨hUE, ⟨U, hUr, rfl⟩⟩, (su3_expChart_su3LogCoords_eq (hsub hUr)).1⟩

private lemma su3_expChart_image_measurableSet {r : ℝ} (hr_le : r ≤ 1 / 6)
    {E : Set (Fin 8 → ℝ)} (hE : MeasurableSet E) :
    MeasurableSet (su3ExpChart '' (E ∩ (su3LogCoords '' su3ClassCostBall r))) := by
  classical
  rw [su3_expChart_image_eq_preimage_inter hr_le E]
  exact (isOpen_su3_class_cost_ball r).measurableSet.inter (su3_logCoords_indicator_measurable hE)

private lemma su3_haar_map_logCoords_apply {r : ℝ} (hr_le : r ≤ 1 / 6)
    {E : Set (Fin 8 → ℝ)} (hE : MeasurableSet E) :
    Measure.map su3LogCoords
        (((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix).restrict
          (su3ClassCostBall r)) E =
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
        (su3ExpChart '' (E ∩ (su3LogCoords '' su3ClassCostBall r))) := by
  classical
  let μ₀ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let f : SU3Matrix → (Fin 8 → ℝ) := (su3ClassCostBall ((1 : ℝ) / 6)).indicator su3LogCoords
  have hf_meas : Measurable f := su3_logCoords_indicator_measurable
  have hf_ae : f =ᵐ[μ₀.restrict (su3ClassCostBall r)] su3LogCoords := by
    filter_upwards [ae_restrict_mem (isOpen_su3_class_cost_ball r).measurableSet] with U hU
    exact Set.indicator_of_mem (a := U) (s := su3ClassCostBall ((1 : ℝ) / 6))
      (lt_of_lt_of_le hU hr_le) su3LogCoords
  rw [Measure.map_congr hf_ae.symm, Measure.map_apply hf_meas hE,
    Measure.restrict_apply (hf_meas hE), Set.inter_comm,
    ← su3_expChart_image_eq_preimage_inter hr_le E]

private lemma su3_haar_expChart_null_of_volume_null
    {r : ℝ} (hr_le : r ≤ 1 / 6)
    {E' : Set (Fin 8 → ℝ)}
    (hE'_sub : E' ⊆ su3LogCoords '' su3ClassCostBall r)
    (hE'_meas : MeasurableSet E')
    (hE'_vol : MeasureTheory.volume E' = 0) :
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
      (su3ExpChart '' E') = 0 := by
  classical
  let μ₀ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let S_r : Set (Fin 8 → ℝ) := su3LogCoords '' su3ClassCostBall r
  let A : Set SU3Matrix := su3ExpChart '' E'
  have hE'_inter : E' ∩ S_r = E' := Set.inter_eq_left.mpr hE'_sub
  have hA_meas : MeasurableSet A := by
    change MeasurableSet (su3ExpChart '' E')
    rw [← hE'_inter]
    exact su3_expChart_image_measurableSet hr_le hE'_meas
  have hsub : su3ClassCostBall r ⊆ su3ClassCostBall ((1 : ℝ) / 6) :=
    fun U hU => lt_of_lt_of_le hU hr_le
  have hA_sub : A ⊆ su3ClassCostBall r := by
    rintro U ⟨v, hv, rfl⟩
    obtain ⟨V, hV, rfl⟩ := hE'_sub hv
    rwa [(su3_expChart_su3LogCoords_eq (hsub hV)).1]
  have h_log_eq : ∀ v ∈ S_r, su3LogCoords (su3ExpChart v) = v := by
    rintro v ⟨V, hV, rfl⟩
    exact su3_logCoords_su3ExpChart_eq
      (lt_trans (su3_logCoords_op_norm_lt_pi_div_three (hsub hV)) (by linarith [Real.pi_pos]))
  let B₀ : Set (Fin 8 → ℝ) := Metric.ball 0 ((1 : ℝ) / 10)
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
  have hB₀_meas : MeasurableSet B₀ := hB₀_open.measurableSet
  have hB₀_pos : 0 < MeasureTheory.volume B₀ := Metric.measure_ball_pos volume 0 (by norm_num)
  let P : Set (SU3Matrix × (Fin 8 → ℝ)) := {p | p.2 ∈ B₀ ∧ p.1 * su3ExpChart p.2 ∈ A}
  have hmul_cont : Continuous (fun p : SU3Matrix × (Fin 8 → ℝ) => p.1 * su3ExpChart p.2) :=
    continuous_fst.mul (su3_expChart_continuous.comp continuous_snd)
  have hP_meas : MeasurableSet P :=
    (hB₀_meas.preimage measurable_snd).inter (hA_meas.preimage hmul_cont.measurable)
  let F : SU3Matrix → (Fin 8 → ℝ) → ENNReal :=
    fun g x => P.indicator (fun _ => (1 : ENNReal)) (g, x)
  have hF_meas : Measurable (Function.uncurry F) :=
    measurable_one.indicator hP_meas
  have hslice_zero : ∀ g : SU3Matrix, ∫⁻ x, F g x ∂MeasureTheory.volume = 0 := by
    intro g
    let φ : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x => su3LogCoords (g * su3ExpChart x)
    let U_g : Set (Fin 8 → ℝ) := B₀ ∩ (fun x => g * su3ExpChart x) ⁻¹' su3ClassCostBall r
    have hUg_open : IsOpen U_g :=
      hB₀_open.inter ((isOpen_su3_class_cost_ball r).preimage (continuous_const.mul su3_expChart_continuous))
    let s : Set (Fin 8 → ℝ) := U_g ∩ φ ⁻¹' E'
    have hcont_φ : ContinuousOn φ U_g :=
      su3_logCoords_continuousOn.comp
        (continuous_const.mul su3_expChart_continuous).continuousOn
        (fun x hx => hsub hx.2)
    let φ_ind : (Fin 8 → ℝ) → (Fin 8 → ℝ) := U_g.piecewise φ 0
    have hφ_ind_meas : Measurable φ_ind :=
      ContinuousOn.measurable_piecewise hcont_φ continuous_zero.continuousOn hUg_open.measurableSet
    have hs_eq : s = U_g ∩ φ_ind ⁻¹' E' := by
      ext x
      constructor
      · rintro ⟨hxUg, hxE⟩
        refine ⟨hxUg, ?_⟩
        change φ_ind x ∈ E'
        dsimp [φ_ind]
        rw [Set.piecewise_eq_of_mem _ _ _ hxUg]
        exact hxE
      · rintro ⟨hxUg, hxE⟩
        refine ⟨hxUg, ?_⟩
        change φ_ind x ∈ E' at hxE
        dsimp [φ_ind] at hxE
        rw [Set.piecewise_eq_of_mem _ _ _ hxUg] at hxE
        exact hxE
    have hs_meas : MeasurableSet s := by
      rw [hs_eq]
      exact hUg_open.measurableSet.inter (hφ_ind_meas hE'_meas)
    have h_inj : Set.InjOn φ s := by
      intro x₁ hx₁ x₂ hx₂ hφ_eq
      have h1_ball : g * su3ExpChart x₁ ∈ su3ClassCostBall ((1 : ℝ) / 6) := hsub hx₁.1.2
      have h2_ball : g * su3ExpChart x₂ ∈ su3ClassCostBall ((1 : ℝ) / 6) := hsub hx₂.1.2
      have hexp1 : su3ExpChart (φ x₁) = g * su3ExpChart x₁ :=
        (su3_expChart_su3LogCoords_eq h1_ball).1
      have hexp2 : su3ExpChart (φ x₂) = g * su3ExpChart x₂ :=
        (su3_expChart_su3LogCoords_eq h2_ball).1
      have hmul_eq : g * su3ExpChart x₁ = g * su3ExpChart x₂ := by
        rw [← hexp1, hφ_eq, hexp2]
      have hexp_eq : su3ExpChart x₁ = su3ExpChart x₂ := mul_left_cancel hmul_eq
      have hx₁_norm : ‖su3ToOp (su3HermMatrix x₁)‖ < Real.pi := by
        have hx1 : ‖x₁‖ < (1 : ℝ) / 10 := by
          simpa [B₀, Metric.mem_ball, dist_zero_right] using hx₁.1.1
        have hle := su3_herm_op_norm_le_five_norm x₁
        linarith [Real.pi_gt_three]
      have hx₂_norm : ‖su3ToOp (su3HermMatrix x₂)‖ < Real.pi := by
        have hx2 : ‖x₂‖ < (1 : ℝ) / 10 := by
          simpa [B₀, Metric.mem_ball, dist_zero_right] using hx₂.1.1
        have hle := su3_herm_op_norm_le_five_norm x₂
        linarith [Real.pi_gt_three]
      calc x₁ = su3LogCoords (su3ExpChart x₁) := (su3_logCoords_su3ExpChart_eq hx₁_norm).symm
        _ = su3LogCoords (su3ExpChart x₂) := by rw [hexp_eq]
        _ = x₂ := su3_logCoords_su3ExpChart_eq hx₂_norm
    have hfderiv : ∀ x ∈ s, HasFDerivWithinAt φ (fderiv ℝ φ x) s x := by
      intro x hx
      obtain ⟨L, hL⟩ := su3_left_mul_expChart_hasFDerivAt g hr_le hx.1.1 hx.1.2
      rw [hL.fderiv]
      exact hL.hasFDerivWithinAt
    have harea := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      MeasureTheory.volume hs_meas hfderiv h_inj (fun _ => (1 : ENNReal))
    have himg_sub : φ '' s ⊆ E' := by
      rintro y ⟨x, hx, rfl⟩
      exact hx.2
    have himg_zero : ∫⁻ y in φ '' s, (1 : ENNReal) ∂MeasureTheory.volume = 0 := by
      rw [setLIntegral_one]
      exact measure_mono_null himg_sub hE'_vol
    have hdet_lint_zero :
        ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ φ x).det| ∂MeasureTheory.volume = 0 := by
      have h1 : ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ φ x).det| * 1 ∂MeasureTheory.volume = 0 :=
        harea.symm.trans himg_zero
      simpa using h1
    have hdet_meas : Measurable (fun x : Fin 8 → ℝ => ENNReal.ofReal |(fderiv ℝ φ x).det|) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp ContinuousLinearMap.continuous_det.measurable).comp
          (measurable_fderiv ℝ φ))
    have h_ae_zero :
        (fun x : Fin 8 → ℝ => ENNReal.ofReal |(fderiv ℝ φ x).det|) =ᵐ[MeasureTheory.volume.restrict s] 0 :=
      (MeasureTheory.lintegral_eq_zero_iff' hdet_meas.aemeasurable).mp hdet_lint_zero
    have hs_vol_zero : MeasureTheory.volume s = 0 := by
      by_contra hs_ne
      haveI : NeZero (MeasureTheory.volume.restrict s) :=
        ⟨by
          intro h0
          apply hs_ne
          simpa using congrArg (fun ν => ν Set.univ) h0⟩
      obtain ⟨x, hx_s, hx_zero⟩ := ((ae_restrict_mem hs_meas).and h_ae_zero).exists
      obtain ⟨L, hL⟩ := su3_left_mul_expChart_hasFDerivAt g hr_le hx_s.1.1 hx_s.1.2
      have hdet_prod :
          (L : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)).det * (L.symm : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)).det = 1 := by
        change LinearMap.det (L : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)).toLinearMap *
          LinearMap.det (L.symm : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)).toLinearMap = 1
        rw [← LinearMap.det_comp]
        have hcomp : (L : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)).toLinearMap.comp
            (L.symm : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)).toLinearMap = LinearMap.id := by
          ext v k; simp
        rw [hcomp, LinearMap.det_id]
      have hdet_ne : (fderiv ℝ φ x).det ≠ 0 := by
        rw [hL.fderiv]
        intro h0
        rw [h0, zero_mul] at hdet_prod
        exact zero_ne_one hdet_prod
      have hpos : (0 : ENNReal) < ENNReal.ofReal |(fderiv ℝ φ x).det| :=
        ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet_ne)
      change ENNReal.ofReal |(fderiv ℝ φ x).det| = 0 at hx_zero
      rw [hx_zero] at hpos
      exact lt_irrefl 0 hpos
    have hslice_sub : {x : Fin 8 → ℝ | (g, x) ∈ P} ⊆ s := by
      intro x hx
      rcases hx with ⟨hxB, hxA⟩
      refine ⟨⟨hxB, hA_sub hxA⟩, ?_⟩
      rcases hxA with ⟨v, hv, hv_eq⟩
      change su3LogCoords (g * su3ExpChart x) ∈ E'
      rw [← hv_eq, h_log_eq v (hE'_sub hv)]
      exact hv
    have hslice_meas : MeasurableSet {x : Fin 8 → ℝ | (g, x) ∈ P} :=
      hP_meas.preimage (measurable_const.prodMk measurable_id)
    have hslice_vol : MeasureTheory.volume {x : Fin 8 → ℝ | (g, x) ∈ P} = 0 :=
      measure_mono_null hslice_sub hs_vol_zero
    have hF_eq : (fun x => F g x) =
        ({x : Fin 8 → ℝ | (g, x) ∈ P}).indicator (fun _ => (1 : ENNReal)) := by
      funext x
      dsimp [F]
      by_cases hx : (g, x) ∈ P
      · rw [Set.indicator_of_mem (a := (g, x)) (s := P) hx,
          Set.indicator_of_mem (a := x) (s := {x : Fin 8 → ℝ | (g, x) ∈ P}) hx]
      · rw [Set.indicator_of_notMem (a := (g, x)) (s := P) hx,
          Set.indicator_of_notMem (a := x) (s := {x : Fin 8 → ℝ | (g, x) ∈ P}) hx]
    rw [hF_eq, lintegral_indicator hslice_meas, setLIntegral_one]
    exact hslice_vol
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ₀) (ν := MeasureTheory.volume)
    hF_meas.aemeasurable
  have hrhs_zero : ∫⁻ g, ∫⁻ x, F g x ∂MeasureTheory.volume ∂μ₀ = 0 := by
    simp_rw [hslice_zero]
    simp
  rw [hrhs_zero] at hswap
  have hlhs_eq : (∫⁻ x, ∫⁻ g, F g x ∂μ₀ ∂MeasureTheory.volume) = μ₀ A * MeasureTheory.volume B₀ := by
    have hinner : ∀ x : Fin 8 → ℝ,
        (∫⁻ g, F g x ∂μ₀) = B₀.indicator (fun _ => μ₀ A) x := by
      intro x
      by_cases hx : x ∈ B₀
      · have hFx : (fun g => F g x) = ((· * su3ExpChart x) ⁻¹' A).indicator (fun _ => (1 : ENNReal)) := by
          funext g
          dsimp [F]
          by_cases hg : g * su3ExpChart x ∈ A
          · have hmem : (g, x) ∈ P := ⟨hx, hg⟩
            rw [Set.indicator_of_mem (a := (g, x)) (s := P) hmem,
              Set.indicator_of_mem (a := g) (s := (· * su3ExpChart x) ⁻¹' A) hg]
          · have hmem : (g, x) ∉ P := fun h => hg h.2
            rw [Set.indicator_of_notMem (a := (g, x)) (s := P) hmem,
              Set.indicator_of_notMem (a := g) (s := (· * su3ExpChart x) ⁻¹' A) hg]
        rw [hFx, lintegral_indicator (hA_meas.preimage (continuous_mul_right (su3ExpChart x)).measurable),
          setLIntegral_one, ← Measure.map_apply (continuous_mul_right (su3ExpChart x)).measurable hA_meas,
          su3_compact_haar_mul_right_invariant (su3ExpChart x),
          Set.indicator_of_mem (a := x) (s := B₀) hx]
      · have hFx : ∀ g, F g x = 0 := fun g => by
          have hmem : (g, x) ∉ P := fun h => hx h.1
          exact Set.indicator_of_notMem (a := (g, x)) (s := P) hmem _
        simp_rw [hFx]
        rw [lintegral_zero, Set.indicator_of_notMem (a := x) (s := B₀) hx]
    simp_rw [hinner]
    rw [lintegral_indicator hB₀_meas, setLIntegral_const]
  rw [hlhs_eq] at hswap
  rcases mul_eq_zero.mp hswap.symm with hA0 | hB0
  · exact hA0
  · exact absurd hB0 hB₀_pos.ne'

/-- The pushforward under `su3LogCoords` of normalized Haar measure restricted to `su3ClassCostBall r`
is absolutely continuous with respect to 8D Lebesgue `volume`. -/
theorem su3_haar_map_logCoords_absolutelyContinuous
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 6) :
    Measure.map su3LogCoords
        (((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix).restrict
          (su3ClassCostBall r)) ≪
      MeasureTheory.volume := by
  let _ := hr_pos
  refine Measure.AbsolutelyContinuous.mk fun E hE hE_vol => ?_
  let S_r : Set (Fin 8 → ℝ) := su3LogCoords '' su3ClassCostBall r
  let E' : Set (Fin 8 → ℝ) := E ∩ S_r
  have hS_r_open : IsOpen S_r := su3_classCostBall_logCoords_open hr_le
  have hE'_meas : MeasurableSet E' := hE.inter hS_r_open.measurableSet
  have hE'_vol : MeasureTheory.volume E' = 0 :=
    measure_mono_null Set.inter_subset_left hE_vol
  rw [su3_haar_map_logCoords_apply hr_le hE]
  exact su3_haar_expChart_null_of_volume_null hr_le Set.inter_subset_right hE'_meas hE'_vol

/-- The pushforward under `su3LogCoords` of normalized Haar measure restricted to `su3ClassCostBall r`
is absolutely continuous with respect to 8D Lebesgue `volume` restricted to `su3LogCoords '' su3ClassCostBall r`. -/
theorem su3_haar_map_logCoords_absolutelyContinuous_restrict
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 6) :
    Measure.map su3LogCoords
        (((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix).restrict
          (su3ClassCostBall r)) ≪
      MeasureTheory.volume.restrict (su3LogCoords '' su3ClassCostBall r) := by
  let _ := hr_pos
  refine Measure.AbsolutelyContinuous.mk fun E hE hE_vol => ?_
  let S_r : Set (Fin 8 → ℝ) := su3LogCoords '' su3ClassCostBall r
  have hS_r_open : IsOpen S_r := su3_classCostBall_logCoords_open hr_le
  have hE'_meas : MeasurableSet (E ∩ S_r) := hE.inter hS_r_open.measurableSet
  have hE'_vol : MeasureTheory.volume (E ∩ S_r) = 0 := by
    simpa [Measure.restrict_apply hE] using hE_vol
  rw [su3_haar_map_logCoords_apply hr_le hE]
  exact su3_haar_expChart_null_of_volume_null hr_le Set.inter_subset_right hE'_meas hE'_vol

section JacobianQuadraticBound

private lemma cov_norm_le_op_norm (v : Fin 8 → ℝ) :
    ‖v‖ ≤ ‖su3ToOp (su3HermMatrix v)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k
  rw [Real.norm_eq_abs]
  conv_lhs => rw [← su3_coords_of_su3_herm_matrix v]
  exact su3_coords_of_matrix_abs_le (su3HermMatrix v) k

private lemma cov_op_norm_exp_le (X : SU3Op) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ :=
  su3_op_norm_exp_le X

private lemma cov_op_norm_exp_neg_sub_one_sub_le (X : SU3Op) {r : ℝ} (hr : ‖X‖ ≤ r) :
    ‖NormedSpace.exp (-X) - (1 - X)‖ ≤ ((Real.exp r / 6) * r + 1 / 2) * ‖X‖ ^ 2 := by
  have hnx : ‖-X‖ ≤ r := by rwa [norm_neg]
  have h3 := su3_op_norm_exp_sub_quad_le (-X) hnx
  have hpow3 : ‖-X‖ ^ 3 ≤ r * ‖X‖ ^ 2 := by
    rw [norm_neg, pow_succ']
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  have h3' : ‖NormedSpace.exp (-X) - (1 + (-X) + (1 / 2 : ℂ) • (-X) ^ 2)‖ ≤
      (Real.exp r / 6) * (r * ‖X‖ ^ 2) :=
    h3.trans (mul_le_mul_of_nonneg_left hpow3 (by positivity))
  have h2 : ‖(1 / 2 : ℂ) • (-X) ^ 2‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hsq : ‖(-X) ^ 2‖ ≤ ‖X‖ ^ 2 := by
      calc ‖(-X) ^ 2‖ ≤ ‖-X‖ ^ 2 := norm_pow_le' (-X) (by decide)
        _ = ‖X‖ ^ 2 := by rw [norm_neg]
    exact mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hsplit : NormedSpace.exp (-X) - (1 - X) =
      (NormedSpace.exp (-X) - (1 + (-X) + (1 / 2 : ℂ) • (-X) ^ 2)) + (1 / 2 : ℂ) • (-X) ^ 2 := by
    noncomm_ring
  rw [hsplit]
  calc ‖(NormedSpace.exp (-X) - (1 + (-X) + (1 / 2 : ℂ) • (-X) ^ 2)) + (1 / 2 : ℂ) • (-X) ^ 2‖
      ≤ ‖NormedSpace.exp (-X) - (1 + (-X) + (1 / 2 : ℂ) • (-X) ^ 2)‖ + ‖(1 / 2 : ℂ) • (-X) ^ 2‖ :=
        norm_add_le _ _
    _ ≤ (Real.exp r / 6) * (r * ‖X‖ ^ 2) + (1 / 2 : ℝ) * ‖X‖ ^ 2 := add_le_add h3' h2
    _ = ((Real.exp r / 6) * r + 1 / 2) * ‖X‖ ^ 2 := by ring

private def covDexpTerm (X Y : SU3Op) (n : ℕ) : SU3Op :=
  (n.factorial : ℂ)⁻¹ • (∑ i ∈ Finset.range n, X ^ i * Y * X ^ (n - 1 - i))

private lemma cov_dexp_term_norm_le (X Y : SU3Op) (m : ℕ) :
    ‖covDexpTerm X Y (m + 1)‖ ≤ (m.factorial : ℝ)⁻¹ * ‖X‖ ^ m * ‖Y‖ := by
  dsimp [covDexpTerm]
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hsub : ∀ i ∈ Finset.range (m + 1), ‖X ^ i * Y * X ^ (m + 1 - 1 - i)‖ ≤ ‖X‖ ^ m * ‖Y‖ := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmi_eq : m + 1 - 1 - i = m - i := rfl
    rw [hmi_eq]
    have hx1 : ‖X ^ i‖ ≤ ‖X‖ ^ i := by
      cases i with
      | zero => simp
      | succ k => exact norm_pow_le' X (Nat.succ_pos k)
    have hx2 : ‖X ^ (m - i)‖ ≤ ‖X‖ ^ (m - i) := by
      cases hmi : m - i with
      | zero => simp
      | succ k => exact norm_pow_le' X (Nat.succ_pos k)
    calc ‖X ^ i * Y * X ^ (m - i)‖
        ≤ (‖X ^ i‖ * ‖Y‖) * ‖X ^ (m - i)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖X‖ ^ i * ‖Y‖) * ‖X‖ ^ (m - i) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)) hx2 (norm_nonneg _)
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      _ = ‖X‖ ^ (i + (m - i)) * ‖Y‖ := by rw [pow_add]; ring
      _ = ‖X‖ ^ m * ‖Y‖ := by rw [Nat.add_sub_of_le him]
  have hsum_le : ‖∑ i ∈ Finset.range (m + 1), X ^ i * Y * X ^ (m + 1 - 1 - i)‖ ≤
      ((m + 1 : ℕ) : ℝ) * (‖X‖ ^ m * ‖Y‖) := by
    calc ‖∑ i ∈ Finset.range (m + 1), X ^ i * Y * X ^ (m + 1 - 1 - i)‖
        ≤ ∑ i ∈ Finset.range (m + 1), ‖X ^ i * Y * X ^ (m + 1 - 1 - i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (m + 1), ‖X‖ ^ m * ‖Y‖ := Finset.sum_le_sum hsub
      _ = ((m + 1 : ℕ) : ℝ) * (‖X‖ ^ m * ‖Y‖) := by simp [Finset.sum_const]
  have hfac_eq : (((m + 1).factorial : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  calc (((m + 1).factorial : ℝ)⁻¹) * ‖∑ i ∈ Finset.range (m + 1), X ^ i * Y * X ^ (m + 1 - 1 - i)‖
      ≤ (((m + 1).factorial : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ) * (‖X‖ ^ m * ‖Y‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((((m + 1).factorial : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ)) * (‖X‖ ^ m * ‖Y‖) := by ring
    _ = (m.factorial : ℝ)⁻¹ * ‖X‖ ^ m * ‖Y‖ := by rw [hfac_eq, mul_assoc]

private lemma cov_real_exp_summable (x : ℝ) :
    Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * x ^ k) :=
  (Real.summable_pow_div_factorial x).congr fun k => by ring

private lemma cov_real_exp_eq_tsum (x : ℝ) :
    Real.exp x = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * x ^ k := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun k => ?_
  simp [smul_eq_mul]

private lemma cov_dexp_norm_summable (X Y : SU3Op) :
    Summable (fun n : ℕ => ‖covDexpTerm X Y n‖) := by
  have hreal_shift : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k * ‖Y‖) :=
    (cov_real_exp_summable ‖X‖).mul_right ‖Y‖
  have hnorm_shift : Summable (fun m : ℕ => ‖covDexpTerm X Y (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (cov_dexp_term_norm_le X Y) hreal_shift
  exact (summable_nat_add_iff 1).mp hnorm_shift

private lemma cov_dexp_summable (X Y : SU3Op) :
    Summable (covDexpTerm X Y) :=
  (cov_dexp_norm_summable X Y).of_norm

private lemma cov_dexp_norm_le (X Y : SU3Op) {r : ℝ} (hr : ‖X‖ ≤ r) :
    ‖∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (∑ i ∈ Finset.range n, X ^ i * Y * X ^ (n - 1 - i))‖ ≤
      Real.exp r * ‖Y‖ := by
  have hnorm_all : Summable (fun n : ℕ => ‖covDexpTerm X Y n‖) := cov_dexp_norm_summable X Y
  have h1 : ‖∑' n : ℕ, covDexpTerm X Y n‖ ≤ ∑' n : ℕ, ‖covDexpTerm X Y n‖ :=
    norm_tsum_le_tsum_norm hnorm_all
  have hsplit_r := hnorm_all.sum_add_tsum_nat_add 1
  have hg0 : ‖covDexpTerm X Y 0‖ = 0 := by simp [covDexpTerm]
  rw [Finset.sum_range_one, hg0, zero_add] at hsplit_r
  have hnorm_shift : Summable (fun k : ℕ => ‖covDexpTerm X Y (k + 1)‖) :=
    (summable_nat_add_iff 1).mpr hnorm_all
  have hreal_sum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k * ‖Y‖) :=
    (cov_real_exp_summable ‖X‖).mul_right ‖Y‖
  have h2 : (∑' n : ℕ, ‖covDexpTerm X Y n‖) ≤ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k * ‖Y‖ := by
    rw [← hsplit_r]
    exact hnorm_shift.tsum_le_tsum (cov_dexp_term_norm_le X Y) hreal_sum
  have h3 : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k * ‖Y‖) = Real.exp ‖X‖ * ‖Y‖ := by
    rw [tsum_mul_right, ← cov_real_exp_eq_tsum ‖X‖]
  exact h1.trans (h2.trans (h3.le.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) (norm_nonneg Y))))

private lemma cov_dexp_sub_quad_norm_le (X Y : SU3Op) {r : ℝ} (hr : ‖X‖ ≤ r) :
    ‖(∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (∑ i ∈ Finset.range n, X ^ i * Y * X ^ (n - 1 - i))) -
        (Y + (1 / 2 : ℂ) • (Y * X + X * Y))‖ ≤
      (Real.exp r / 2) * ‖X‖ ^ 2 * ‖Y‖ := by
  have hsum : Summable (covDexpTerm X Y) := cov_dexp_summable X Y
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have h012 : ∑ n ∈ Finset.range 3, covDexpTerm X Y n = Y + (1 / 2 : ℂ) • (Y * X + X * Y) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : covDexpTerm X Y 0 = 0 := by simp [covDexpTerm]
    have ht1 : covDexpTerm X Y 1 = Y := by simp [covDexpTerm]
    have ht2 : covDexpTerm X Y 2 = (1 / 2 : ℂ) • (Y * X + X * Y) := by
      dsimp [covDexpTerm]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h2f : (2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by norm_num
      have hpow0 : X ^ 0 = 1 := pow_zero X
      have hpow1 : X ^ 1 = X := pow_one X
      have hsub1 : (2 - 1 - 0 : ℕ) = 1 := rfl
      have hsub0 : (2 - 1 - 1 : ℕ) = 0 := rfl
      rw [hsub1, hsub0, hpow0, hpow1, h2f, one_mul, mul_one]
    rw [ht0, ht1, ht2, zero_add]
  rw [h012] at hsplit
  have hdiff : (∑' n : ℕ, covDexpTerm X Y n) - (Y + (1 / 2 : ℂ) • (Y * X + X * Y)) =
      ∑' k : ℕ, covDexpTerm X Y (k + 3) :=
    sub_eq_of_eq_add' hsplit.symm
  have hterm : ∀ k : ℕ, ‖covDexpTerm X Y (k + 3)‖ ≤
      (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) * ‖Y‖ := by
    intro k
    have hbase := cov_dexp_term_norm_le X Y (k + 2)
    have hfac2 : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      have hnat : 2 * k.factorial ≤ (k + 2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        have hge2 : 2 ≤ (k + 2) * (k + 1) := by nlinarith
        calc 2 * k.factorial ≤ ((k + 2) * (k + 1)) * k.factorial := Nat.mul_le_mul_right _ hge2
          _ = (k + 2) * ((k + 1) * k.factorial) := by ring
      exact_mod_cast hnat
    have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < 2 * (k.factorial : ℝ) := by positivity
      calc ((k + 2).factorial : ℝ)⁻¹ ≤ (2 * (k.factorial : ℝ))⁻¹ := inv_anti₀ hpos hfac2
        _ = (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ := by ring
    calc ‖covDexpTerm X Y (k + 3)‖
        ≤ ((k + 2).factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) * ‖Y‖ := hbase
      _ ≤ ((1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹) * ‖X‖ ^ (k + 2) * ‖Y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hinv (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) * ‖Y‖ := by ring
  have hreal_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) * ‖Y‖) := by
    refine ((cov_real_exp_summable ‖X‖).mul_left ((1 / 2 : ℝ) * ‖X‖ ^ 2 * ‖Y‖)).congr fun k => ?_
    ring
  have hnorm_sum : Summable (fun k : ℕ => ‖covDexpTerm X Y (k + 3)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hreal_sum
  have h1 : ‖(∑' n : ℕ, covDexpTerm X Y n) - (Y + (1 / 2 : ℂ) • (Y * X + X * Y))‖ ≤
      ∑' k : ℕ, ‖covDexpTerm X Y (k + 3)‖ := by
    have heq : (∑' n : ℕ, covDexpTerm X Y n) - (Y + (1 / 2 : ℂ) • (Y * X + X * Y)) =
        ∑' k : ℕ, covDexpTerm X Y (k + 3) := hdiff
    exact (congrArg norm heq).le.trans (norm_tsum_le_tsum_norm hnorm_sum)
  have h2 := hnorm_sum.tsum_le_tsum hterm hreal_sum
  have h3 : (∑' k : ℕ, (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) * ‖Y‖) =
      (Real.exp ‖X‖ / 2) * ‖X‖ ^ 2 * ‖Y‖ := by
    calc (∑' k : ℕ, (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) * ‖Y‖)
        = ∑' k : ℕ, ((1 / 2 : ℝ) * ‖X‖ ^ 2 * ‖Y‖) * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) :=
            tsum_congr fun k => by ring
      _ = ((1 / 2 : ℝ) * ‖X‖ ^ 2 * ‖Y‖) * ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := tsum_mul_left
      _ = (Real.exp ‖X‖ / 2) * ‖X‖ ^ 2 * ‖Y‖ := by rw [← cov_real_exp_eq_tsum ‖X‖]; ring
  have h4 : (Real.exp ‖X‖ / 2) * ‖X‖ ^ 2 * ‖Y‖ ≤ (Real.exp r / 2) * ‖X‖ ^ 2 * ‖Y‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hr) (by norm_num))
        (sq_nonneg _))
      (norm_nonneg _)
  exact h1.trans (h2.trans (h3.le.trans h4))

private def su3AdHalfLin (v : Fin 8 → ℝ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun w := su3CoordsOfMatrix
    ((-Complex.I / 2 : ℂ) • (su3HermMatrix v * su3HermMatrix w - su3HermMatrix w * su3HermMatrix v))
  map_add' w₁ w₂ := by
    rw [map_add, mul_add, add_mul, show su3HermMatrix v * su3HermMatrix w₁ + su3HermMatrix v * su3HermMatrix w₂ -
      (su3HermMatrix w₁ * su3HermMatrix v + su3HermMatrix w₂ * su3HermMatrix v) =
      (su3HermMatrix v * su3HermMatrix w₁ - su3HermMatrix w₁ * su3HermMatrix v) +
      (su3HermMatrix v * su3HermMatrix w₂ - su3HermMatrix w₂ * su3HermMatrix v) by abel, smul_add]
    ext k; fin_cases k <;> simp [su3CoordsOfMatrix]
  map_smul' c w := by
    have hH : su3HermMatrix (c • w) = (c : ℂ) • su3HermMatrix w := map_smul su3HermMatrix c w
    rw [hH]
    change su3CoordsOfMatrix ((-Complex.I / 2 : ℂ) • (su3HermMatrix v * ((c : ℝ) • su3HermMatrix w) -
      ((c : ℝ) • su3HermMatrix w) * su3HermMatrix v)) =
      c • su3CoordsOfMatrix ((-Complex.I / 2 : ℂ) •
        (su3HermMatrix v * su3HermMatrix w - su3HermMatrix w * su3HermMatrix v))
    have hsm : (c : ℝ) • su3HermMatrix w = (c : ℂ) • su3HermMatrix w := by
      ext i j; simp [Complex.real_smul]
    rw [hsm, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (-Complex.I / 2 : ℂ) (c : ℂ)]
    ext k; fin_cases k <;> simp [su3CoordsOfMatrix]

private def covBasisEntry (k : Fin 8) (i j : Fin 3) : ℂ :=
  match k.val, i.val, j.val with
  | 0, 0, 1 => 1 | 0, 1, 0 => 1
  | 1, 0, 1 => Complex.I | 1, 1, 0 => -Complex.I
  | 2, 0, 2 => 1 | 2, 2, 0 => 1
  | 3, 0, 2 => Complex.I | 3, 2, 0 => -Complex.I
  | 4, 1, 2 => 1 | 4, 2, 1 => 1
  | 5, 1, 2 => Complex.I | 5, 2, 1 => -Complex.I
  | 6, 0, 0 => 1 | 6, 2, 2 => -1
  | 7, 1, 1 => 1 | 7, 2, 2 => -1
  | _, _, _ => 0

private def covBasisMat (k : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (covBasisEntry k)

private lemma su3_herm_single_eq_covBasisMat (k : Fin 8) :
    su3HermMatrix (Pi.single k 1) = covBasisMat k := by
  have hH : (covBasisMat k).IsHermitian := by
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [covBasisMat, covBasisEntry, Matrix.conjTranspose_apply]
  have htr : (covBasisMat k).trace = 0 := by
    fin_cases k <;> simp [covBasisMat, covBasisEntry, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have hc : su3CoordsOfMatrix (covBasisMat k) = Pi.single k 1 := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [covBasisMat, covBasisEntry, su3CoordsOfMatrix]
  rw [← hc]
  exact su3_herm_matrix_coords_eq hH htr

private lemma su3_adHalfLin_diag_zero (v : Fin 8 → ℝ) (k : Fin 8) :
    su3AdHalfLin v (Pi.single k 1) k = 0 := by
  let H : Matrix (Fin 3) (Fin 3) ℂ := su3HermMatrix v
  have hH : H.IsHermitian := su3_herm_matrix_isHermitian v
  have htr : H.trace = 0 := su3_herm_matrix_trace v
  have h00im : (H 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h11im : (H 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h22eq : H 2 2 = -(H 0 0 + H 1 1) := by
    have htr' : H 0 0 + H 1 1 + H 2 2 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc] using htr
    linear_combination htr'
  have h10eq : H 1 0 = star (H 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 1) 0).symm
  have h20eq : H 2 0 = star (H 0 2) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 2) 0).symm
  have h21eq : H 2 1 = star (H 1 2) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 2) 1).symm
  change su3CoordsOfMatrix ((-Complex.I / 2 : ℂ) • (H * su3HermMatrix (Pi.single k 1) -
      su3HermMatrix (Pi.single k 1) * H)) k = 0
  rw [su3_herm_single_eq_covBasisMat k]
  fin_cases k <;>
    (simp [su3CoordsOfMatrix, covBasisMat, covBasisEntry, Matrix.mul_apply, Fin.sum_univ_three,
      h00im, h11im, h22eq, h10eq, h20eq, h21eq]; try ring)

private lemma su3_adHalfLin_abs_le (v w : Fin 8 → ℝ) (k : Fin 8) :
    |su3AdHalfLin v w k| ≤ 25 * ‖v‖ * ‖w‖ := by
  dsimp [su3AdHalfLin]
  refine (su3_coords_of_matrix_abs_le _ k).trans ?_
  rw [map_smul, map_sub, map_mul, map_mul, norm_smul]
  have hc : ‖(-Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [div_eq_mul_inv, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv]
    norm_num
  have h1 : ‖su3ToOp (su3HermMatrix v) * su3ToOp (su3HermMatrix w) -
      su3ToOp (su3HermMatrix w) * su3ToOp (su3HermMatrix v)‖ ≤
      2 * (‖su3ToOp (su3HermMatrix v)‖ * ‖su3ToOp (su3HermMatrix w)‖) := by
    calc _ ≤ ‖su3ToOp (su3HermMatrix v) * su3ToOp (su3HermMatrix w)‖ +
          ‖su3ToOp (su3HermMatrix w) * su3ToOp (su3HermMatrix v)‖ := norm_sub_le _ _
      _ ≤ ‖su3ToOp (su3HermMatrix v)‖ * ‖su3ToOp (su3HermMatrix w)‖ +
          ‖su3ToOp (su3HermMatrix w)‖ * ‖su3ToOp (su3HermMatrix v)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * (‖su3ToOp (su3HermMatrix v)‖ * ‖su3ToOp (su3HermMatrix w)‖) := by ring
  calc ‖(-Complex.I / 2 : ℂ)‖ *
        ‖su3ToOp (su3HermMatrix v) * su3ToOp (su3HermMatrix w) -
          su3ToOp (su3HermMatrix w) * su3ToOp (su3HermMatrix v)‖
      ≤ (1 / 2 : ℝ) * (2 * (‖su3ToOp (su3HermMatrix v)‖ * ‖su3ToOp (su3HermMatrix w)‖)) := by
          rw [hc]
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = ‖su3ToOp (su3HermMatrix v)‖ * ‖su3ToOp (su3HermMatrix w)‖ := by ring
    _ ≤ (5 * ‖v‖) * (5 * ‖w‖) :=
          mul_le_mul (su3_herm_op_norm_le_five_norm v) (su3_herm_op_norm_le_five_norm w)
            (norm_nonneg _) (by positivity)
    _ = 25 * ‖v‖ * ‖w‖ := by ring

private lemma cov_expChart_inv_op_eq (v : Fin 8 → ℝ) :
    su3ToOp ((su3ExpChart v)⁻¹).1 = NormedSpace.exp (-(su3ExpHermOp v)) := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  let X : SU3Op := su3ExpHermOp v
  have hmul_one : su3ToOp ((su3ExpChart v)⁻¹).1 * su3ToOp (su3ExpChart v).1 = 1 := by
    rw [← map_mul]
    have hmul : ((su3ExpChart v)⁻¹).1 * (su3ExpChart v).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (su3ExpChart v))
    rw [hmul, map_one]
  have hexp_mul : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel, NormedSpace.exp_zero]
  calc su3ToOp ((su3ExpChart v)⁻¹).1
      = su3ToOp ((su3ExpChart v)⁻¹).1 * 1 := (mul_one _).symm
    _ = su3ToOp ((su3ExpChart v)⁻¹).1 * (NormedSpace.exp X * NormedSpace.exp (-X)) := by rw [hexp_mul]
    _ = (su3ToOp ((su3ExpChart v)⁻¹).1 * su3ToOp (su3ExpChart v).1) * NormedSpace.exp (-X) := by
          rw [← mul_assoc, su3_expChart_op_eq']
    _ = NormedSpace.exp (-X) := by rw [hmul_one, one_mul]

private lemma cov_ring_alg_id {R : Type*} [Ring R] (E D X Y H : R) (hH : H + H = 1) :
    E * D - Y - H * (Y * X - X * Y) =
      (E - (1 - X)) * D + (1 - X) * (D - (Y + H * (Y * X + X * Y))) - X * (H * (Y * X + X * Y)) := by
  have h1 : H * (X * Y) + H * (X * Y) = X * Y := by
    calc H * (X * Y) + H * (X * Y)
        = (H + H) * (X * Y) := (add_mul H H (X * Y)).symm
      _ = 1 * (X * Y) := by rw [hH]
      _ = X * Y := one_mul _
  calc E * D - Y - H * (Y * X - X * Y)
      = E * D - Y - H * (Y * X) + H * (X * Y) := by noncomm_ring
    _ = E * D - Y - H * (Y * X) + (X * Y - H * (X * Y)) := by
          congr 1; exact (sub_eq_of_eq_add' h1.symm).symm
    _ = (E - (1 - X)) * D + (1 - X) * (D - (Y + H * (Y * X + X * Y))) -
          X * (H * (Y * X + X * Y)) := by noncomm_ring

private lemma cov_exp2_coeff_le :
    ((Real.exp 2 / 6) * 2 + 1 / 2) * Real.exp 2 + 3 * Real.exp 2 / 2 + 1 ≤ 45 := by
  have he := Real.exp_one_lt_d9
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hexp2_le8 : Real.exp 2 ≤ 8 := by
    calc Real.exp 2 = Real.exp (1 + 1) := by ring_nf
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ ≤ 2.72 * 2.72 := mul_le_mul (by linarith) (by linarith) he0 (by norm_num)
      _ ≤ 8 := by norm_num
  have h20 : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  nlinarith

private lemma cov_comm_term_norm_le (X Y : SU3Op) :
    ‖X * ((1 / 2 : ℂ) • (Y * X + X * Y))‖ ≤ ‖X‖ ^ 2 * ‖Y‖ := by
  have hcomm : ‖(1 / 2 : ℂ) • (Y * X + X * Y)‖ ≤ ‖X‖ * ‖Y‖ := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hsum : ‖Y * X + X * Y‖ ≤ 2 * (‖X‖ * ‖Y‖) := by
      calc ‖Y * X + X * Y‖ ≤ ‖Y * X‖ + ‖X * Y‖ := norm_add_le _ _
        _ ≤ ‖Y‖ * ‖X‖ + ‖X‖ * ‖Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * (‖X‖ * ‖Y‖) := by ring
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)
  calc ‖X * ((1 / 2 : ℂ) • (Y * X + X * Y))‖
      ≤ ‖X‖ * ‖(1 / 2 : ℂ) • (Y * X + X * Y)‖ := norm_mul_le _ _
    _ ≤ ‖X‖ * (‖X‖ * ‖Y‖) := mul_le_mul_of_nonneg_left hcomm (norm_nonneg _)
    _ = ‖X‖ ^ 2 * ‖Y‖ := by ring

private lemma cov_dexp_op_sub_lin_norm_le
    (X Y D : SU3Op) (hX2 : ‖X‖ ≤ 2)
    (hDn : ‖D‖ ≤ Real.exp 2 * ‖Y‖)
    (hR2 : ‖D - (Y + (1 / 2 : ℂ) • (Y * X + X * Y))‖ ≤ (Real.exp 2 / 2) * ‖X‖ ^ 2 * ‖Y‖) :
    ‖NormedSpace.exp (-X) * D - Y - (1 / 2 : ℂ) • (Y * X - X * Y)‖ ≤
      45 * ‖X‖ ^ 2 * ‖Y‖ := by
  have h_id : NormedSpace.exp (-X) * D - Y - (1 / 2 : ℂ) • (Y * X - X * Y) =
      (NormedSpace.exp (-X) - (1 - X)) * D +
        (1 - X) * (D - (Y + (1 / 2 : ℂ) • (Y * X + X * Y))) -
        X * ((1 / 2 : ℂ) • (Y * X + X * Y)) := by
    let halfOp : SU3Op := (1 / 2 : ℂ) • (1 : SU3Op)
    have hsm_half : ∀ Z : SU3Op, (1 / 2 : ℂ) • Z = halfOp * Z :=
      fun Z => (smul_one_mul (1 / 2 : ℂ) Z).symm
    have hhalf_c : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
    have hhalf : halfOp + halfOp = 1 := by
      dsimp [halfOp]
      rw [← add_smul (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : SU3Op), hhalf_c, one_smul]
    rw [hsm_half (Y * X - X * Y), hsm_half (Y * X + X * Y)]
    exact cov_ring_alg_id (NormedSpace.exp (-X)) D X Y halfOp hhalf
  rw [h_id]
  have hR1 : ‖NormedSpace.exp (-X) - (1 - X)‖ ≤ ((Real.exp 2 / 6) * 2 + 1 / 2) * ‖X‖ ^ 2 :=
    cov_op_norm_exp_neg_sub_one_sub_le X hX2
  have h1X : ‖1 - X‖ ≤ 3 := by
    calc ‖(1 : SU3Op) - X‖ ≤ ‖(1 : SU3Op)‖ + ‖X‖ := norm_sub_le _ _
      _ ≤ 1 + 2 := by rw [norm_one]; linarith
      _ = 3 := by norm_num
  have ht1 : ‖(NormedSpace.exp (-X) - (1 - X)) * D‖ ≤
      (((Real.exp 2 / 6) * 2 + 1 / 2) * Real.exp 2) * ‖X‖ ^ 2 * ‖Y‖ := by
    calc _ ≤ ‖NormedSpace.exp (-X) - (1 - X)‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ (((Real.exp 2 / 6) * 2 + 1 / 2) * ‖X‖ ^ 2) * (Real.exp 2 * ‖Y‖) :=
          mul_le_mul hR1 hDn (norm_nonneg _) (by positivity)
      _ = (((Real.exp 2 / 6) * 2 + 1 / 2) * Real.exp 2) * ‖X‖ ^ 2 * ‖Y‖ := by ring
  have ht2 : ‖(1 - X) * (D - (Y + (1 / 2 : ℂ) • (Y * X + X * Y)))‖ ≤
      (3 * Real.exp 2 / 2) * ‖X‖ ^ 2 * ‖Y‖ := by
    calc _ ≤ ‖1 - X‖ * ‖D - (Y + (1 / 2 : ℂ) • (Y * X + X * Y))‖ := norm_mul_le _ _
      _ ≤ 3 * ((Real.exp 2 / 2) * ‖X‖ ^ 2 * ‖Y‖) :=
          mul_le_mul h1X hR2 (norm_nonneg _) (by positivity)
      _ = (3 * Real.exp 2 / 2) * ‖X‖ ^ 2 * ‖Y‖ := by ring
  have ht3 : ‖X * ((1 / 2 : ℂ) • (Y * X + X * Y))‖ ≤ ‖X‖ ^ 2 * ‖Y‖ :=
    cov_comm_term_norm_le X Y
  have hcoeff : ((Real.exp 2 / 6) * 2 + 1 / 2) * Real.exp 2 + 3 * Real.exp 2 / 2 + 1 ≤ 45 :=
    cov_exp2_coeff_le
  calc ‖(NormedSpace.exp (-X) - (1 - X)) * D +
          (1 - X) * (D - (Y + (1 / 2 : ℂ) • (Y * X + X * Y))) -
          X * ((1 / 2 : ℂ) • (Y * X + X * Y))‖
      ≤ ‖(NormedSpace.exp (-X) - (1 - X)) * D‖ +
          ‖(1 - X) * (D - (Y + (1 / 2 : ℂ) • (Y * X + X * Y)))‖ +
          ‖X * ((1 / 2 : ℂ) • (Y * X + X * Y))‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (((Real.exp 2 / 6) * 2 + 1 / 2) * Real.exp 2 + 3 * Real.exp 2 / 2 + 1) * ‖X‖ ^ 2 * ‖Y‖ :=
          (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)
    _ ≤ 45 * ‖X‖ ^ 2 * ‖Y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) (norm_nonneg _)

private lemma cov_leftTrivializedDExp_sub_lin_abs_le
    {v : Fin 8 → ℝ} (hv : ‖su3ToOp (su3HermMatrix v)‖ ≤ 2) (w : Fin 8 → ℝ) (k : Fin 8) :
    |(su3LeftTrivializedDExp v w - w - su3AdHalfLin v w) k| ≤ 5625 * ‖v‖ ^ 2 * ‖w‖ := by
  let X : SU3Op := su3ExpHermOp v
  let Y : SU3Op := su3ExpHermOp w
  let D : SU3Op := ∑' n : ℕ, (n.factorial : ℂ)⁻¹ •
    (∑ i ∈ Finset.range n, X ^ i * Y * X ^ (n - 1 - i))
  have hD_mat : su3ToOp (Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w)) = D :=
    su3_expChart_dir_deriv v w
  let M_dexp : Matrix (Fin 3) (Fin 3) ℂ :=
    (-Complex.I) • ((su3ExpChart v)⁻¹.1 *
      Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w))
  let M_ad : Matrix (Fin 3) (Fin 3) ℂ :=
    (-Complex.I / 2 : ℂ) • (su3HermMatrix v * su3HermMatrix w - su3HermMatrix w * su3HermMatrix v)
  have hM_sub : (su3LeftTrivializedDExp v w - w - su3AdHalfLin v w) k =
      su3CoordsOfMatrix (M_dexp - su3HermMatrix w - M_ad) k := by
    have hw_coords : w = su3CoordsOfMatrix (su3HermMatrix w) := (su3_coords_of_su3_herm_matrix w).symm
    change su3CoordsOfMatrix M_dexp k - w k - su3CoordsOfMatrix M_ad k =
      su3CoordsOfMatrix (M_dexp - su3HermMatrix w - M_ad) k
    conv_lhs => rw [hw_coords]
    fin_cases k <;> simp [su3CoordsOfMatrix]
  rw [hM_sub]
  refine (su3_coords_of_matrix_abs_le _ k).trans ?_
  have hM_dexp_op : su3ToOp M_dexp = (-Complex.I) • (NormedSpace.exp (-X) * D) := by
    dsimp [M_dexp]
    rw [map_smul, map_mul, cov_expChart_inv_op_eq, hD_mat]
  have hHw_op : su3ToOp (su3HermMatrix w) = (-Complex.I) • Y := by
    dsimp [Y, su3ExpHermOp]
    rw [smul_smul, show (-Complex.I) * Complex.I = 1 by ring_nf; simp [Complex.I_sq], one_smul]
  have hM_ad_op : su3ToOp M_ad = (-Complex.I) • ((1 / 2 : ℂ) • (Y * X - X * Y)) := by
    dsimp [M_ad, X, Y, su3ExpHermOp]
    rw [map_smul, map_sub, map_mul, map_mul]
    have hxy : (Complex.I • su3ToOp (su3HermMatrix w)) * (Complex.I • su3ToOp (su3HermMatrix v)) -
        (Complex.I • su3ToOp (su3HermMatrix v)) * (Complex.I • su3ToOp (su3HermMatrix w)) =
        su3ToOp (su3HermMatrix v) * su3ToOp (su3HermMatrix w) -
          su3ToOp (su3HermMatrix w) * su3ToOp (su3HermMatrix v) := by
      have hneg1 : ∀ Z : SU3Op, (-1 : ℂ) • Z = -Z := fun Z => neg_one_smul ℂ Z
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I]
      rw [hneg1, hneg1]
      noncomm_ring
    rw [hxy, smul_smul]
    congr 1
    ring
  rw [map_sub, map_sub, hM_dexp_op, hHw_op, hM_ad_op]
  have hsm : (-Complex.I) • (NormedSpace.exp (-X) * D) - (-Complex.I) • Y -
      (-Complex.I) • ((1 / 2 : ℂ) • (Y * X - X * Y)) =
      (-Complex.I) • (NormedSpace.exp (-X) * D - Y - (1 / 2 : ℂ) • (Y * X - X * Y)) := by
    symm
    rw [smul_sub, smul_sub]
  rw [hsm, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hX_le2 : ‖X‖ ≤ 2 := by
    simpa [X, su3ExpHermOp, norm_smul, Complex.norm_I, one_mul] using hv
  have hDn : ‖D‖ ≤ Real.exp 2 * ‖Y‖ := cov_dexp_norm_le X Y hX_le2
  have hR2 : ‖D - (Y + (1 / 2 : ℂ) • (Y * X + X * Y))‖ ≤ (Real.exp 2 / 2) * ‖X‖ ^ 2 * ‖Y‖ :=
    cov_dexp_sub_quad_norm_le X Y hX_le2
  have hnorm_op := cov_dexp_op_sub_lin_norm_le X Y D hX_le2 hDn hR2
  have hX5 : ‖X‖ ≤ 5 * ‖v‖ := su3_expHermOp_norm_le v
  have hY5 : ‖Y‖ ≤ 5 * ‖w‖ := su3_expHermOp_norm_le w
  calc ‖NormedSpace.exp (-X) * D - Y - (1 / 2 : ℂ) • (Y * X - X * Y)‖
      ≤ 45 * ‖X‖ ^ 2 * ‖Y‖ := hnorm_op
    _ ≤ 45 * (5 * ‖v‖) ^ 2 * (5 * ‖w‖) := by
          have hX2 : ‖X‖ ^ 2 ≤ (5 * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX5 2
          exact mul_le_mul (mul_le_mul_of_nonneg_left hX2 (by norm_num)) hY5
            (norm_nonneg _) (by positivity)
    _ = 5625 * ‖v‖ ^ 2 * ‖w‖ := by ring

private lemma cov_prod_one_add_sub_one_le :
    ∀ (n : ℕ) (z : Fin n → ℝ) (η M : ℝ),
      0 ≤ η → 1 + η ≤ M → (∀ i, |z i| ≤ η) →
      |(∏ i : Fin n, (1 + z i)) - 1| ≤ (n : ℝ) * M ^ n * η
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, z, η, M, hη0, hM, hz => by
    rw [Fin.prod_univ_succ]
    let P : ℝ := ∏ i : Fin n, (1 + z i.succ)
    have hM1 : 1 ≤ M := by linarith
    have hP_le : |P| ≤ M ^ n := by
      dsimp [P]
      rw [Finset.abs_prod]
      calc ∏ i : Fin n, |1 + z i.succ|
          ≤ ∏ _i : Fin n, M := by
              refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
              exact (abs_add_le 1 (z i.succ)).trans (by rw [abs_one]; linarith [hz i.succ])
        _ = M ^ n := by simp [Finset.prod_const]
    have hP_sub : |P - 1| ≤ (n : ℝ) * M ^ n * η :=
      cov_prod_one_add_sub_one_le n (fun i => z i.succ) η M hη0 hM (fun i => hz i.succ)
    have hsplit : (1 + z 0) * P - 1 = z 0 * P + (P - 1) := by ring
    rw [hsplit]
    have hz0P : |z 0 * P| ≤ M ^ n * η := by
      rw [abs_mul]
      calc |z 0| * |P| ≤ η * M ^ n :=
            mul_le_mul (hz 0) hP_le (abs_nonneg _) hη0
        _ = M ^ n * η := mul_comm _ _
    have hMn_le : M ^ n ≤ M ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (by linarith) n) hM1
    calc |z 0 * P + (P - 1)| ≤ |z 0 * P| + |P - 1| := abs_add_le _ _
      _ ≤ M ^ n * η + (n : ℝ) * M ^ n * η := add_le_add hz0P hP_sub
      _ = ((n + 1 : ℕ) : ℝ) * M ^ n * η := by push_cast; ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * η := by
          gcongr

/-- Explicit `O(‖v‖ ^ 2)` constant bounding `|su3ExpChartJacobian v - 1|` on `‖su3ToOp (su3HermMatrix v)‖ ≤ 2`
(in particular on every `su3LogCoords U` for `U ∈ su3ClassCostBall r`, `r ≤ 1 / 6`). -/
def su3JacobianQuadConst : ℝ :=
  8 * 22551 ^ 8 * 5625 + (Nat.factorial 8 : ℝ) * 11275 ^ 2 * 22551 ^ 6

theorem su3_jacobian_quad_const_pos : 0 < su3JacobianQuadConst := by
  unfold su3JacobianQuadConst
  positivity

/-- **Explicit `O(‖v‖ ^ 2)` bound on `LinearMap.det (su3LeftTrivializedDExp v) - 1`:**
for every `v : Fin 8 → ℝ` with `‖su3ToOp (su3HermMatrix v)‖ ≤ 2`,
`|LinearMap.det (su3LeftTrivializedDExp v) - 1| ≤ su3JacobianQuadConst * ‖v‖ ^ 2`.
Cancellation of the `O(‖v‖)` linear term follows from `Tr(ad_X) = 0` (`su3_adHalfLin_diag_zero`)
and the fact that any non-identity permutation in `S₈` moves at least two indices. -/
theorem su3_leftTrivializedDExp_det_sub_one_le
    {v : Fin 8 → ℝ} (hv : ‖su3ToOp (su3HermMatrix v)‖ ≤ 2) :
    |LinearMap.det (su3LeftTrivializedDExp v) - 1| ≤ su3JacobianQuadConst * ‖v‖ ^ 2 := by
  have hv_norm : ‖v‖ ≤ 2 := (cov_norm_le_op_norm v).trans hv
  let b := Pi.basisFun ℝ (Fin 8)
  let M : Matrix (Fin 8) (Fin 8) ℝ := LinearMap.toMatrix b b (su3LeftTrivializedDExp v)
  have hdet : LinearMap.det (su3LeftTrivializedDExp v) = M.det := (LinearMap.det_toMatrix b _).symm
  rw [hdet, Matrix.det_apply']
  let B : Matrix (Fin 8) (Fin 8) ℝ := fun i j => M i j - if i = j then 1 else 0
  have hM_eq : ∀ i j : Fin 8, M i j = (if i = j then 1 else 0) + B i j := fun i j => by
    dsimp [B]; ring
  have hB_diag : ∀ i : Fin 8, |B i i| ≤ 5625 * ‖v‖ ^ 2 := by
    intro i
    let ei : Fin 8 → ℝ := Pi.single i (1 : ℝ)
    have h1 : B i i = (su3LeftTrivializedDExp v ei - ei - su3AdHalfLin v ei) i := by
      dsimp [B, M, ei]
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]
      have hsingle : (Pi.single i (1 : ℝ) : Fin 8 → ℝ) i = 1 := Pi.single_eq_same i 1
      have hrepr : ∀ x : Fin 8 → ℝ, b.repr x i = x i := fun x => rfl
      rw [hrepr, su3_adHalfLin_diag_zero, hsingle]
      simp
    rw [h1]
    have hle := cov_leftTrivializedDExp_sub_lin_abs_le hv ei i
    have hsn : ‖ei‖ = 1 := by simp [ei, Pi.norm_single]
    simpa [hsn] using hle
  have hB_all : ∀ i j : Fin 8, |B i j| ≤ 11275 * ‖v‖ := by
    intro i j
    let ej : Fin 8 → ℝ := Pi.single j (1 : ℝ)
    have hM_entry : M i j = su3LeftTrivializedDExp v ej i := by
      dsimp [M, ej]; rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]; rfl
    have hsingle_if : ej i = if i = j then 1 else 0 := by
      dsimp [ej]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have h1 : B i j = (su3LeftTrivializedDExp v ej - ej - su3AdHalfLin v ej) i + su3AdHalfLin v ej i := by
      dsimp [B]; rw [hM_entry, ← hsingle_if]; simp [ej]
    have hsn : ‖ej‖ = 1 := by simp [ej, Pi.norm_single]
    have herr := cov_leftTrivializedDExp_sub_lin_abs_le hv ej i
    have had := su3_adHalfLin_abs_le v ej i
    rw [hsn, mul_one] at herr had
    rw [h1]
    calc |(su3LeftTrivializedDExp v ej - ej - su3AdHalfLin v ej) i + su3AdHalfLin v ej i|
        ≤ |(su3LeftTrivializedDExp v ej - ej - su3AdHalfLin v ej) i| + |su3AdHalfLin v ej i| :=
          abs_add_le _ _
      _ ≤ 5625 * ‖v‖ ^ 2 + 25 * ‖v‖ := add_le_add herr had
      _ ≤ 5625 * (2 * ‖v‖) + 25 * ‖v‖ := by
          have hsq : ‖v‖ ^ 2 ≤ 2 * ‖v‖ := by nlinarith [norm_nonneg v]
          linarith
      _ = 11275 * ‖v‖ := by ring
  have hM_bound : ∀ i j : Fin 8, |M i j| ≤ 22551 := by
    intro i j
    rw [hM_eq i j]
    have hif : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    calc |(if i = j then (1 : ℝ) else 0) + B i j|
        ≤ |(if i = j then (1 : ℝ) else 0)| + |B i j| := abs_add_le _ _
      _ ≤ 1 + 11275 * ‖v‖ := add_le_add hif (hB_all i j)
      _ ≤ 1 + 11275 * 2 := by linarith
      _ = 22551 := by norm_num
  have hsplit_sum :
      (∑ σ : Equiv.Perm (Fin 8), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i) - 1 =
        ((∏ i : Fin 8, (1 + B i i)) - 1) +
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Equiv.Perm (Fin 8)))
      (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i) (Finset.mem_univ 1)]
    have h1term : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 8)) : ℤ) : ℝ) *
        ∏ i : Fin 8, M ((1 : Equiv.Perm (Fin 8)) i) i = ∏ i : Fin 8, (1 + B i i) := by
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hM_eq i i, if_pos rfl]
    rw [h1term]
    ring
  have h_id_bound : |(∏ i : Fin 8, (1 + B i i)) - 1| ≤ 8 * 22551 ^ 8 * 5625 * ‖v‖ ^ 2 := by
    have h1 : 1 + 5625 * ‖v‖ ^ 2 ≤ (22551 : ℝ) := by
      have hsq : ‖v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg v]
      linarith
    have hcov := cov_prod_one_add_sub_one_le 8 (fun i => B i i) (5625 * ‖v‖ ^ 2) 22551
      (by positivity) h1 hB_diag
    simpa [mul_assoc] using hcov
  have h_nonid_term : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1,
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i| ≤
        11275 ^ 2 * 22551 ^ 6 * ‖v‖ ^ 2 := by
    intro σ hσ
    have hσne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hfun_ne : (σ : Fin 8 → Fin 8) ≠ id := fun h => hσne (Equiv.ext (congrFun h))
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hfun_ne
    let i₂ : Fin 8 := σ i₁
    have hi₂_ne : i₂ ≠ i₁ := hi₁
    have hσi₂ : σ i₂ ≠ i₂ := fun heq => hi₁ (σ.injective heq)
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [abs_mul, hsign, one_mul]
    have hi₁_mem : i₁ ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ i₁
    have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin 8)).erase i₁ :=
      Finset.mem_erase.mpr ⟨hi₂_ne, Finset.mem_univ i₂⟩
    have hi₁' : σ i₁ ≠ i₁ := hi₁
    have hprod_split :
        ∏ i : Fin 8, M (σ i) i =
          M (σ i₁) i₁ * (M (σ i₂) i₂ *
            ∏ i ∈ ((Finset.univ : Finset (Fin 8)).erase i₁).erase i₂, M (σ i) i) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 8)) (fun i => M (σ i) i) hi₁_mem,
        ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin 8)).erase i₁) (fun i => M (σ i) i) hi₂_mem]
    rw [hprod_split, abs_mul, abs_mul]
    have hM1 : |M (σ i₁) i₁| ≤ 11275 * ‖v‖ := by
      rw [hM_eq (σ i₁) i₁, if_neg hi₁', zero_add]; exact hB_all (σ i₁) i₁
    have hM2 : |M (σ i₂) i₂| ≤ 11275 * ‖v‖ := by
      rw [hM_eq (σ i₂) i₂, if_neg hσi₂, zero_add]; exact hB_all (σ i₂) i₂
    have hcard : (((Finset.univ : Finset (Fin 8)).erase i₁).erase i₂).card = 6 := by
      rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem hi₁_mem, Finset.card_fin]
    have hMrest : |∏ i ∈ ((Finset.univ : Finset (Fin 8)).erase i₁).erase i₂, M (σ i) i| ≤
        (22551 : ℝ) ^ 6 := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ ((Finset.univ : Finset (Fin 8)).erase i₁).erase i₂, |M (σ i) i|
          ≤ ∏ _i ∈ ((Finset.univ : Finset (Fin 8)).erase i₁).erase i₂, (22551 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hM_bound (σ i) i)
        _ = (22551 : ℝ) ^ 6 := by rw [Finset.prod_const, hcard]
    calc |M (σ i₁) i₁| * (|M (σ i₂) i₂| *
            |∏ i ∈ ((Finset.univ : Finset (Fin 8)).erase i₁).erase i₂, M (σ i) i|)
        ≤ (11275 * ‖v‖) * ((11275 * ‖v‖) * (22551 : ℝ) ^ 6) :=
            mul_le_mul hM1
              (mul_le_mul hM2 hMrest (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
      _ = 11275 ^ 2 * 22551 ^ 6 * ‖v‖ ^ 2 := by ring
  have h_nonid_sum :
      |∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i| ≤
        (Nat.factorial 8 : ℝ) * 11275 ^ 2 * 22551 ^ 6 * ‖v‖ ^ 2 := by
    have hcard_le : (((Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1).card : ℝ) ≤
        (Nat.factorial 8 : ℝ) := by
      have hsub : ((Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1).card ≤
          Fintype.card (Equiv.Perm (Fin 8)) :=
        (Finset.card_erase_le).trans (by simp)
      simp [Fintype.card_perm, Fintype.card_fin] at hsub ⊢
    calc |∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i|
        ≤ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1,
            |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1,
            (11275 ^ 2 * 22551 ^ 6 * ‖v‖ ^ 2) := Finset.sum_le_sum h_nonid_term
      _ = (((Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1).card : ℝ) *
            (11275 ^ 2 * 22551 ^ 6 * ‖v‖ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.factorial 8 : ℝ) * (11275 ^ 2 * 22551 ^ 6 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (Nat.factorial 8 : ℝ) * 11275 ^ 2 * 22551 ^ 6 * ‖v‖ ^ 2 := by ring
  rw [hsplit_sum]
  calc |((∏ i : Fin 8, (1 + B i i)) - 1) +
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i|
      ≤ |(∏ i : Fin 8, (1 + B i i)) - 1| +
          |∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).erase 1,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 8, M (σ i) i| := abs_add_le _ _
    _ ≤ (8 * 22551 ^ 8 * 5625 * ‖v‖ ^ 2) +
          ((Nat.factorial 8 : ℝ) * 11275 ^ 2 * 22551 ^ 6 * ‖v‖ ^ 2) :=
        add_le_add h_id_bound h_nonid_sum
    _ = su3JacobianQuadConst * ‖v‖ ^ 2 := by unfold su3JacobianQuadConst; ring

/-- **Explicit `O(‖v‖ ^ 2)` bound on `su3ExpChartJacobian v - 1`:**
for every `v : Fin 8 → ℝ` with `‖su3ToOp (su3HermMatrix v)‖ ≤ 2`,
`|su3ExpChartJacobian v - 1| ≤ su3JacobianQuadConst * ‖v‖ ^ 2`. -/
theorem su3_expChartJacobian_sub_one_le
    {v : Fin 8 → ℝ} (hv : ‖su3ToOp (su3HermMatrix v)‖ ≤ 2) :
    |su3ExpChartJacobian v - 1| ≤ su3JacobianQuadConst * ‖v‖ ^ 2 := by
  unfold su3ExpChartJacobian
  calc abs (abs (LinearMap.det (su3LeftTrivializedDExp v)) - 1)
      = abs (abs (LinearMap.det (su3LeftTrivializedDExp v)) - abs (1 : ℝ)) := by simp [abs_one]
    _ ≤ |LinearMap.det (su3LeftTrivializedDExp v) - 1| := abs_abs_sub_abs_le _ _
    _ ≤ su3JacobianQuadConst * ‖v‖ ^ 2 := su3_leftTrivializedDExp_det_sub_one_le hv

/-- Specialization of `su3_expChartJacobian_sub_one_le` to `v ∈ su3LogCoords '' su3ClassCostBall r`
for every `r ≤ 1 / 6`. -/
theorem su3_expChartJacobian_sub_one_le_on_ball
    {r : ℝ} (hr_le : r ≤ 1 / 6) {U : SU3Matrix} (hU : U ∈ su3ClassCostBall r) :
    |su3ExpChartJacobian (su3LogCoords U) - 1| ≤
        su3JacobianQuadConst * ‖su3LogCoords U‖ ^ 2 ∧
      ‖su3LogCoords U‖ ≤ ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ ∧
      ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ < Real.pi / 3 := by
  have hU16 : U ∈ su3ClassCostBall ((1 : ℝ) / 6) := lt_of_lt_of_le hU hr_le
  have hop_lt : ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ < Real.pi / 3 :=
    su3_logCoords_op_norm_lt_pi_div_three hU16
  have hop_le2 : ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ ≤ 2 :=
    hop_lt.le.trans (by linarith [Real.pi_lt_d2])
  exact ⟨su3_expChartJacobian_sub_one_le hop_le2, cov_norm_le_op_norm _, hop_lt⟩

end JacobianQuadraticBound

section ExplicitJacobianDensity

private lemma cov_jacobian_measurable :
    Measurable su3ExpChartJacobian := by
  unfold su3ExpChartJacobian
  let b := Pi.basisFun ℝ (Fin 8)
  have h_fderiv_meas : Measurable (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j)) :=
    measurable_fderiv ℝ _
  have h_entry_meas : ∀ i j : Fin 8,
      Measurable (fun v : Fin 8 → ℝ => (LinearMap.toMatrix b b (su3LeftTrivializedDExp v)) i j) := by
    intro i j
    have heq : (fun v : Fin 8 → ℝ => (LinearMap.toMatrix b b (su3LeftTrivializedDExp v)) i j) =
        fun v : Fin 8 → ℝ =>
          su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v)⁻¹.1 *
            Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun a c => (su3ExpChart u).1 a c) v
              (Pi.single j (1 : ℝ))))) i := by
      funext v
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]
      rfl
    rw [heq]
    have h_eval : ∀ a c : Fin 3, Continuous (fun M : Fin 3 → Fin 3 → ℂ => M a c) :=
      fun a c => (continuous_apply c).comp (continuous_apply a)
    have h_inv_cont : Continuous (fun v : Fin 8 → ℝ => ((su3ExpChart v)⁻¹.1 : Fin 3 → Fin 3 → ℂ)) :=
      continuous_subtype_val.comp (continuous_inv.comp su3_expChart_continuous)
    have h_inv_entry : ∀ a c : Fin 3, Measurable (fun v : Fin 8 → ℝ => (su3ExpChart v)⁻¹.1 a c) :=
      fun a c => ((h_eval a c).comp h_inv_cont).measurable
    have h_eval_j : Continuous (fun L : (Fin 8 → ℝ) →L[ℝ] (Fin 3 → Fin 3 → ℂ) => L (Pi.single j (1 : ℝ))) :=
      continuous_id.clm_apply (continuous_const : Continuous fun _ => (Pi.single j (1 : ℝ) : Fin 8 → ℝ))
    have h_df_entry : ∀ a c : Fin 3, Measurable (fun v : Fin 8 → ℝ =>
        fderiv ℝ (fun u : Fin 8 → ℝ => fun r s => (su3ExpChart u).1 r s) v (Pi.single j (1 : ℝ)) a c) :=
      fun a c => (h_eval a c).measurable.comp (h_eval_j.measurable.comp h_fderiv_meas)
    have h_entry_mat : ∀ a c : Fin 3, Measurable (fun v : Fin 8 → ℝ =>
        ((-Complex.I) • ((su3ExpChart v)⁻¹.1 *
          Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun r s => (su3ExpChart u).1 r s) v
            (Pi.single j (1 : ℝ))))) a c) := by
      intro a c
      have hmul : (fun v : Fin 8 → ℝ =>
          ((-Complex.I) • ((su3ExpChart v)⁻¹.1 *
            Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun r s => (su3ExpChart u).1 r s) v
              (Pi.single j (1 : ℝ))))) a c) =
          fun v : Fin 8 → ℝ => (-Complex.I) * ∑ m : Fin 3,
            (su3ExpChart v)⁻¹.1 a m *
              fderiv ℝ (fun u : Fin 8 → ℝ => fun r s => (su3ExpChart u).1 r s) v
                (Pi.single j (1 : ℝ)) m c := by
        funext v
        simp [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      rw [hmul]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ =>
        (h_inv_entry a m).mul (h_df_entry m c))
    fin_cases i <;> dsimp [su3CoordsOfMatrix]
    · exact Complex.continuous_re.measurable.comp (h_entry_mat 0 1)
    · exact Complex.continuous_im.measurable.comp (h_entry_mat 0 1)
    · exact Complex.continuous_re.measurable.comp (h_entry_mat 0 2)
    · exact Complex.continuous_im.measurable.comp (h_entry_mat 0 2)
    · exact Complex.continuous_re.measurable.comp (h_entry_mat 1 2)
    · exact Complex.continuous_im.measurable.comp (h_entry_mat 1 2)
    · exact Complex.continuous_re.measurable.comp (h_entry_mat 0 0)
    · exact Complex.continuous_re.measurable.comp (h_entry_mat 1 1)
  refine continuous_abs.measurable.comp ?_
  have hdet_eq : (fun v : Fin 8 → ℝ => LinearMap.det (su3LeftTrivializedDExp v)) =
      fun v : Fin 8 → ℝ => (LinearMap.toMatrix b b (su3LeftTrivializedDExp v)).det := by
    funext v
    exact (LinearMap.det_toMatrix b _).symm
  rw [hdet_eq]
  have hdet_sum : (fun v : Fin 8 → ℝ => (LinearMap.toMatrix b b (su3LeftTrivializedDExp v)).det) =
      fun v : Fin 8 → ℝ => ∑ σ : Equiv.Perm (Fin 8), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin 8, (LinearMap.toMatrix b b (su3LeftTrivializedDExp v)) (σ i) i := by
    funext v
    exact Matrix.det_apply' _
  rw [hdet_sum]
  exact Finset.measurable_sum Finset.univ fun σ _ =>
    (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ => h_entry_meas (σ i) i))

private def covRefBall : Set (Fin 8 → ℝ) :=
  Metric.ball (0 : Fin 8 → ℝ) ((1 : ℝ) / 10)

private lemma covRefBall_expChart_subset :
    su3ExpChart '' covRefBall ⊆ su3ClassCostBall ((1 : ℝ) / 6) := by
  rintro U ⟨x, hx, rfl⟩
  rw [covRefBall, Metric.mem_ball, dist_zero_right] at hx
  have hx0 : su3ExpChart 0 = (1 : SU3Matrix) := by
    apply Subtype.ext
    have h0 : Complex.I • su3ToOp (su3HermMatrix (0 : Fin 8 → ℝ)) = 0 := by
      rw [map_zero, map_zero]
      ext y
      simp
    change su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp (su3HermMatrix 0))) = 1
    rw [h0, NormedSpace.exp_zero, map_one]
  have hop_sub : ‖su3ToOp ((su3ExpChart x).1 - 1)‖ ≤ ‖su3ToOp (su3HermMatrix x)‖ := by
    have h1 := su3_expChart_op_norm_sub_le x 0
    rwa [hx0, sub_zero] at h1
  have hop_lt : ‖su3ToOp ((su3ExpChart x).1 - 1)‖ < 1 / 2 :=
    hop_sub.trans_lt ((su3_herm_op_norm_le_five_norm x).trans_lt (by linarith))
  have hfrob : su3FrobeniusSq ((su3ExpChart x).1 - 1) < 3 / 4 := by
    have h1 := su3_frobenius_sq_le_three_mul_op_norm_sq ((su3ExpChart x).1 - 1)
    have hsq : ‖su3ToOp ((su3ExpChart x).1 - 1)‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hop_lt (norm_nonneg _) (by decide)
    linarith
  have hcost : 6 * su3ClassCost (su3ExpChart x) < 3 / 4 := by
    rwa [← su3_frobenius_sq_sub_one_eq_six_class_cost]
  change su3ClassCost (su3ExpChart x) < 1 / 6
  linarith

private lemma covRefBall_measurableSet_image :
    MeasurableSet (su3ExpChart '' covRefBall) := by
  have hsub : covRefBall ⊆ su3LogCoords '' su3ClassCostBall ((1 : ℝ) / 6) := by
    intro x hx
    have hUx : su3ExpChart x ∈ su3ClassCostBall ((1 : ℝ) / 6) :=
      covRefBall_expChart_subset ⟨x, hx, rfl⟩
    refine ⟨su3ExpChart x, hUx, ?_⟩
    rw [covRefBall, Metric.mem_ball, dist_zero_right] at hx
    have hop_lt : ‖su3ToOp (su3HermMatrix x)‖ < Real.pi := by
      have h1 := su3_herm_op_norm_le_five_norm x
      linarith [Real.pi_gt_three]
    exact su3_logCoords_su3ExpChart_eq hop_lt
  rw [← Set.inter_eq_left.mpr hsub]
  exact su3_expChart_image_measurableSet (le_rfl) Metric.isOpen_ball.measurableSet

private lemma covRefBall_haar_pos :
    0 < ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
      (su3ExpChart '' covRefBall) := by
  have hsub : su3ClassCostBall ((1 : ℝ) / 10000) ⊆ su3ExpChart '' covRefBall := by
    intro U hU
    have hU16 : U ∈ su3ClassCostBall ((1 : ℝ) / 6) :=
      lt_trans (show su3ClassCost U < 1 / 10000 from hU) (by norm_num)
    have hlog := (su3_logCoords_op_norm_bounds_of_ball hU16).2
    have hcost : su3ClassCost U < 1 / 10000 := hU
    have hsqrt_le : Real.sqrt (6 * su3ClassCost U) ≤ 3 / 100 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith
    have hpi_lt : Real.pi / 2 < 2 := by linarith [Real.pi_lt_d2]
    have hop_lt : ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ < 1 / 10 := by
      calc ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖
          ≤ (Real.pi / 2) * Real.sqrt (6 * su3ClassCost U) := hlog
        _ ≤ (Real.pi / 2) * (3 / 100) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ < 2 * (3 / 100) := mul_lt_mul_of_pos_right hpi_lt (by norm_num)
        _ < 1 / 10 := by norm_num
    have hv_mem : su3LogCoords U ∈ covRefBall := by
      rw [covRefBall, Metric.mem_ball, dist_zero_right]
      exact (cov_norm_le_op_norm _).trans_lt hop_lt
    exact ⟨su3LogCoords U, hv_mem, (su3_expChart_su3LogCoords_eq hU16).1⟩
  have hlow := su3_class_cost_ball_haar_quantitative_lower_bound
    (r := (1 : ℝ) / 10000) (by norm_num) (by norm_num)
  have hcpos := su3_haar_ball_lower_coeff_pos
  have hpos_real : 0 < (((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
      Measure SU3Matrix) (su3ClassCostBall ((1 : ℝ) / 10000))).toReal :=
    lt_of_lt_of_le (by positivity) hlow
  exact ((ENNReal.toReal_pos_iff.mp hpos_real).1).trans_le (measure_mono hsub)

private lemma covRefBall_jacobian_integral_pos_and_ne_top :
    0 < ∫⁻ x in covRefBall, ENNReal.ofReal (su3ExpChartJacobian x) ∂MeasureTheory.volume ∧
      ∫⁻ x in covRefBall, ENNReal.ofReal (su3ExpChartJacobian x) ∂MeasureTheory.volume ≠ ⊤ := by
  have h_upper : ∀ x ∈ covRefBall, su3ExpChartJacobian x ≤ 1 + su3JacobianQuadConst * (1 / 10) ^ 2 := by
    intro x hx
    rw [covRefBall, Metric.mem_ball, dist_zero_right] at hx
    have hop : ‖su3ToOp (su3HermMatrix x)‖ ≤ 2 :=
      (su3_herm_op_norm_le_five_norm x).trans (by linarith)
    have hj := su3_expChartJacobian_sub_one_le hop
    have hsq : ‖x‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx.le 2
    have hq_pos : 0 ≤ su3JacobianQuadConst := su3_jacobian_quad_const_pos.le
    have hj1 : su3ExpChartJacobian x - 1 ≤ su3JacobianQuadConst * ‖x‖ ^ 2 :=
      (le_abs_self _).trans hj
    nlinarith
  have h_le_top :
      ∫⁻ x in covRefBall, ENNReal.ofReal (su3ExpChartJacobian x) ∂MeasureTheory.volume ≠ ⊤ := by
    let C : ℝ := 1 + su3JacobianQuadConst * (1 / 10) ^ 2
    have hC_pos : 0 ≤ C := by have := su3_jacobian_quad_const_pos; positivity
    have hmono :
        ∫⁻ x in covRefBall, ENNReal.ofReal (su3ExpChartJacobian x) ∂MeasureTheory.volume ≤
          ∫⁻ _x in covRefBall, ENNReal.ofReal C ∂MeasureTheory.volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact ENNReal.ofReal_le_ofReal (h_upper x hx)
    rw [setLIntegral_const] at hmono
    have hball_lt_top : MeasureTheory.volume covRefBall < ⊤ :=
      (ProperSpace.isCompact_closedBall (0 : Fin 8 → ℝ) (1 / 10)).measure_lt_top.trans_le'
        (measure_mono Metric.ball_subset_closedBall)
    have hfin : ENNReal.ofReal C * MeasureTheory.volume covRefBall < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt_top
    exact (hmono.trans_lt hfin).ne
  have h_pos :
      0 < ∫⁻ x in covRefBall, ENNReal.ofReal (su3ExpChartJacobian x) ∂MeasureTheory.volume := by
    by_contra h0
    have heq0 : ∫⁻ x in covRefBall, ENNReal.ofReal (su3ExpChartJacobian x) ∂MeasureTheory.volume = 0 :=
      le_antisymm (not_lt.mp h0) (zero_le _)
    have h_ae0 :
        (fun x : Fin 8 → ℝ => ENNReal.ofReal (su3ExpChartJacobian x)) =ᵐ[MeasureTheory.volume.restrict covRefBall] 0 :=
      (MeasureTheory.lintegral_eq_zero_iff' (cov_jacobian_measurable.ennreal_ofReal).aemeasurable).mp heq0
    have hvol_pos : 0 < MeasureTheory.volume covRefBall :=
      Metric.measure_ball_pos volume 0 (by norm_num)
    have hcov_open : IsOpen covRefBall := Metric.isOpen_ball
    haveI : (ae (MeasureTheory.volume.restrict covRefBall)).NeBot :=
      ae_neBot.mpr fun h => hvol_pos.ne' (by simpa using congrArg (fun ν => ν Set.univ) h)
    obtain ⟨x, hx_mem, hx0⟩ := ((ae_restrict_mem hcov_open.measurableSet).and h_ae0).exists
    rw [covRefBall, Metric.mem_ball, dist_zero_right] at hx_mem
    have hop_lt : ‖su3ToOp (su3HermMatrix x)‖ < Real.pi / 3 := by
      have h1 := su3_herm_op_norm_le_five_norm x
      linarith [Real.pi_gt_three]
    have hinj := su3_leftTrivializedDExp_injective hop_lt
    let e := LinearEquiv.ofInjectiveEndo (su3LeftTrivializedDExp x) hinj
    have hdet_ne : LinearMap.det (su3LeftTrivializedDExp x) ≠ 0 := by
      intro hdet0
      have hprod : LinearMap.det (e : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) *
          LinearMap.det (e.symm : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = 1 := by
        rw [← LinearMap.det_comp]
        have hc : (e : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)).comp
            (e.symm : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = LinearMap.id := by
          ext v k; simp
        rw [hc, LinearMap.det_id]
      have hcoe : (e : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = su3LeftTrivializedDExp x := by
        ext v k; rfl
      rw [hcoe, hdet0, zero_mul] at hprod
      exact zero_ne_one hprod
    have hj_pos : 0 < su3ExpChartJacobian x := abs_pos.mpr hdet_ne
    have hpos_enn : (0 : ENNReal) < ENNReal.ofReal (su3ExpChartJacobian x) :=
      ENNReal.ofReal_pos.mpr hj_pos
    change ENNReal.ofReal (su3ExpChartJacobian x) = 0 at hx0
    rw [hx0] at hpos_enn
    exact lt_irrefl 0 hpos_enn
  exact ⟨h_pos, h_le_top⟩

/-- Canonical normalization constant relating the normalized native Haar measure `compactGroupNativeHaar SU3Matrix`
pushed into `su3LogCoords` and `su3ExpChartJacobian dx`. -/
noncomputable def su3ExpChartHaarConst : ℝ :=
  (((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
    (su3ExpChart '' covRefBall)).toReal /
    (∫⁻ x in covRefBall, ENNReal.ofReal (su3ExpChartJacobian x) ∂MeasureTheory.volume).toReal

theorem su3_expChartHaarConst_pos :
    0 < su3ExpChartHaarConst := by
  unfold su3ExpChartHaarConst
  have hnum_pos : 0 < (((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
      Measure SU3Matrix) (su3ExpChart '' covRefBall)).toReal :=
    ENNReal.toReal_pos covRefBall_haar_pos.ne' (measure_ne_top _ _)
  obtain ⟨hden_pos, hden_ne_top⟩ := covRefBall_jacobian_integral_pos_and_ne_top
  have hden_pos_r : 0 < (∫⁻ x in covRefBall, ENNReal.ofReal (su3ExpChartJacobian x) ∂MeasureTheory.volume).toReal :=
    ENNReal.toReal_pos hden_pos.ne' hden_ne_top
  exact div_pos hnum_pos hden_pos_r

private lemma su3_haar_expChart_eq_jacobian_lintegral
    {r : ℝ} (hr_le : r ≤ 1 / 6)
    {E : Set (Fin 8 → ℝ)}
    (hE_sub : E ⊆ su3LogCoords '' su3ClassCostBall r)
    (hE_meas : MeasurableSet E) :
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
        (su3ExpChart '' E) =
      ∫⁻ y in E, ENNReal.ofReal (su3ExpChartHaarConst * su3ExpChartJacobian y) ∂MeasureTheory.volume := by
  classical
  let μ₀ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let A : Set SU3Matrix := su3ExpChart '' E
  let D₀ : Set SU3Matrix := su3ExpChart '' covRefBall
  let J : (Fin 8 → ℝ) → ENNReal := fun v => ENNReal.ofReal (su3ExpChartJacobian v)
  have hE_inter : E ∩ (su3LogCoords '' su3ClassCostBall r) = E := Set.inter_eq_left.mpr hE_sub
  have hA_meas : MeasurableSet A := by
    change MeasurableSet (su3ExpChart '' E)
    rw [← hE_inter]
    exact su3_expChart_image_measurableSet hr_le hE_meas
  have hD₀_meas : MeasurableSet D₀ := covRefBall_measurableSet_image
  have hsub16 : su3ClassCostBall r ⊆ su3ClassCostBall ((1 : ℝ) / 6) :=
    fun U hU => lt_of_lt_of_le hU hr_le
  have hA_sub : A ⊆ su3ClassCostBall r := by
    rintro U ⟨v, hv, rfl⟩
    obtain ⟨V, hV, rfl⟩ := hE_sub hv
    rwa [(su3_expChart_su3LogCoords_eq (hsub16 hV)).1]
  have h_log_eq : ∀ v ∈ su3LogCoords '' su3ClassCostBall r, su3LogCoords (su3ExpChart v) = v := by
    rintro v ⟨V, hV, rfl⟩
    exact su3_logCoords_su3ExpChart_eq
      (lt_trans (su3_logCoords_op_norm_lt_pi_div_three (hsub16 hV)) (by linarith [Real.pi_pos]))
  have hP_meas : MeasurableSet {p : SU3Matrix × (Fin 8 → ℝ) | p.2 ∈ covRefBall ∧ p.1 * su3ExpChart p.2 ∈ A} := by
    have hm1 : MeasurableSet {p : SU3Matrix × (Fin 8 → ℝ) | p.2 ∈ covRefBall} :=
      Metric.isOpen_ball.measurableSet.preimage measurable_snd
    have hmul_cont : Continuous (fun p : SU3Matrix × (Fin 8 → ℝ) => p.1 * su3ExpChart p.2) :=
      continuous_fst.mul (su3_expChart_continuous.comp continuous_snd)
    have hm2 : MeasurableSet {p : SU3Matrix × (Fin 8 → ℝ) | p.1 * su3ExpChart p.2 ∈ A} :=
      hA_meas.preimage hmul_cont.measurable
    exact hm1.inter hm2
  let P : Set (SU3Matrix × (Fin 8 → ℝ)) := {p | p.2 ∈ covRefBall ∧ p.1 * su3ExpChart p.2 ∈ A}
  let F : SU3Matrix → (Fin 8 → ℝ) → ENNReal := fun g x => P.indicator (fun p => J p.2) (g, x)
  have hF_meas : Measurable (Function.uncurry F) := by
    change Measurable (P.indicator (fun p : SU3Matrix × (Fin 8 → ℝ) => J p.2))
    exact (cov_jacobian_measurable.ennreal_ofReal.comp measurable_snd).indicator hP_meas
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ₀) (ν := MeasureTheory.volume)
    hF_meas.aemeasurable
  have hlhs_eq :
      (∫⁻ x, ∫⁻ g, F g x ∂μ₀ ∂MeasureTheory.volume) =
        μ₀ A * ∫⁻ x in covRefBall, J x ∂MeasureTheory.volume := by
    have hinner : ∀ x : Fin 8 → ℝ,
        (∫⁻ g, F g x ∂μ₀) = covRefBall.indicator (fun x => μ₀ A * J x) x := by
      intro x
      by_cases hx : x ∈ covRefBall
      · have hFx : (fun g => F g x) = ((· * su3ExpChart x) ⁻¹' A).indicator (fun _ => J x) := by
          funext g
          dsimp [F]
          by_cases hg : g * su3ExpChart x ∈ A
          · have hmem : (g, x) ∈ P := ⟨hx, hg⟩
            rw [Set.indicator_of_mem (a := (g, x)) (s := P) hmem,
              Set.indicator_of_mem (a := g) (s := (· * su3ExpChart x) ⁻¹' A) hg]
          · have hmem : (g, x) ∉ P := fun h => hg h.2
            rw [Set.indicator_of_notMem (a := (g, x)) (s := P) hmem,
              Set.indicator_of_notMem (a := g) (s := (· * su3ExpChart x) ⁻¹' A) hg]
        rw [hFx, lintegral_indicator (hA_meas.preimage (continuous_mul_right (su3ExpChart x)).measurable),
          setLIntegral_const, ← Measure.map_apply (continuous_mul_right (su3ExpChart x)).measurable hA_meas,
          su3_compact_haar_mul_right_invariant (su3ExpChart x),
          Set.indicator_of_mem (a := x) (s := covRefBall) hx, mul_comm]
      · have hFx : ∀ g, F g x = 0 := fun g => by
          have hmem : (g, x) ∉ P := fun h => hx h.1
          exact Set.indicator_of_notMem (a := (g, x)) (s := P) hmem _
        simp_rw [hFx]
        rw [lintegral_zero, Set.indicator_of_notMem (a := x) (s := covRefBall) hx]
    simp_rw [hinner]
    change ∫⁻ x, (covRefBall.indicator (fun x => μ₀ A * J x) x) ∂MeasureTheory.volume = _
    have hcov_meas : MeasurableSet covRefBall := Metric.isOpen_ball.measurableSet
    rw [lintegral_indicator hcov_meas]
    exact lintegral_const_mul _ (cov_jacobian_measurable.ennreal_ofReal)
  have hslice_eq : ∀ g : SU3Matrix,
      (∫⁻ x, F g x ∂MeasureTheory.volume) =
        ∫⁻ y in E, ({y : Fin 8 → ℝ | g⁻¹ * su3ExpChart y ∈ D₀}).indicator J y ∂MeasureTheory.volume := by
    intro g
    let φ : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x => su3LogCoords (g * su3ExpChart x)
    let s : Set (Fin 8 → ℝ) := {x : Fin 8 → ℝ | x ∈ covRefBall ∧ g * su3ExpChart x ∈ A}
    have hs_meas : MeasurableSet s :=
      hP_meas.preimage (measurable_const.prodMk measurable_id)
    have hF_eq : (fun x => F g x) = s.indicator J := by
      funext x
      dsimp [F]
      by_cases hx : (g, x) ∈ P
      · rw [Set.indicator_of_mem (a := (g, x)) (s := P) hx,
          Set.indicator_of_mem (a := x) (s := s) hx]
      · rw [Set.indicator_of_notMem (a := (g, x)) (s := P) hx,
          Set.indicator_of_notMem (a := x) (s := s) hx]
    rw [hF_eq, lintegral_indicator hs_meas]
    have h_inj : Set.InjOn φ s := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁_sub : g * su3ExpChart x₁ ∈ su3ClassCostBall ((1 : ℝ) / 6) := hsub16 (hA_sub hx₁.2)
      have hx₂_sub : g * su3ExpChart x₂ ∈ su3ClassCostBall ((1 : ℝ) / 6) := hsub16 (hA_sub hx₂.2)
      have h_mul_eq : g * su3ExpChart x₁ = g * su3ExpChart x₂ := by
        calc g * su3ExpChart x₁ = su3ExpChart (φ x₁) := (su3_expChart_su3LogCoords_eq hx₁_sub).1.symm
          _ = su3ExpChart (φ x₂) := by rw [heq]
          _ = g * su3ExpChart x₂ := (su3_expChart_su3LogCoords_eq hx₂_sub).1
      have hexp_eq : su3ExpChart x₁ = su3ExpChart x₂ := mul_left_cancel h_mul_eq
      have hx₁_norm : ‖su3ToOp (su3HermMatrix x₁)‖ < Real.pi := by
        have hx₁_b : ‖x₁‖ < (1 : ℝ) / 10 := by simpa [covRefBall, dist_zero_right] using hx₁.1
        have hle := su3_herm_op_norm_le_five_norm x₁
        linarith [Real.pi_gt_three]
      have hx₂_norm : ‖su3ToOp (su3HermMatrix x₂)‖ < Real.pi := by
        have hx₂_b : ‖x₂‖ < (1 : ℝ) / 10 := by simpa [covRefBall, dist_zero_right] using hx₂.1
        have hle := su3_herm_op_norm_le_five_norm x₂
        linarith [Real.pi_gt_three]
      calc x₁ = su3LogCoords (su3ExpChart x₁) := (su3_logCoords_su3ExpChart_eq hx₁_norm).symm
        _ = su3LogCoords (su3ExpChart x₂) := by rw [hexp_eq]
        _ = x₂ := su3_logCoords_su3ExpChart_eq hx₂_norm
    have hfderiv : ∀ x ∈ s, HasFDerivWithinAt φ (fderiv ℝ φ x) s x := by
      intro x hx
      obtain ⟨E_x, E_v, _, _, hL⟩ := su3_left_mul_expChart_hasFDerivAt_exact g hr_le hx.1 (hA_sub hx.2)
      rw [hL.fderiv]
      exact hL.hasFDerivWithinAt
    have hdet_eq : ∀ x ∈ s,
        ENNReal.ofReal |(fderiv ℝ φ x).det| * J (φ x) = J x := by
      intro x hx
      obtain ⟨E_x, E_v, hEx, hEv, hL⟩ := su3_left_mul_expChart_hasFDerivAt_exact g hr_le hx.1 (hA_sub hx.2)
      rw [hL.fderiv]
      have hL_det : (E_x.trans E_v.symm : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ)).det =
          LinearMap.det (su3LeftTrivializedDExp x) /
            LinearMap.det (su3LeftTrivializedDExp (φ x)) := by
        change LinearMap.det ((E_v.symm : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)).comp
            (E_x : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))) = _
        rw [LinearMap.det_comp, hEx]
        have hinv : LinearMap.det (E_v.symm : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) *
            LinearMap.det (E_v : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = 1 := by
          rw [← LinearMap.det_comp]
          have hc : (E_v.symm : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)).comp
              (E_v : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = LinearMap.id := by
            ext u k; simp
          rw [hc, LinearMap.det_id]
        have hEv_det : LinearMap.det (E_v : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) =
            LinearMap.det (su3LeftTrivializedDExp (φ x)) := by
          rw [hEv]
        rw [hEv_det] at hinv
        have hne : LinearMap.det (su3LeftTrivializedDExp (φ x)) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hinv; exact zero_ne_one hinv
        exact eq_div_of_mul_eq hne
          (by linear_combination (LinearMap.det (su3LeftTrivializedDExp x)) * hinv)
      have hJ_pos : 0 < su3ExpChartJacobian (φ x) := by
        have hEv_ne : LinearMap.det (E_v : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) ≠ 0 := by
          intro h0
          have hinv : LinearMap.det (E_v.symm : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) *
              LinearMap.det (E_v : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = 1 := by
            rw [← LinearMap.det_comp]
            have hc : (E_v.symm : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)).comp
                (E_v : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = LinearMap.id := by
              ext u k; simp
            rw [hc, LinearMap.det_id]
          rw [h0, mul_zero] at hinv
          exact zero_ne_one hinv
        rw [hEv] at hEv_ne
        exact abs_pos.mpr hEv_ne
      rw [hL_det, abs_div]
      change ENNReal.ofReal (su3ExpChartJacobian x / su3ExpChartJacobian (φ x)) *
          ENNReal.ofReal (su3ExpChartJacobian (φ x)) =
        ENNReal.ofReal (su3ExpChartJacobian x)
      have hJx_nn : 0 ≤ su3ExpChartJacobian x := by unfold su3ExpChartJacobian; positivity
      rw [← ENNReal.ofReal_mul (div_nonneg hJx_nn hJ_pos.le),
        div_mul_cancel₀ _ hJ_pos.ne']
    have harea := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      MeasureTheory.volume hs_meas hfderiv h_inj J
    have hs_eq : (∫⁻ x in s, J x ∂MeasureTheory.volume) =
        ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ φ x).det| * J (φ x) ∂MeasureTheory.volume :=
      setLIntegral_congr_fun hs_meas (fun x hx => (hdet_eq x hx).symm)
    have himg_eq : φ '' s = E ∩ {y : Fin 8 → ℝ | g⁻¹ * su3ExpChart y ∈ D₀} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx.2 with ⟨w, hwE, hw_eq⟩
        have hw_log : su3LogCoords (su3ExpChart w) = w := h_log_eq w (hE_sub hwE)
        have hyE : φ x ∈ E := by
          change su3LogCoords (g * su3ExpChart x) ∈ E
          rw [← hw_eq, hw_log]
          exact hwE
        have hyD : g⁻¹ * su3ExpChart (φ x) ∈ D₀ := by
          have h_exp : su3ExpChart (φ x) = g * su3ExpChart x :=
            (su3_expChart_su3LogCoords_eq (hsub16 (hA_sub hx.2))).1
          rw [h_exp, ← mul_assoc, inv_mul_cancel, one_mul]
          exact ⟨x, hx.1, rfl⟩
        exact ⟨hyE, hyD⟩
      · rintro ⟨hyE, ⟨x, hxB, hx_eq⟩⟩
        have hgx : g * su3ExpChart x = su3ExpChart y := by
          calc g * su3ExpChart x = g * (g⁻¹ * su3ExpChart y) := by rw [hx_eq]
            _ = su3ExpChart y := by rw [← mul_assoc, mul_inv_cancel, one_mul]
        have hgxA : g * su3ExpChart x ∈ A := by
          rw [hgx]; exact ⟨y, hyE, rfl⟩
        refine ⟨x, ⟨hxB, hgxA⟩, ?_⟩
        change su3LogCoords (g * su3ExpChart x) = y
        rw [hgx, h_log_eq y (hE_sub hyE)]
    let S_g : Set (Fin 8 → ℝ) := {y : Fin 8 → ℝ | g⁻¹ * su3ExpChart y ∈ D₀}
    have hS_g_meas : MeasurableSet S_g :=
      hD₀_meas.preimage ((continuous_const.mul su3_expChart_continuous).measurable)
    rw [hs_eq, ← harea, himg_eq, Set.inter_comm]
    change ∫⁻ y in S_g ∩ E, J y ∂MeasureTheory.volume =
      ∫⁻ y in E, S_g.indicator J y ∂MeasureTheory.volume
    rw [← Measure.restrict_restrict hS_g_meas, lintegral_indicator hS_g_meas]
  have hrhs_eq :
      (∫⁻ g, ∫⁻ x, F g x ∂MeasureTheory.volume ∂μ₀) =
        μ₀ D₀ * ∫⁻ y in E, J y ∂MeasureTheory.volume := by
    simp_rw [hslice_eq]
    let Q_set : Set (SU3Matrix × (Fin 8 → ℝ)) := {p | p.1⁻¹ * su3ExpChart p.2 ∈ D₀}
    have hQ_meas : MeasurableSet Q_set :=
      hD₀_meas.preimage ((continuous_inv.comp continuous_fst).mul
        (su3_expChart_continuous.comp continuous_snd)).measurable
    let G : SU3Matrix → (Fin 8 → ℝ) → ENNReal := fun g y => Q_set.indicator (fun p => J p.2) (g, y)
    have hG_meas : Measurable (Function.uncurry G) := by
      change Measurable (Q_set.indicator (fun p : SU3Matrix × (Fin 8 → ℝ) => J p.2))
      exact (cov_jacobian_measurable.ennreal_ofReal.comp measurable_snd).indicator hQ_meas
    have hG_lhs : ∀ g : SU3Matrix,
        (∫⁻ y in E, ({y : Fin 8 → ℝ | g⁻¹ * su3ExpChart y ∈ D₀}).indicator J y ∂MeasureTheory.volume) =
          ∫⁻ y in E, G g y ∂MeasureTheory.volume := by
      intro g
      refine setLIntegral_congr_fun hE_meas fun y _ => ?_
      dsimp [G]
      by_cases hy : g⁻¹ * su3ExpChart y ∈ D₀
      · have hmem : (g, y) ∈ Q_set := hy
        rw [Set.indicator_of_mem (a := y) (s := {y | g⁻¹ * su3ExpChart y ∈ D₀}) hy,
          Set.indicator_of_mem (a := (g, y)) (s := Q_set) hmem]
      · have hmem : (g, y) ∉ Q_set := hy
        rw [Set.indicator_of_notMem (a := y) (s := {y | g⁻¹ * su3ExpChart y ∈ D₀}) hy,
          Set.indicator_of_notMem (a := (g, y)) (s := Q_set) hmem]
    simp_rw [hG_lhs]
    have hswap2 := MeasureTheory.lintegral_lintegral_swap (μ := μ₀) (ν := MeasureTheory.volume.restrict E)
      hG_meas.aemeasurable
    rw [hswap2]
    have hinner2 : ∀ y : Fin 8 → ℝ, (∫⁻ g, G g y ∂μ₀) = μ₀ D₀ * J y := by
      intro y
      let h : SU3Matrix := su3ExpChart y
      let T_inv_h : SU3Matrix → SU3Matrix := fun g => g⁻¹ * h
      have hT_meas : Measurable T_inv_h :=
        (continuous_inv.mul continuous_const).measurable
      have hGy : (fun g => G g y) = (T_inv_h ⁻¹' D₀).indicator (fun _ => J y) := by
        funext g
        dsimp [G]
        by_cases hy : (g, y) ∈ Q_set
        · have hmem : g ∈ T_inv_h ⁻¹' D₀ := hy
          rw [Set.indicator_of_mem (a := (g, y)) (s := Q_set) hy,
            Set.indicator_of_mem (a := g) (s := T_inv_h ⁻¹' D₀) hmem]
        · have hmem : g ∉ T_inv_h ⁻¹' D₀ := hy
          rw [Set.indicator_of_notMem (a := (g, y)) (s := Q_set) hy,
            Set.indicator_of_notMem (a := g) (s := T_inv_h ⁻¹' D₀) hmem]
      have hmap_T : Measure.map T_inv_h μ₀ = μ₀ := by
        have hcomp : T_inv_h = (· * h) ∘ Inv.inv := rfl
        rw [hcomp, ← Measure.map_map (continuous_mul_right h).measurable continuous_inv.measurable,
          compact_group_native_haar_inversion_invariant SU3Matrix,
          su3_compact_haar_mul_right_invariant h]
      rw [hGy, lintegral_indicator (hD₀_meas.preimage hT_meas), setLIntegral_const,
        ← Measure.map_apply hT_meas hD₀_meas, hmap_T, mul_comm]
    simp_rw [hinner2]
    exact lintegral_const_mul _ cov_jacobian_measurable.ennreal_ofReal
  have h_id_both : μ₀ A * (∫⁻ x in covRefBall, J x ∂MeasureTheory.volume) =
      μ₀ D₀ * ∫⁻ y in E, J y ∂MeasureTheory.volume := by
    calc μ₀ A * (∫⁻ x in covRefBall, J x ∂MeasureTheory.volume)
        = ∫⁻ x, ∫⁻ g, F g x ∂μ₀ ∂MeasureTheory.volume := hlhs_eq.symm
      _ = ∫⁻ g, ∫⁻ x, F g x ∂MeasureTheory.volume ∂μ₀ := hswap.symm
      _ = μ₀ D₀ * ∫⁻ y in E, J y ∂MeasureTheory.volume := hrhs_eq
  obtain ⟨hI_pos, hI_neTop⟩ := covRefBall_jacobian_integral_pos_and_ne_top
  have hD₀_eq : μ₀ D₀ = ENNReal.ofReal su3ExpChartHaarConst *
      ∫⁻ x in covRefBall, J x ∂MeasureTheory.volume := by
    have hI_r_pos : 0 < (∫⁻ x in covRefBall, J x ∂MeasureTheory.volume).toReal :=
      ENNReal.toReal_pos hI_pos.ne' hI_neTop
    have hconst_eq : su3ExpChartHaarConst =
        (μ₀ D₀).toReal / (∫⁻ x in covRefBall, J x ∂MeasureTheory.volume).toReal := rfl
    calc μ₀ D₀
        = ENNReal.ofReal (μ₀ D₀).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ₀ D₀)).symm
      _ = ENNReal.ofReal (su3ExpChartHaarConst * (∫⁻ x in covRefBall, J x ∂MeasureTheory.volume).toReal) := by
          rw [hconst_eq, div_mul_cancel₀ _ hI_r_pos.ne']
      _ = ENNReal.ofReal su3ExpChartHaarConst *
            ENNReal.ofReal (∫⁻ x in covRefBall, J x ∂MeasureTheory.volume).toReal :=
          ENNReal.ofReal_mul su3_expChartHaarConst_pos.le
      _ = ENNReal.ofReal su3ExpChartHaarConst * ∫⁻ x in covRefBall, J x ∂MeasureTheory.volume := by
          rw [ENNReal.ofReal_toReal hI_neTop]
  rw [hD₀_eq, mul_assoc, mul_comm (∫⁻ x in covRefBall, J x ∂MeasureTheory.volume) _, ← mul_assoc] at h_id_both
  have hA_eq : μ₀ A = ENNReal.ofReal su3ExpChartHaarConst * ∫⁻ y in E, J y ∂MeasureTheory.volume :=
    (ENNReal.mul_left_inj hI_pos.ne' hI_neTop).mp (by simpa [mul_comm] using h_id_both)
  rw [hA_eq, ← lintegral_const_mul _ cov_jacobian_measurable.ennreal_ofReal]
  refine setLIntegral_congr_fun hE_meas fun y _ => ?_
  have hc_nn : 0 ≤ su3ExpChartHaarConst := su3_expChartHaarConst_pos.le
  rw [← ENNReal.ofReal_mul hc_nn]

end ExplicitJacobianDensity

/-- Construct `SU3ExpChartHaarChangeOfVariables r` for every `0 < r ≤ 1 / 6` with explicit
Jacobian Radon-Nikodym density `density v = su3ExpChartHaarConst * su3ExpChartJacobian v`. -/
noncomputable def su3ExpChartHaarChangeOfVariables
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 6) :
    SU3ExpChartHaarChangeOfVariables r := by
  let μ₀ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let S_r : Set (Fin 8 → ℝ) := su3LogCoords '' su3ClassCostBall r
  let vol_r : Measure (Fin 8 → ℝ) := MeasureTheory.volume.restrict S_r
  let ρ : (Fin 8 → ℝ) → ℝ := fun v => su3ExpChartHaarConst * su3ExpChartJacobian v
  refine
    { hr_pos := hr_pos
      hr_le := hr_le
      density := ρ
      density_measurable := measurable_const.mul cov_jacobian_measurable
      density_nonneg := fun v _ => mul_nonneg su3_expChartHaarConst_pos.le (abs_nonneg _)
      haar_restrict_eq_map := ?_ }
  let μ_map : Measure (Fin 8 → ℝ) := Measure.map su3LogCoords (μ₀.restrict (su3ClassCostBall r))
  have hS_r_open : IsOpen S_r := su3_classCostBall_logCoords_open hr_le
  have h_wd_eq_map : vol_r.withDensity (fun v => ENNReal.ofReal (ρ v)) = μ_map := by
    ext E hE
    rw [withDensity_apply _ hE]
    change ∫⁻ v in E, ENNReal.ofReal (ρ v) ∂(MeasureTheory.volume.restrict S_r) = _
    rw [Measure.restrict_restrict hE, su3_haar_map_logCoords_apply hr_le hE]
    have hE'_meas : MeasurableSet (E ∩ S_r) := hE.inter hS_r_open.measurableSet
    have hE'_sub : E ∩ S_r ⊆ S_r := Set.inter_subset_right
    have heq := su3_haar_expChart_eq_jacobian_lintegral hr_le hE'_sub hE'_meas
    exact heq.symm
  change μ₀.restrict (su3ClassCostBall r) =
    Measure.map su3ExpChart (vol_r.withDensity (fun v => ENNReal.ofReal (ρ v)))
  rw [h_wd_eq_map]
  classical
  let f : SU3Matrix → (Fin 8 → ℝ) := (su3ClassCostBall ((1 : ℝ) / 6)).indicator su3LogCoords
  have hf_meas : Measurable f := su3_logCoords_indicator_measurable
  have hf_ae : f =ᵐ[μ₀.restrict (su3ClassCostBall r)] su3LogCoords := by
    filter_upwards [ae_restrict_mem (isOpen_su3_class_cost_ball r).measurableSet] with U hU
    exact Set.indicator_of_mem (a := U) (s := su3ClassCostBall ((1 : ℝ) / 6))
      (lt_of_lt_of_le hU hr_le) su3LogCoords
  have h_map_f : μ_map = Measure.map f (μ₀.restrict (su3ClassCostBall r)) :=
    Measure.map_congr hf_ae.symm
  rw [h_map_f, Measure.map_map su3_expChart_continuous.measurable hf_meas]
  have hcomp_ae :
      (su3ExpChart ∘ f) =ᵐ[μ₀.restrict (su3ClassCostBall r)] id := by
    filter_upwards [ae_restrict_mem (isOpen_su3_class_cost_ball r).measurableSet] with U hU
    have hU' : U ∈ su3ClassCostBall ((1 : ℝ) / 6) := lt_of_lt_of_le hU hr_le
    change su3ExpChart (f U) = U
    dsimp [f]
    rw [Set.indicator_of_mem (a := U) (s := su3ClassCostBall ((1 : ℝ) / 6)) hU',
      (su3_expChart_su3LogCoords_eq hU').1]
  rw [Measure.map_congr hcomp_ae, Measure.map_id]

/-- Uniqueness of the exponential-chart Radon-Nikodym density on `su3ClassCostBall r` (`r ≤ 1 / 6`):
ANY `cov : SU3ExpChartHaarChangeOfVariables r` satisfies
`cov.density =ᵐ[volume.restrict (su3LogCoords '' su3ClassCostBall r)] fun v => su3ExpChartHaarConst * su3ExpChartJacobian v`. -/
theorem su3_expChartHaarChangeOfVariables_density_ae_eq
    {r : ℝ} (cov : SU3ExpChartHaarChangeOfVariables r) :
    cov.density =ᵐ[MeasureTheory.volume.restrict (su3LogCoords '' su3ClassCostBall r)]
      (fun v => su3ExpChartHaarConst * su3ExpChartJacobian v) := by
  classical
  let S_r : Set (Fin 8 → ℝ) := su3LogCoords '' su3ClassCostBall r
  let vol_r : Measure (Fin 8 → ℝ) := MeasureTheory.volume.restrict S_r
  let f : SU3Matrix → (Fin 8 → ℝ) := (su3ClassCostBall ((1 : ℝ) / 6)).indicator su3LogCoords
  have hf_meas : Measurable f := su3_logCoords_indicator_measurable
  let μ₀ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  have hcomp_ae : (f ∘ su3ExpChart) =ᵐ[vol_r] id := by
    filter_upwards [ae_restrict_mem (su3_classCostBall_logCoords_open cov.hr_le).measurableSet] with v hv
    rcases hv with ⟨U, hU, rfl⟩
    have hU16 : U ∈ su3ClassCostBall ((1 : ℝ) / 6) := lt_of_lt_of_le hU cov.hr_le
    change f (su3ExpChart (su3LogCoords U)) = su3LogCoords U
    rw [(su3_expChart_su3LogCoords_eq hU16).1]
    exact Set.indicator_of_mem hU16 su3LogCoords
  have h_push :
      ∀ d : (Fin 8 → ℝ) → ℝ, Measurable d →
        μ₀.restrict (su3ClassCostBall r) =
          Measure.map su3ExpChart (vol_r.withDensity (fun v => ENNReal.ofReal (d v))) →
        Measure.map f (μ₀.restrict (su3ClassCostBall r)) =
          vol_r.withDensity (fun v => ENNReal.ofReal (d v)) := by
    intro d hd hmap
    have hcomp_wd : (f ∘ su3ExpChart) =ᵐ[vol_r.withDensity (fun v => ENNReal.ofReal (d v))] id :=
      withDensity_absolutelyContinuous vol_r (fun v => ENNReal.ofReal (d v)) hcomp_ae
    rw [hmap, Measure.map_map hf_meas su3_expChart_continuous.measurable,
      Measure.map_congr hcomp_wd, Measure.map_id]
  let cov0 := su3ExpChartHaarChangeOfVariables cov.hr_pos cov.hr_le
  have hwd_eq :
      vol_r.withDensity (fun v => ENNReal.ofReal (cov.density v)) =
        vol_r.withDensity (fun v => ENNReal.ofReal (cov0.density v)) := by
    rw [← h_push cov.density cov.density_measurable cov.haar_restrict_eq_map,
      h_push cov0.density cov0.density_measurable cov0.haar_restrict_eq_map]
  have hrn₁ := Measure.rnDeriv_withDensity vol_r (cov.density_measurable.ennreal_ofReal)
  have hrn₂ := Measure.rnDeriv_withDensity vol_r (cov0.density_measurable.ennreal_ofReal)
  have hae_enn :
      (fun v => ENNReal.ofReal (cov.density v)) =ᵐ[vol_r]
        (fun v => ENNReal.ofReal (cov0.density v)) := by
    filter_upwards [hrn₁, hrn₂] with v hv1 hv2
    rw [← hv1, ← hv2, hwd_eq]
  filter_upwards [ae_restrict_mem (su3_classCostBall_logCoords_open cov.hr_le).measurableSet, hae_enn]
    with v hvS hv_eq
  have hc1 : 0 ≤ cov.density v := cov.density_nonneg v hvS
  have hc2 : 0 ≤ cov0.density v := cov0.density_nonneg v hvS
  exact (ENNReal.ofReal_eq_ofReal_iff hc1 hc2).mp hv_eq

/-- Value of the canonical exponential-chart Haar density at `0`: `(su3ExpChartHaarChangeOfVariables ...).density 0 = su3ExpChartHaarConst`. -/
theorem su3_expChartHaarChangeOfVariables_density_zero
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 6) :
    (su3ExpChartHaarChangeOfVariables hr_pos hr_le).density 0 = su3ExpChartHaarConst := by
  change su3ExpChartHaarConst * su3ExpChartJacobian 0 = su3ExpChartHaarConst
  rw [su3_expChartJacobian_zero, mul_one]

/-- **Explicit `O(‖v‖ ^ 2)` bound on the canonical Haar exponential-chart Radon-Nikodym density:**
for every `0 < r ≤ 1 / 6` and every `U ∈ su3ClassCostBall r`, letting `v := su3LogCoords U`,
both the relative deviation `|cov.density v / cov.density 0 - 1|` and absolute deviation
`|cov.density v - su3ExpChartHaarConst|` satisfy explicit `O(‖v‖ ^ 2)` bounds. -/
theorem su3_expChartHaarDensity_quad_bound
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 6)
    {U : SU3Matrix} (hU : U ∈ su3ClassCostBall r) :
    let cov := su3ExpChartHaarChangeOfVariables hr_pos hr_le
    let v := su3LogCoords U
    |cov.density v / cov.density 0 - 1| ≤ su3JacobianQuadConst * ‖v‖ ^ 2 ∧
      |cov.density v - su3ExpChartHaarConst| ≤ su3ExpChartHaarConst * su3JacobianQuadConst * ‖v‖ ^ 2 := by
  intro cov v
  have hj := (su3_expChartJacobian_sub_one_le_on_ball hr_le hU).1
  have hc_pos : 0 < su3ExpChartHaarConst := su3_expChartHaarConst_pos
  have hc_ne : su3ExpChartHaarConst ≠ 0 := hc_pos.ne'
  have hcov0 : cov.density 0 = su3ExpChartHaarConst :=
    su3_expChartHaarChangeOfVariables_density_zero hr_pos hr_le
  have hcov_v : cov.density v = su3ExpChartHaarConst * su3ExpChartJacobian v := rfl
  constructor
  · rw [hcov0, hcov_v, mul_div_cancel_left₀ _ hc_ne]
    exact hj
  · rw [hcov_v]
    calc |su3ExpChartHaarConst * su3ExpChartJacobian v - su3ExpChartHaarConst|
        = |su3ExpChartHaarConst * (su3ExpChartJacobian v - 1)| := by ring_nf
      _ = su3ExpChartHaarConst * |su3ExpChartJacobian v - 1| := by
          rw [abs_mul, abs_of_pos hc_pos]
      _ ≤ su3ExpChartHaarConst * (su3JacobianQuadConst * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hj hc_pos.le
      _ = su3ExpChartHaarConst * su3JacobianQuadConst * ‖v‖ ^ 2 := by ring

/-- Almost-everywhere `O(‖v‖ ^ 2)` Radon-Nikodym density bound for ANY inhabitant
`cov : SU3ExpChartHaarChangeOfVariables r` (`0 < r ≤ 1 / 6`). -/
theorem su3_expChartHaarChangeOfVariables_quad_bound_ae
    {r : ℝ} (cov : SU3ExpChartHaarChangeOfVariables r) :
    ∀ᵐ v ∂(MeasureTheory.volume.restrict (su3LogCoords '' su3ClassCostBall r)),
      |cov.density v - su3ExpChartHaarConst| ≤ su3ExpChartHaarConst * su3JacobianQuadConst * ‖v‖ ^ 2 := by
  have hae := su3_expChartHaarChangeOfVariables_density_ae_eq cov
  filter_upwards [ae_restrict_mem (su3_classCostBall_logCoords_open cov.hr_le).measurableSet, hae]
    with v hvS hv_eq
  rcases hvS with ⟨U, hU, rfl⟩
  rw [hv_eq]
  exact (su3_expChartHaarDensity_quad_bound cov.hr_pos cov.hr_le hU).2

end LocalDiffeomorphismAndAC

section GaussianScaleHaarCubeConsumption

/-!
### Gaussian-Scale Finite-Cube Consumption of Haar Radon-Nikodym Density & `plaquetteActivity`

#### Source Attribution
- **Wilson lattice action & chessboard suppression:**
  K. G. Wilson, *Physical Review D* 10 (1974), 2445–2459, DOI `10.1103/PhysRevD.10.2445`.
- **Maximal-tree gauge fixing:**
  K. Osterwalder and E. Seiler, *Annals of Physics* 110 (1978), 440–471, DOI `10.1016/0003-4916(78)90039-8`.
- **Small-field block expansion & exponential-chart Lie-algebra quadratic approximation:**
  T. Bałaban, *Communications in Mathematical Physics* 122 (1989), 175–202, DOI `10.1007/BF01257412`;
  B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer, 2015, DOI `10.1007/978-3-319-13467-3`.
-/

private lemma cov_prod_one_add_sub_one_le_fintype
    {ι : Type*} [Fintype ι] (b : ι → ℝ) (ε M : ℝ)
    (hε : 0 ≤ ε) (h1M : 1 + ε ≤ M) (hb : ∀ i : ι, |b i| ≤ ε) :
    |(∏ i : ι, (1 + b i)) - 1| ≤ (Fintype.card ι : ℝ) * M ^ Fintype.card ι * ε := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← Fintype.prod_equiv e (fun k => 1 + b (e k)) (fun i => 1 + b i) (fun _ => rfl)]
  exact cov_prod_one_add_sub_one_le (Fintype.card ι) (fun k => b (e k)) ε M hε h1M
    (fun k => hb (e k))

/-- **Joint Gaussian-scale Gibbs probability combining Haar RN density & cube `plaquetteActivity`:**
consumes `su3_even_L_cube_activity_prod_sub_quad_prob_gaussian_scale` (bypassing `r ^ (-130)`)
together with `su3_expChartHaarDensity_quad_bound` on `cov := su3ExpChartHaarChangeOfVariables (1/6)`
under the polynomial-in-`(R + 1, δ⁻¹/²)` threshold `su3GaussianCubeBeta R δ ≤ β`. -/
theorem su3_even_L_cube_gaussian_scale_haar_and_activity_prob
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta R δ ≤ β) :
    let cov := su3ExpChartHaarChangeOfVariables (by norm_num : (0 : ℝ) < 1 / 6) le_rfl
    let r_G := su3GaussianScaleRadius R β
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_gaussian_cube_beta_ge_one R δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          {links |
            (∀ x μ, IsCubeLink x₀ R x μ →
              let U := su3CubeTreeGaugeLinks x₀ R links x μ
              let v := su3LogCoords U
              U ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
              ‖su3ToOp (su3HermMatrix v)‖ ≤ r_G ∧
              |cov.density v / cov.density 0 - 1| ≤ su3JacobianQuadConst * r_G ^ 2 ∧
              |cov.density v / cov.density 0 - 1| ≤
                36960 * su3JacobianQuadConst * (R + 1 : ℝ) ^ 2 * (Real.log β / β) ∧
              |cov.density v - su3ExpChartHaarConst| ≤
                su3ExpChartHaarConst * su3JacobianQuadConst * r_G ^ 2) ∧
            |(∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) -
                Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
              6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r_G * r_G ^ 3)})) := by
  intro cov r_G
  have hβ2 : 2 ≤ β := (su3_gaussian_cube_beta_ge_two R δ).trans hβ
  have hβ0 : 0 ≤ β := by linarith
  have hr_sq : r_G ^ 2 = (R + 1 : ℝ) ^ 2 * (36960 * Real.log β / β) := by
    have hlog : 0 ≤ Real.log β := (Real.log_pos (by linarith)).le
    have harg_nn : 0 ≤ 36960 * Real.log β / β := by positivity
    dsimp [r_G, su3GaussianScaleRadius]
    rw [mul_pow, Real.sq_sqrt harg_nn]
  have hprob := su3_even_L_cube_activity_prod_sub_quad_prob_gaussian_scale L hEven hRL x₀ hδ hβ
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β (by linarith [su3_gaussian_cube_beta_ge_one R δ]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      {links |
        (∀ x μ, IsCubeLink x₀ R x μ →
          su3CubeTreeGaugeLinks x₀ R links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
          ‖su3ToOp (su3HermMatrix (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)))‖ ≤ r_G) ∧
        |(∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) -
            Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
          6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r_G * r_G ^ 3)} ⊆
      {links |
        (∀ x μ, IsCubeLink x₀ R x μ →
          let U := su3CubeTreeGaugeLinks x₀ R links x μ
          let v := su3LogCoords U
          U ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
          ‖su3ToOp (su3HermMatrix v)‖ ≤ r_G ∧
          |cov.density v / cov.density 0 - 1| ≤ su3JacobianQuadConst * r_G ^ 2 ∧
          |cov.density v / cov.density 0 - 1| ≤
            36960 * su3JacobianQuadConst * (R + 1 : ℝ) ^ 2 * (Real.log β / β) ∧
          |cov.density v - su3ExpChartHaarConst| ≤
            su3ExpChartHaarConst * su3JacobianQuadConst * r_G ^ 2) ∧
        |(∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) -
            Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
          6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r_G * r_G ^ 3)} := by
    intro links hlinks
    refine ⟨fun x μ hlink => ?_, hlinks.2⟩
    rcases hlinks.1 x μ hlink with ⟨hU, hop_le⟩
    have hv_le_op : ‖su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)‖ ≤ r_G :=
      (cov_norm_le_op_norm _).trans hop_le
    have hv_sq : ‖su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)‖ ^ 2 ≤ r_G ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_le_op 2
    obtain ⟨hrel, habs⟩ := su3_expChartHaarDensity_quad_bound (by norm_num : (0 : ℝ) < 1 / 6) le_rfl hU
    have hJq_nn : 0 ≤ su3JacobianQuadConst := by unfold su3JacobianQuadConst; positivity
    have hrel_r : |cov.density (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)) / cov.density 0 - 1| ≤
        su3JacobianQuadConst * r_G ^ 2 :=
      hrel.trans (mul_le_mul_of_nonneg_left hv_sq hJq_nn)
    have hrel_log : |cov.density (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)) / cov.density 0 - 1| ≤
        36960 * su3JacobianQuadConst * (R + 1 : ℝ) ^ 2 * (Real.log β / β) := by
      refine hrel_r.trans_eq ?_
      rw [hr_sq]
      ring
    have habs_r : |cov.density (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)) - su3ExpChartHaarConst| ≤
        su3ExpChartHaarConst * su3JacobianQuadConst * r_G ^ 2 := by
      refine habs.trans (mul_le_mul_of_nonneg_left hv_sq ?_)
      exact mul_nonneg su3_expChartHaarConst_pos.le hJq_nn
    exact ⟨hU, hop_le, hrel_r, hrel_log, habs_r⟩
  exact hprob.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- Internal non-tree link indices of the `[0..R]^4` cube at `x₀`. -/
def SU3CubeInternalNonTreeIndex (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) : Type :=
  {e : SU3CubeNonTreeIndex L x₀ R // IsCubeLink x₀ R e.1.1 e.1.2}

/-- External non-tree link indices outside the `[0..R]^4` cube at `x₀`. -/
def SU3CubeExternalNonTreeIndex (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) : Type :=
  {e : SU3CubeNonTreeIndex L x₀ R // ¬ IsCubeLink x₀ R e.1.1 e.1.2}

noncomputable instance instFintypeSU3CubeInternalNonTreeIndex
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Fintype (SU3CubeInternalNonTreeIndex L x₀ R) := by
  classical
  exact Subtype.fintype _

noncomputable instance instFintypeSU3CubeExternalNonTreeIndex
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Fintype (SU3CubeExternalNonTreeIndex L x₀ R) := by
  classical
  exact Subtype.fintype _

/-- Combine internal and external non-tree link configurations into `SU3CubeNonTreeIndex L x₀ R → SU3Matrix`. -/
noncomputable def su3CubeSplitCombine
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in : SU3CubeInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CubeExternalNonTreeIndex L x₀ R → SU3Matrix) :
    SU3CubeNonTreeIndex L x₀ R → SU3Matrix :=
  fun e => by
    classical
    exact if h : IsCubeLink x₀ R e.1.1 e.1.2 then u_in ⟨e, h⟩ else u_ext ⟨e, h⟩

private lemma cov_cube_tree_gauge_insertOnes_fixed
    {L R : ℕ} [NeZero L] (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (u_nt : SU3CubeNonTreeIndex L x₀ R → SU3Matrix) :
    ∀ x μ, IsCubeLink x₀ R x μ →
      su3CubeTreeGaugeLinks x₀ R (su3CubeTreeGaugeInsertOnes x₀ R u_nt) x μ =
        su3CubeTreeGaugeInsertOnes x₀ R u_nt x μ := by
  let links := su3CubeTreeGaugeInsertOnes (L := L) x₀ R u_nt
  let g := su3CubeTreeGauge x₀ R links
  have htree_one : ∀ x μ, IsCubeTreeEdge x₀ R x μ → links x μ = 1 := by
    intro x μ hm
    dsimp [links, su3CubeTreeGaugeInsertOnes]
    simp [hm]
  have hroot : g x₀ = 1 := su3_cube_tree_gauge_at_root hRL x₀ links
  have hstep : ∀ (x : FourDimensionalTorusSite L) (μ : Fin 4),
      IsCubeTreeEdge x₀ R x μ → g x = 1 → g (fourDimensionalShift x μ) = 1 := by
    intro x μ hm hgx
    have hf := su3_cube_tree_gauge_fixes_tree hRL x₀ links hm
    have h1 : g x * links x μ * (g (fourDimensionalShift x μ))⁻¹ = 1 := hf
    rw [hgx, htree_one x μ hm, one_mul, one_mul] at h1
    calc g (fourDimensionalShift x μ)
        = ((g (fourDimensionalShift x μ))⁻¹)⁻¹ := (inv_inv _).symm
      _ = 1 := by rw [h1, inv_one]
  have hshift4 : ∀ (i₀ i₁ i₂ i₃ : ℕ) (μ : Fin 4),
      fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) μ =
        su3CubeSite x₀ (Function.update (cube4 i₀ i₁ i₂ i₃) μ (cube4 i₀ i₁ i₂ i₃ μ + 1)) := by
    intro i₀ i₁ i₂ i₃ μ
    ext α
    by_cases hα : α = μ
    · subst hα; simp [fourDimensionalShift, su3CubeSite, Nat.cast_add, add_assoc]
    · simp [fourDimensionalShift, su3CubeSite, hα]
  have hcube4 : ∀ i₀ i₁ i₂ i₃ : ℕ, i₀ ≤ R → i₁ ≤ R → i₂ ≤ R → i₃ ≤ R →
      g (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) = 1 := by
    intro i₀ i₁ i₂ i₃ h0 h1 h2 h3
    have hi0 : g (su3CubeSite x₀ (cube4 i₀ 0 0 0)) = 1 := by
      induction i₀ with
      | zero =>
        have hz : su3CubeSite x₀ (cube4 0 0 0 0) = x₀ := by
          ext α; fin_cases α <;> simp [su3CubeSite, cube4]
        rw [hz]
        exact hroot
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 k 0 0 0)) 0 =
            su3CubeSite x₀ (cube4 (k + 1) 0 0 0) := by
          rw [hshift4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 0 ⟨k, 0, 0, 0, by omega, Nat.zero_le R, Nat.zero_le R, Nat.zero_le R,
          Or.inl ⟨rfl, by omega, rfl, rfl, rfl⟩, rfl⟩ (ih (by omega))
    have hi1 : g (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) = 1 := by
      induction i₁ with
      | zero => exact hi0
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ k 0 0)) 1 =
            su3CubeSite x₀ (cube4 i₀ (k + 1) 0 0) := by
          rw [hshift4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 1 ⟨i₀, k, 0, 0, h0, by omega, Nat.zero_le R, Nat.zero_le R,
          Or.inr (Or.inl ⟨rfl, by omega, rfl, rfl⟩), rfl⟩ (ih (by omega))
    have hi2 : g (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) = 1 := by
      induction i₂ with
      | zero => exact hi1
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ k 0)) 2 =
            su3CubeSite x₀ (cube4 i₀ i₁ (k + 1) 0) := by
          rw [hshift4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 2 ⟨i₀, i₁, k, 0, h0, h1, by omega, Nat.zero_le R,
          Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)), rfl⟩ (ih (by omega))
    induction i₃ with
    | zero => exact hi2
    | succ k ih =>
      have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ k)) 3 =
          su3CubeSite x₀ (cube4 i₀ i₁ i₂ (k + 1)) := by
        rw [hshift4]; congr 1; ext α; fin_cases α <;> rfl
      rw [← hsh]
      exact hstep _ 3 ⟨i₀, i₁, i₂, k, h0, h1, h2, by omega,
        Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)), rfl⟩ (ih (by omega))
  have hg_one : ∀ y : FourDimensionalTorusSite L, g y = 1 := by
    intro y
    by_cases hy : ∃ c : Fin 4 → Fin (R + 1), su3CubeSite x₀ (fun α => (c α).val) = y
    · rcases hy with ⟨c, rfl⟩
      have hsite : su3CubeSite x₀ (fun α => (c α).val) =
          su3CubeSite x₀ (cube4 (c 0).val (c 1).val (c 2).val (c 3).val) := by
        ext α; fin_cases α <;> rfl
      rw [hsite]
      exact hcube4 (c 0).val (c 1).val (c 2).val (c 3).val
        (Nat.lt_succ_iff.mp (c 0).isLt) (Nat.lt_succ_iff.mp (c 1).isLt)
        (Nat.lt_succ_iff.mp (c 2).isLt) (Nat.lt_succ_iff.mp (c 3).isLt)
    · dsimp [g, su3CubeTreeGauge]
      rw [dif_neg hy]
  intro x μ _
  unfold su3CubeTreeGaugeLinks fourDimensionalGaugeTransform
  change g x * links x μ * (g (fourDimensionalShift x μ))⁻¹ = links x μ
  rw [hg_one x, hg_one (fourDimensionalShift x μ)]
  group

private lemma cov_lintegral_pi_prod
    {α : Type*} [MeasurableSpace α] :
    ∀ (ι : Type*) [Fintype ι] (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)]
      (f : (i : ι) → α → ENNReal) (_hf : ∀ i, Measurable (f i)),
      (∫⁻ v : ι → α, ∏ i : ι, f i (v i) ∂(Measure.pi μ)) =
        ∏ i : ι, ∫⁻ x : α, f i x ∂(μ i) := by
  intro ι hfin
  refine Fintype.induction_empty_option
    (P := fun ι _ =>
      ∀ (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)]
        (f : (i : ι) → α → ENNReal) (_hf : ∀ i, Measurable (f i)),
        (∫⁻ v : ι → α, ∏ i : ι, f i (v i) ∂(Measure.pi μ)) =
          ∏ i : ι, ∫⁻ x : α, f i x ∂(μ i)) ?_ ?_ ?_ ι
  · intro ι₁ ι₂ _ e ih μ _ f hf
    letI : Fintype ι₁ := Fintype.ofEquiv ι₂ e.symm
    let hmeas : Measurable (MeasurableEquiv.piCongrLeft (fun _ : ι₂ => α) e) :=
      (MeasurableEquiv.piCongrLeft (fun _ : ι₂ => α) e).measurable
    rw [← Measure.pi_map_piCongrLeft e μ]
    have hprod_meas : Measurable (fun v : ι₂ → α => ∏ i : ι₂, f i (v i)) :=
      Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [lintegral_map hprod_meas hmeas]
    have h_eq :
        (fun v : ι₁ → α =>
          ∏ i : ι₂, f i ((MeasurableEquiv.piCongrLeft (fun _ : ι₂ => α) e v) i)) =
          fun v : ι₁ → α => ∏ j : ι₁, f (e j) (v j) := by
      funext v
      rw [← e.prod_comp (fun i => f i ((MeasurableEquiv.piCongrLeft (fun _ : ι₂ => α) e v) i))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rw [h_eq, ih (fun j => μ (e j)) (fun j => f (e j)) (fun j => hf (e j))]
    exact e.prod_comp (fun i => ∫⁻ x : α, f i x ∂(μ i))
  · intro μ _ f _
    simp
  · intro ι₀ _ ih μ _ f hf
    let e_meas : ((i : ι₀) → α) × α ≃ᵐ ((i : Option ι₀) → α) :=
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι₀ => α)).symm
    have hmp :
        ((Measure.pi fun i : ι₀ => μ (some i)).prod (μ none)).map e_meas = Measure.pi μ :=
      Measure.pi_map_piOptionEquivProd (ι := ι₀) (β := fun _ : Option ι₀ => α) μ
    rw [← hmp]
    have hprod_meas : Measurable (fun v : Option ι₀ → α => ∏ i : Option ι₀, f i (v i)) :=
      Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [lintegral_map hprod_meas e_meas.measurable]
    have h_eq :
        (fun p : ((i : ι₀) → α) × α => ∏ i : Option ι₀, f i (e_meas p i)) =
          fun p : ((i : ι₀) → α) × α =>
            (∏ i : ι₀, f (some i) (p.1 i)) * f none p.2 := by
      funext p
      rw [Fintype.prod_option]
      have hnone : e_meas p none = p.2 := rfl
      have hsome : ∀ i : ι₀, e_meas p (some i) = p.1 i := fun i => rfl
      rw [hnone]
      simp_rw [hsome]
      ring
    rw [h_eq]
    have hf_fst : Measurable (fun v : ι₀ → α => ∏ i : ι₀, f (some i) (v i)) :=
      Finset.measurable_prod Finset.univ fun i _ => (hf (some i)).comp (measurable_pi_apply i)
    have hf_snd : Measurable (f none) := hf none
    rw [lintegral_prod_mul hf_fst.aemeasurable hf_snd.aemeasurable,
      ih (fun i => μ (some i)) (fun i => f (some i)) (fun i => hf (some i)),
      Fintype.prod_option, mul_comm]

private lemma cov_measure_pi_withDensity
    {α : Type*} [MeasurableSpace α]
    {ι : Type*} [Fintype ι] (ν : Measure α) [IsFiniteMeasure ν]
    (g : α → ENNReal) (hg : Measurable g) [SigmaFinite (ν.withDensity g)] :
    Measure.pi (fun _ : ι => ν.withDensity g) =
      (Measure.pi fun _ : ι => ν).withDensity (fun v => ∏ i : ι, g (v i)) := by
  classical
  refine Measure.pi_eq (μ := fun _ : ι => ν.withDensity g) fun s hs => ?_
  symm
  have hprod_meas : Measurable (fun v : ι → α => ∏ i : ι, g (v i)) :=
    Finset.measurable_prod Finset.univ fun i _ => hg.comp (measurable_pi_apply i)
  rw [withDensity_apply _ (.univ_pi hs)]
  have hind_eq :
      (∫⁻ v in Set.univ.pi s, (∏ i : ι, g (v i)) ∂(Measure.pi fun _ : ι => ν)) =
        ∫⁻ v, (∏ i : ι, (s i).indicator g (v i)) ∂(Measure.pi fun _ : ι => ν) := by
    rw [← lintegral_indicator (.univ_pi hs)]
    congr 1
    funext v
    by_cases hv : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hv]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (hv i trivial) g).symm
    · rw [Set.indicator_of_notMem hv]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hv
      rcases hv with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ g)
  rw [hind_eq, cov_lintegral_pi_prod ι (fun _ => ν) (fun i => (s i).indicator g)
    (fun i => hg.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply g (hs i)]

private lemma cov_op_norm_herm_continuous :
    Continuous (fun v : Fin 8 → ℝ => ‖su3ToOp (su3HermMatrix v)‖) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / 5, by positivity, fun w hw => ?_⟩
  rw [Real.dist_eq]
  have h1 : |‖su3ToOp (su3HermMatrix w)‖ - ‖su3ToOp (su3HermMatrix v)‖| ≤
      ‖su3ToOp (su3HermMatrix w) - su3ToOp (su3HermMatrix v)‖ :=
    abs_norm_sub_norm_le _ _
  have h2 : ‖su3ToOp (su3HermMatrix w) - su3ToOp (su3HermMatrix v)‖ ≤ 5 * dist w v := by
    rw [← map_sub, ← map_sub]
    calc ‖su3ToOp (su3HermMatrix (w - v))‖
        ≤ 5 * ‖w - v‖ := su3_herm_op_norm_le_five_norm (w - v)
      _ = 5 * dist w v := by rw [dist_eq_norm]
  calc |‖su3ToOp (su3HermMatrix w)‖ - ‖su3ToOp (su3HermMatrix v)‖|
      ≤ 5 * dist w v := h1.trans h2
    _ < 5 * (ε / 5) := by linarith
    _ = ε := by ring

/-- **Product-Haar finite-cube internal non-tree change of variables:**
for `cov := su3ExpChartHaarChangeOfVariables (1 / 6)` and any measurable `F`, integrating `F`
over the product small-field ball `Set.univ.pi (fun _ => su3ClassCostBall (1 / 6))` against
product Haar measure reduces to the `(8 * card ι_in)`-dimensional Lebesgue integral over
`Set.univ.pi (fun _ => su3LogCoords '' su3ClassCostBall (1 / 6))` weighted by
`∏ e, ENNReal.ofReal (cov.density (v e))`. -/
theorem su3_cube_internalNonTree_haar_chart_lintegral_eq
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {F : (SU3CubeInternalNonTreeIndex L x₀ R → SU3Matrix) → ENNReal} (hF : Measurable F) :
    let cov := su3ExpChartHaarChangeOfVariables (by norm_num : (0 : ℝ) < 1 / 6) le_rfl
    ∫⁻ u in Set.univ.pi (fun _ : SU3CubeInternalNonTreeIndex L x₀ R => su3ClassCostBall ((1 : ℝ) / 6)),
        F u
        ∂(Measure.pi fun _ : SU3CubeInternalNonTreeIndex L x₀ R =>
          ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)) =
      ∫⁻ v in Set.univ.pi (fun _ : SU3CubeInternalNonTreeIndex L x₀ R =>
          su3LogCoords '' su3ClassCostBall ((1 : ℝ) / 6)),
        (∏ e : SU3CubeInternalNonTreeIndex L x₀ R, ENNReal.ofReal (cov.density (v e))) *
          F (fun e => su3ExpChart (v e))
        ∂(Measure.pi fun _ : SU3CubeInternalNonTreeIndex L x₀ R => MeasureTheory.volume) := by
  intro cov
  let ι := SU3CubeInternalNonTreeIndex L x₀ R
  let μ_h : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let B : Set SU3Matrix := su3ClassCostBall ((1 : ℝ) / 6)
  let S : Set (Fin 8 → ℝ) := su3LogCoords '' B
  let ν : Measure (Fin 8 → ℝ) := MeasureTheory.volume.restrict S
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin 8 → ℝ) 2 := by
    rintro v ⟨U, hU, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (cov_norm_le_op_norm _).trans ((su3_logCoords_op_norm_lt_pi_div_three hU).le.trans
      (by linarith [Real.pi_lt_d2]))
  have hS_lt_top : MeasureTheory.volume S < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : Fin 8 → ℝ) 2).measure_lt_top.trans_le'
      (measure_mono hS_sub)
  haveI : IsFiniteMeasure ν := ⟨by simpa [ν] using hS_lt_top⟩
  have hcov_eq := cov.haar_restrict_eq_map
  have h_wd_univ :
      (ν.withDensity fun v => ENNReal.ofReal (cov.density v)) Set.univ < ⊤ := by
    calc (ν.withDensity fun v => ENNReal.ofReal (cov.density v)) Set.univ
        = Measure.map su3ExpChart
            (ν.withDensity fun v => ENNReal.ofReal (cov.density v)) Set.univ := by
            rw [Measure.map_apply su3_expChart_continuous.measurable MeasurableSet.univ]; rfl
      _ = (μ_h.restrict B) Set.univ := by rw [← hcov_eq]
      _ < ⊤ := measure_lt_top (μ_h.restrict B) Set.univ
  haveI : IsFiniteMeasure (ν.withDensity fun v => ENNReal.ofReal (cov.density v)) := ⟨h_wd_univ⟩
  have h_fin_map : IsFiniteMeasure (Measure.map su3ExpChart
      (ν.withDensity fun v => ENNReal.ofReal (cov.density v))) := by
    rw [← hcov_eq]
    infer_instance
  haveI : ∀ _ : ι, SigmaFinite (Measure.map su3ExpChart
      (ν.withDensity fun v => ENNReal.ofReal (cov.density v))) := fun _ => inferInstance
  have h_map_prod :
      (Measure.pi fun _ : ι => μ_h).restrict (Set.univ.pi fun _ : ι => B) =
        Measure.map (fun (v : ι → Fin 8 → ℝ) e => su3ExpChart (v e))
          ((Measure.pi fun _ : ι => ν).withDensity
            (fun v => ∏ e : ι, ENNReal.ofReal (cov.density (v e)))) := by
    rw [Measure.restrict_pi_pi]
    have h_pi_map :
        Measure.pi (fun _ : ι => μ_h.restrict B) =
          Measure.pi (fun _ : ι => Measure.map su3ExpChart
            (ν.withDensity (fun v => ENNReal.ofReal (cov.density v)))) := by
      congr 1; funext _; exact hcov_eq
    rw [h_pi_map, ← Measure.pi_map_pi (fun _ => su3_expChart_continuous.measurable.aemeasurable),
      cov_measure_pi_withDensity ν (fun v => ENNReal.ofReal (cov.density v))
        cov.density_measurable.ennreal_ofReal]
  have h_lift_meas : Measurable (fun (v : ι → Fin 8 → ℝ) (e : ι) => su3ExpChart (v e)) :=
    measurable_pi_lambda _ fun e => su3_expChart_continuous.measurable.comp (measurable_pi_apply e)
  have h_dens_meas : Measurable (fun v : ι → Fin 8 → ℝ =>
      ∏ e : ι, ENNReal.ofReal (cov.density (v e))) :=
    Finset.measurable_prod Finset.univ fun e _ =>
      cov.density_measurable.ennreal_ofReal.comp (measurable_pi_apply e)
  rw [h_map_prod, MeasureTheory.lintegral_map hF h_lift_meas]
  change (∫⁻ a : ι → Fin 8 → ℝ, (F ∘ fun v e => su3ExpChart (v e)) a
      ∂((Measure.pi fun _ : ι => ν).withDensity
        (fun v => ∏ e : ι, ENNReal.ofReal (cov.density (v e))))) = _
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
      h_dens_meas.aemeasurable (hF.comp h_lift_meas).aemeasurable,
    ← Measure.restrict_pi_pi]
  rfl

/-- **Gaussian-scale non-tree product-Haar integral reduction & joint density+activity comparison:**
on the Gaussian-scale ball `r_G := su3GaussianScaleRadius R β` (`su3GaussianCubeBeta R δ ≤ β`),
(a) the internal non-tree product Haar integral of the cube `plaquetteActivity` product reduces
exactly to the Lebesgue integral weighted by `∏ e, cov.density (v e)`, and
(b) for every Gaussian-scale coordinate configuration `v_in`, BOTH the product Haar RN density
deviation from `(su3ExpChartHaarConst) ^ card` AND the Wilson activity-product deviation from
`Real.exp (-su3CubeQuadAction)` satisfy explicit `O((R+1)^2 * log β / β)` and
`O((R+1)^7 * log β * sqrt(log β / β))` bounds. -/
theorem su3_cube_internalNonTree_gaussian_lintegral_and_comparison
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (_hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta R δ ≤ β)
    (u_ext : SU3CubeExternalNonTreeIndex L x₀ R → SU3Matrix) :
    let cov := su3ExpChartHaarChangeOfVariables (by norm_num : (0 : ℝ) < 1 / 6) le_rfl
    let r_G := su3GaussianScaleRadius R β
    let ι_in := SU3CubeInternalNonTreeIndex L x₀ R
    let B_G : Set SU3Matrix :=
      {U ∈ su3ClassCostBall ((1 : ℝ) / 6) | ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ ≤ r_G}
    let V_G : Set (Fin 8 → ℝ) :=
      {v ∈ su3LogCoords '' su3ClassCostBall ((1 : ℝ) / 6) | ‖su3ToOp (su3HermMatrix v)‖ ≤ r_G}
    (∫⁻ u_in in Set.univ.pi (fun _ : ι_in => B_G),
        (∏ p ∈ su3CubePlaquetteSet L x₀ R,
          ENNReal.ofReal (su3WilsonModel.plaquetteActivity L β p
            (su3CubeTreeGaugeInsertOnes x₀ R (su3CubeSplitCombine x₀ R u_in u_ext))))
        ∂(Measure.pi fun _ : ι_in =>
          ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)) =
      ∫⁻ v_in in Set.univ.pi (fun _ : ι_in => V_G),
        (∏ e : ι_in, ENNReal.ofReal (cov.density (v_in e))) *
          (∏ p ∈ su3CubePlaquetteSet L x₀ R,
            ENNReal.ofReal (su3WilsonModel.plaquetteActivity L β p
              (su3CubeTreeGaugeInsertOnes x₀ R
                (su3CubeSplitCombine x₀ R (fun e => su3ExpChart (v_in e)) u_ext))))
        ∂(Measure.pi fun _ : ι_in => MeasureTheory.volume)) ∧
    (∀ v_in ∈ Set.univ.pi (fun _ : ι_in => V_G),
      let links := su3CubeTreeGaugeInsertOnes x₀ R
        (su3CubeSplitCombine x₀ R (fun e => su3ExpChart (v_in e)) u_ext)
      (∀ e : ι_in,
        |cov.density (v_in e) / cov.density 0 - 1| ≤ su3JacobianQuadConst * r_G ^ 2) ∧
      |(∏ e : ι_in, cov.density (v_in e)) - su3ExpChartHaarConst ^ Fintype.card ι_in| ≤
        su3ExpChartHaarConst ^ Fintype.card ι_in *
          ((Fintype.card ι_in : ℝ) * (1 + su3JacobianQuadConst * r_G ^ 2) ^ Fintype.card ι_in *
            (su3JacobianQuadConst * r_G ^ 2)) ∧
      |(∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) -
          Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
        6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r_G * r_G ^ 3)) := by
  intro cov r_G ι_in B_G V_G
  have hβ2 : 2 ≤ β := (su3_gaussian_cube_beta_ge_two R δ).trans hβ
  have hβ0 : 0 ≤ β := by linarith
  have hr_nn : 0 ≤ r_G := (su3_gaussian_scale_radius_pos R hβ2).le
  let ins : (ι_in → SU3Matrix) → FourDimensionalGroupLinks SU3Matrix L :=
    fun u_in => su3CubeTreeGaugeInsertOnes x₀ R (su3CubeSplitCombine x₀ R u_in u_ext)
  have hins_meas : Measurable ins := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    dsimp [ins, su3CubeTreeGaugeInsertOnes, su3CubeSplitCombine]
    by_cases htree : IsCubeTreeEdge x₀ R x μ
    · simp [htree]
    · simp only [dif_neg htree]
      by_cases hcube : IsCubeLink x₀ R x μ
      · simp only [dif_pos hcube]
        exact measurable_pi_apply (⟨⟨(x, μ), htree⟩, hcube⟩ : ι_in)
      · simp only [dif_neg hcube]
        exact measurable_const
  have hact_meas : Measurable (fun u_in : ι_in → SU3Matrix =>
      ∏ p ∈ su3CubePlaquetteSet L x₀ R,
        ENNReal.ofReal (su3WilsonModel.plaquetteActivity L β p (ins u_in))) := by
    refine Finset.measurable_prod _ fun p _ => ?_
    have h_eval_link : ∀ (y : FourDimensionalTorusSite L) (α : Fin 4),
        Continuous (fun links : FourDimensionalGroupLinks SU3Matrix L => links y α) :=
      fun y α => (continuous_apply α).comp (continuous_apply y)
    have hp_cont : Continuous (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        su3WilsonModel.plaquetteActivity L β p links) := by
      unfold CompactGroupWilsonModel.plaquetteActivity CompactGroupWilsonModel.plaquetteObservable
      have hplaq_cont : Continuous (fun links : FourDimensionalGroupLinks SU3Matrix L =>
          fourDimensionalPlaquette links p.1 p.2.1 p.2.2) := by
        unfold fourDimensionalPlaquette
        refine Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) ?_
        · exact h_eval_link p.1 p.2.1
        · exact h_eval_link (fourDimensionalShift p.1 p.2.1) p.2.2
        · exact continuous_inv.comp (h_eval_link (fourDimensionalShift p.1 p.2.2) p.2.1)
        · exact continuous_inv.comp (h_eval_link p.1 p.2.2)
      exact Real.continuous_exp.comp (Continuous.neg (continuous_const.mul
        (su3_class_cost_continuous.comp hplaq_cont)))
    exact (hp_cont.measurable.comp hins_meas).ennreal_ofReal
  have hBG_eq : B_G = {U ∈ su3ClassCostBall ((1 : ℝ) / 6) |
      ‖su3ToOp (su3HermMatrix ((su3ClassCostBall ((1 : ℝ) / 6)).indicator su3LogCoords U))‖ ≤ r_G} := by
    ext U
    simp only [B_G, Set.mem_setOf_eq]
    by_cases hU : U ∈ su3ClassCostBall ((1 : ℝ) / 6)
    · simp only [hU, true_and, Set.indicator_of_mem hU]
    · constructor <;> intro h
      · exact False.elim (hU (by simpa [one_div] using h.1))
      · exact False.elim (hU (by simpa [one_div] using h.1))
  have hBG_meas : MeasurableSet B_G := by
    rw [hBG_eq]
    refine (isOpen_su3_class_cost_ball ((1 : ℝ) / 6)).measurableSet.inter ?_
    exact measurableSet_le
      (cov_op_norm_herm_continuous.measurable.comp su3_logCoords_indicator_measurable)
      measurable_const
  have hVG_meas : MeasurableSet V_G :=
    (su3_classCostBall_logCoords_open le_rfl).measurableSet.inter
      (measurableSet_le cov_op_norm_herm_continuous.measurable measurable_const)
  have hS_meas : MeasurableSet (su3LogCoords '' su3ClassCostBall ((1 : ℝ) / 6)) :=
    (su3_classCostBall_logCoords_open le_rfl).measurableSet
  have h1_one : (1 : SU3Matrix) ∈ su3ClassCostBall ((1 : ℝ) / 6) := by
    change su3ClassCost (1 : SU3Matrix) < 1 / 6
    have hc1 : su3ClassCost (1 : SU3Matrix) = 0 := by
      unfold su3ClassCost
      have htr : ((1 : SU3Matrix).1.trace).re = 3 := by simp
      rw [htr]
      norm_num
    rw [hc1]
    norm_num
  have hlog1 : su3LogCoords (1 : SU3Matrix) = 0 := by
    have h0_chart : su3ExpChart (0 : Fin 8 → ℝ) = 1 := by
      apply Subtype.ext
      apply su3ToOp.injective
      have h0 : Complex.I • su3ToOp (su3HermMatrix (0 : Fin 8 → ℝ)) = 0 := by
        rw [map_zero, map_zero]; ext x; simp
      change su3ToOp (su3ToOp.symm (NormedSpace.exp (Complex.I • su3ToOp (su3HermMatrix 0)))) =
        su3ToOp (1 : Matrix (Fin 3) (Fin 3) ℂ)
      rw [StarAlgEquiv.apply_symm_apply, h0, NormedSpace.exp_zero, map_one]
    have hnorm0 : ‖su3ToOp (su3HermMatrix (0 : Fin 8 → ℝ))‖ < Real.pi := by
      rw [map_zero, map_zero, norm_zero]
      exact Real.pi_pos
    simpa [h0_chart] using su3_logCoords_su3ExpChart_eq hnorm0
  constructor
  · let G_fn : (ι_in → SU3Matrix) → ENNReal := fun u_in =>
      ∏ p ∈ su3CubePlaquetteSet L x₀ R, ENNReal.ofReal (su3WilsonModel.plaquetteActivity L β p (ins u_in))
    let F : (ι_in → SU3Matrix) → ENNReal :=
      (Set.univ.pi fun _ : ι_in => B_G).indicator G_fn
    have hF_meas : Measurable F := hact_meas.indicator (.univ_pi fun _ => hBG_meas)
    have h1 := su3_cube_internalNonTree_haar_chart_lintegral_eq L x₀ R hF_meas
    have hsub_pi : (Set.univ.pi fun _ : ι_in => B_G) ⊆
        (Set.univ.pi fun _ : ι_in => su3ClassCostBall ((1 : ℝ) / 6)) :=
      Set.pi_mono fun _ _ U hU => hU.1
    have hlhs :
        ∫⁻ u_in in Set.univ.pi (fun _ : ι_in => B_G), G_fn u_in
            ∂(Measure.pi fun _ : ι_in =>
              ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)) =
          ∫⁻ u_in in Set.univ.pi (fun _ : ι_in => su3ClassCostBall ((1 : ℝ) / 6)), F u_in
            ∂(Measure.pi fun _ : ι_in =>
              ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)) := by
      rw [← lintegral_indicator (.univ_pi fun _ => hBG_meas),
        ← lintegral_indicator (.univ_pi fun _ => (isOpen_su3_class_cost_ball ((1 : ℝ) / 6)).measurableSet)]
      refine lintegral_congr fun u_in => ?_
      dsimp [F]
      rw [Set.indicator_indicator, Set.inter_eq_right.mpr hsub_pi]
    have hVsubS : (Set.univ.pi fun _ : ι_in => V_G) ⊆
        (Set.univ.pi fun _ : ι_in => su3LogCoords '' su3ClassCostBall ((1 : ℝ) / 6)) :=
      Set.pi_mono fun _ _ v hv => hv.1
    have hrhs :
        ∫⁻ v_in in Set.univ.pi (fun _ : ι_in => su3LogCoords '' su3ClassCostBall ((1 : ℝ) / 6)),
            (∏ e : ι_in, ENNReal.ofReal (cov.density (v_in e))) *
              F (fun e => su3ExpChart (v_in e))
            ∂(Measure.pi fun _ : ι_in => MeasureTheory.volume) =
          ∫⁻ v_in in Set.univ.pi (fun _ : ι_in => V_G),
            (∏ e : ι_in, ENNReal.ofReal (cov.density (v_in e))) *
              G_fn (fun e => su3ExpChart (v_in e))
            ∂(Measure.pi fun _ : ι_in => MeasureTheory.volume) := by
      have hcongr :
          ∫⁻ v_in in Set.univ.pi (fun _ : ι_in => su3LogCoords '' su3ClassCostBall ((1 : ℝ) / 6)),
              (∏ e : ι_in, ENNReal.ofReal (cov.density (v_in e))) *
                F (fun e => su3ExpChart (v_in e))
              ∂(Measure.pi fun _ : ι_in => MeasureTheory.volume) =
            ∫⁻ v_in in Set.univ.pi (fun _ : ι_in => su3LogCoords '' su3ClassCostBall ((1 : ℝ) / 6)),
              (Set.univ.pi fun _ : ι_in => V_G).indicator
                (fun v_in => (∏ e : ι_in, ENNReal.ofReal (cov.density (v_in e))) *
                  G_fn (fun e => su3ExpChart (v_in e))) v_in
              ∂(Measure.pi fun _ : ι_in => MeasureTheory.volume) := by
        refine setLIntegral_congr_fun (.univ_pi fun _ => hS_meas) fun v_in hvS => ?_
        have hmem_iff : (fun e : ι_in => su3ExpChart (v_in e)) ∈ (Set.univ.pi fun _ : ι_in => B_G) ↔
            v_in ∈ (Set.univ.pi fun _ : ι_in => V_G) := by
          constructor
          · intro hB e _
            rcases hB e trivial with ⟨hU, hop⟩
            rcases hvS e trivial with ⟨U0, hU0, hlog0⟩
            have hexp_eq : su3ExpChart (v_in e) = U0 := by
              rw [← hlog0]; exact (su3_expChart_su3LogCoords_eq hU0).1
            have hlog_eq : su3LogCoords (su3ExpChart (v_in e)) = v_in e := by
              rw [hexp_eq]; exact hlog0
            rw [hlog_eq] at hop
            exact ⟨hvS e trivial, hop⟩
          · intro hV e _
            rcases hV e trivial with ⟨⟨U0, hU0, hlog0⟩, hop⟩
            have hexp_eq : su3ExpChart (v_in e) = U0 := by
              rw [← hlog0]; exact (su3_expChart_su3LogCoords_eq hU0).1
            have hlog_eq : su3LogCoords (su3ExpChart (v_in e)) = v_in e := by
              rw [hexp_eq]; exact hlog0
            dsimp only
            rw [hexp_eq]
            refine ⟨hU0, ?_⟩
            rw [hlog0]
            exact hop
        by_cases hvV : v_in ∈ Set.univ.pi fun _ : ι_in => V_G
        · have hB_mem : (fun e : ι_in => su3ExpChart (v_in e)) ∈ Set.univ.pi fun _ : ι_in => B_G :=
            hmem_iff.mpr hvV
          rw [Set.indicator_of_mem hvV]
          dsimp [F]
          rw [Set.indicator_of_mem hB_mem]
        · have hB_nmem : (fun e : ι_in => su3ExpChart (v_in e)) ∉ Set.univ.pi fun _ : ι_in => B_G :=
            fun hB => hvV (hmem_iff.mp hB)
          rw [Set.indicator_of_notMem hvV]
          dsimp [F]
          rw [Set.indicator_of_notMem hB_nmem, mul_zero]
      rw [hcongr, ← lintegral_indicator (.univ_pi fun _ => hS_meas),
        ← lintegral_indicator (.univ_pi fun _ => hVG_meas)]
      refine lintegral_congr fun v_in => ?_
      rw [Set.indicator_indicator, Set.inter_eq_right.mpr hVsubS]
    exact hlhs.trans (h1.trans hrhs)
  · intro v_in hv_in
    have he_bounds : ∀ e : ι_in,
        su3ExpChart (v_in e) ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
        su3LogCoords (su3ExpChart (v_in e)) = v_in e ∧
        |cov.density (v_in e) / cov.density 0 - 1| ≤ su3JacobianQuadConst * r_G ^ 2 := by
      intro e
      rcases hv_in e trivial with ⟨⟨U0, hU0, hlog0⟩, hop⟩
      have hexp_eq : su3ExpChart (v_in e) = U0 := by
        rw [← hlog0]; exact (su3_expChart_su3LogCoords_eq hU0).1
      have hlog_eq : su3LogCoords (su3ExpChart (v_in e)) = v_in e := by
        rw [hexp_eq]; exact hlog0
      have hv_norm_le : ‖v_in e‖ ≤ r_G := (cov_norm_le_op_norm _).trans hop
      have hv_sq : ‖v_in e‖ ^ 2 ≤ r_G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_norm_le 2
      have hdens := (su3_expChartHaarDensity_quad_bound (by norm_num : (0 : ℝ) < 1 / 6) le_rfl hU0).1
      rw [hlog0] at hdens
      have hJq_nn : 0 ≤ su3JacobianQuadConst := by unfold su3JacobianQuadConst; positivity
      exact ⟨hexp_eq ▸ hU0, hlog_eq, hdens.trans (mul_le_mul_of_nonneg_left hv_sq hJq_nn)⟩
    have hcov0 : cov.density 0 = su3ExpChartHaarConst :=
      su3_expChartHaarChangeOfVariables_density_zero (by norm_num : (0 : ℝ) < 1 / 6) le_rfl
    have hc_pos : 0 < su3ExpChartHaarConst := su3_expChartHaarConst_pos
    have hJq_nn : 0 ≤ su3JacobianQuadConst := by unfold su3JacobianQuadConst; positivity
    have hε_nn : 0 ≤ su3JacobianQuadConst * r_G ^ 2 := mul_nonneg hJq_nn (sq_nonneg _)
    have hprod_dens :
        |(∏ e : ι_in, cov.density (v_in e)) - su3ExpChartHaarConst ^ Fintype.card ι_in| ≤
          su3ExpChartHaarConst ^ Fintype.card ι_in *
            ((Fintype.card ι_in : ℝ) * (1 + su3JacobianQuadConst * r_G ^ 2) ^ Fintype.card ι_in *
              (su3JacobianQuadConst * r_G ^ 2)) := by
      let b : ι_in → ℝ := fun e => cov.density (v_in e) / cov.density 0 - 1
      have hb_le : ∀ e : ι_in, |b e| ≤ su3JacobianQuadConst * r_G ^ 2 := fun e => (he_bounds e).2.2
      have h1_prod := cov_prod_one_add_sub_one_le_fintype b
        (su3JacobianQuadConst * r_G ^ 2) (1 + su3JacobianQuadConst * r_G ^ 2)
        hε_nn le_rfl hb_le
      have h_eq_prod : (∏ e : ι_in, cov.density (v_in e)) =
          su3ExpChartHaarConst ^ Fintype.card ι_in * ∏ e : ι_in, (1 + b e) := by
        calc (∏ e : ι_in, cov.density (v_in e))
            = ∏ e : ι_in, (su3ExpChartHaarConst * (1 + b e)) := by
                refine Finset.prod_congr rfl fun e _ => ?_
                dsimp [b]; rw [hcov0]
                have := hc_pos.ne'
                field_simp
                ring
          _ = su3ExpChartHaarConst ^ Fintype.card ι_in * ∏ e : ι_in, (1 + b e) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [h_eq_prod, ← mul_sub_one, abs_mul,
        abs_of_pos (pow_pos hc_pos (Fintype.card ι_in))]
      exact mul_le_mul_of_nonneg_left h1_prod (pow_nonneg hc_pos.le _)
    refine ⟨fun e => (he_bounds e).2.2, hprod_dens, ?_⟩
    let links := su3CubeTreeGaugeInsertOnes x₀ R
      (su3CubeSplitCombine x₀ R (fun e => su3ExpChart (v_in e)) u_ext)
    have hcube_bnd : ∀ x μ, IsCubeLink x₀ R x μ →
        su3CubeTreeGaugeLinks x₀ R links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
        ‖su3ToOp (su3HermMatrix (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)))‖ ≤ r_G := by
      intro x μ hcube
      rw [cov_cube_tree_gauge_insertOnes_fixed hRL x₀ _ x μ hcube]
      change links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
        ‖su3ToOp (su3HermMatrix (su3LogCoords (links x μ)))‖ ≤ r_G
      by_cases hm : IsCubeTreeEdge x₀ R x μ
      · have hl1 : links x μ = 1 := by
          dsimp [links, su3CubeTreeGaugeInsertOnes]; simp [hm]
        rw [hl1, hlog1, map_zero, map_zero, norm_zero]
        exact ⟨h1_one, hr_nn⟩
      · have hl_nt : links x μ = su3ExpChart (v_in ⟨⟨(x, μ), hm⟩, hcube⟩) := by
          dsimp [links, su3CubeTreeGaugeInsertOnes, su3CubeSplitCombine]
          simp [hm, hcube]
        rw [hl_nt, (he_bounds _).2.1]
        exact ⟨(he_bounds _).1, (hv_in _ trivial).2⟩
    have hact := su3_cube_action_sub_quad_action_le_of_bounds x₀ links hβ0 hr_nn hcube_bnd
    rw [su3_cube_plaquetteActivity_prod_eq]
    have ha_nn : 0 ≤ su3CubeAction L x₀ R links β := su3CubeAction_nonneg L x₀ R links hβ0
    have hb_nn : 0 ≤ su3CubeQuadAction L x₀ R links β := su3CubeQuadAction_nonneg L x₀ R links hβ0
    have hexp_diff :
        |Real.exp (-(su3CubeAction L x₀ R links β)) -
            Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
          |su3CubeAction L x₀ R links β - su3CubeQuadAction L x₀ R links β| := by
      have helper : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
        intro a b ha hab
        have hdiff_nn : 0 ≤ Real.exp (-a) - Real.exp (-b) := by
          linarith [Real.exp_le_exp.mpr (by linarith : -b ≤ -a)]
        rw [abs_of_nonneg hdiff_nn]
        have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by
          linarith [Real.add_one_le_exp (-(b - a))]
        have hexp_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h1_nn : 0 ≤ 1 - Real.exp (-(b - a)) := by
          linarith [Real.exp_le_one_iff.mpr (by linarith : -(b - a) ≤ 0)]
        rw [hfac]
        calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
            ≤ 1 * (b - a) := mul_le_mul hexp_le h1 h1_nn (by norm_num)
          _ = b - a := one_mul _
      rcases le_total (su3CubeAction L x₀ R links β) (su3CubeQuadAction L x₀ R links β) with hab | hba
      · simpa [abs_of_nonpos (sub_nonpos.mpr hab)] using
          helper (su3CubeAction L x₀ R links β) (su3CubeQuadAction L x₀ R links β) ha_nn hab
      · simpa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)] using
          helper (su3CubeQuadAction L x₀ R links β) (su3CubeAction L x₀ R links β) hb_nn hba
    exact hexp_diff.trans hact

end GaussianScaleHaarCubeConsumption

end RequestProject.YangMills
