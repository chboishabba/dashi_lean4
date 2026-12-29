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

/-- Construct `SU3ExpChartHaarChangeOfVariables r` via Radon-Nikodym (`Measure.withDensity_rnDeriv_eq`)
for every `0 < r ≤ 1 / 6`. -/
noncomputable def su3ExpChartHaarChangeOfVariables
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 6) :
    SU3ExpChartHaarChangeOfVariables r := by
  let μ₀ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let S_r : Set (Fin 8 → ℝ) := su3LogCoords '' su3ClassCostBall r
  let μ_map : Measure (Fin 8 → ℝ) := Measure.map su3LogCoords (μ₀.restrict (su3ClassCostBall r))
  let vol_r : Measure (Fin 8 → ℝ) := MeasureTheory.volume.restrict S_r
  let ρ_enn : (Fin 8 → ℝ) → ENNReal := μ_map.rnDeriv vol_r
  refine
    { hr_pos := hr_pos
      hr_le := hr_le
      density := fun v => (ρ_enn v).toReal
      density_measurable := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv μ_map vol_r)
      density_nonneg := fun _ _ => ENNReal.toReal_nonneg
      haar_restrict_eq_map := ?_ }
  have h_ac : μ_map ≪ vol_r :=
    su3_haar_map_logCoords_absolutelyContinuous_restrict hr_pos hr_le
  have h_rn : vol_r.withDensity ρ_enn = μ_map :=
    Measure.withDensity_rnDeriv_eq μ_map vol_r h_ac
  have h_lt_top : ∀ᵐ v ∂vol_r, ρ_enn v < ⊤ :=
    Measure.rnDeriv_lt_top μ_map vol_r
  have h_ae_eq : (fun v => ENNReal.ofReal (ρ_enn v).toReal) =ᵐ[vol_r] ρ_enn :=
    h_lt_top.mono fun v hv => ENNReal.ofReal_toReal hv.ne
  have h_wd : vol_r.withDensity (fun v => ENNReal.ofReal (ρ_enn v).toReal) = μ_map :=
    (withDensity_congr_ae h_ae_eq).trans h_rn
  change μ₀.restrict (su3ClassCostBall r) =
    Measure.map su3ExpChart (vol_r.withDensity (fun v => ENNReal.ofReal (ρ_enn v).toReal))
  rw [h_wd]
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

end LocalDiffeomorphismAndAC

end RequestProject.YangMills
