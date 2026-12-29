import YangMills.LiteralSU3CubeTreeExpChartLocalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite-Cube Gauge-Fixed Exponential-Chart Taylor Linearization for Literal SU(3)

## Source Attribution
- **External sources (finite-block small-field Taylor linearization & maximal-tree gauge):**
  - T. Bałaban, "Large Field Renormalization. I. The Basic Step of the R Operation",
    *Communications in Mathematical Physics* 122 (1989), 175–202,
    DOI `10.1007/BF01257412`
    (small-field Lie-algebra linearization on a tree-gauge-fixed finite block).
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (maximal-tree / axial gauge fixing on a finite hypercube).
  - B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
    2nd ed., Graduate Texts in Mathematics 222, Springer, 2015,
    DOI `10.1007/978-3-319-13467-3`
    (exponential chart `exp(i H)` and remainder bounds for `SU(3)`).
- **DASHI formalization & exact scope boundary:**
  - Reuses the exact literal `SU3Matrix` carrier, `su3ToOp`, `su3HermMatrix`, `su3ExpChart`,
    `su3LogCoords`, `su3_expChart_su3LogCoords_eq`, `su3_herm_matrix_coords_eq`,
    `su3ClassCostBall`, `su3_frobenius_sq_sub_one_eq_six_class_cost`, `su3CubeTreeGauge`,
    `su3_cube_tree_gauge_link_cost_le`, `su3_cube_tree_gauge_localization_deterministic`,
    `su3CubeLocalizationBeta`, and `su3_even_L_cube_tree_exp_chart_localization_prob`
    from `ab5a1bfc9072cd657595a3dcc599d0d2d4cbe529`.
  - Proves a local self-contained `NormedSpace.exp` quadratic remainder bound (without calling any
    `private` declaration in `LiteralSU3ExpChartHaarLowerBound.lean`) and Jordan-sine inversion on
    `su3ClassCostBall (1 / 6)`, giving honest `O(su3ClassCost U)` and `O(R ^ 2 / (R + 1) ^ 2)`
    first-order Taylor linearization bounds packaged on the `1 - δ` cube-localized Gibbs event.
  - **What is NOT claimed:** odd-`L` bounds, `β → ∞` / continuum RG limits, `β`-uniformity beyond
    the finite crossover at `R`, physical-time `C₀`/generator, continuum mass gap,
    `D1`/`E1`/`D2`/`N1`, or Clay promotion.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

section LocalTaylorAndLogCoords

private noncomputable def linMatrixToSelfAdjoint
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    selfAdjoint SU3Op :=
  ⟨su3ToOp H, by
    change star (su3ToOp H) = su3ToOp H
    rw [← map_star, Matrix.star_eq_conjTranspose, hH.eq]⟩

private noncomputable def linMatrixToUnitary (U : SU3Matrix) : unitary SU3Op :=
  ⟨su3ToOp U.1, by
    rw [Unitary.mem_iff]
    constructor
    · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff').mp U.prop.1, map_one]
    · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff).mp U.prop.1, map_one]⟩

private lemma lin_basis_vec_norm (j : Fin 3) :
    ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin 3))‖ = 1 := by
  have hsq :
      ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ)]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin 3))]

private lemma lin_entry_norm_le_op_norm (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    ‖M i j‖ ≤ ‖su3ToOp M‖ := by
  let ej : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := lin_basis_vec_norm j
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

private lemma lin_exp_diagonal_op (μ : Fin 3 → ℂ) :
    NormedSpace.exp (su3ToOp (Matrix.diagonal μ)) =
      su3ToOp (Matrix.diagonal (fun i => Complex.exp (μ i))) := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  let E : Fin 3 → SU3Op := fun i => su3ToOp (Matrix.diagonal (Pi.single i (1 : ℂ)))
  have hdiag_decomp : ∀ ν : Fin 3 → ℂ,
      su3ToOp (Matrix.diagonal ν) = ν 0 • E 0 + ν 1 • E 1 + ν 2 • E 2 := by
    intro ν
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext m n
    fin_cases m <;> fin_cases n <;> simp [Matrix.diagonal]
  have hpow : ∀ n : ℕ,
      (su3ToOp (Matrix.diagonal μ)) ^ n =
        (μ 0 ^ n) • E 0 + (μ 1 ^ n) • E 1 + (μ 2 ^ n) • E 2 := by
    intro n
    rw [← map_pow, Matrix.diagonal_pow, hdiag_decomp]
    rfl
  have hterm : ∀ i : Fin 3,
      HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * μ i ^ n) • E i) (Complex.exp (μ i) • E i) := by
    intro i
    have h1 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * μ i ^ n) (Complex.exp (μ i)) := by
      rw [Complex.exp_eq_exp_ℂ]
      refine (NormedSpace.expSeries_div_hasSum_exp (μ i)).congr_fun fun n => ?_
      ring
    exact h1.smul_const (E i)
  have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
  have hhas :
      HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (su3ToOp (Matrix.diagonal μ)) ^ n)
        (Complex.exp (μ 0) • E 0 + Complex.exp (μ 1) • E 1 + Complex.exp (μ 2) • E 2) := by
    refine hsum.congr_fun fun n => ?_
    rw [hpow n, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [hhas.tsum_eq, hdiag_decomp (fun i => Complex.exp (μ i))]

private lemma lin_expUnitary_matrix_eq_spectral
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    su3ToOp.symm ((selfAdjoint.expUnitary (linMatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) =
      (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) *
        Matrix.diagonal (fun i => Complex.exp (Complex.I * (hH.eigenvalues i : ℂ))) *
        star (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  let W := hH.eigenvectorUnitary
  let d : Fin 3 → ℂ := Complex.ofReal ∘ hH.eigenvalues
  have hspec : H = (W : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let w : unitary SU3Op :=
    ⟨su3ToOp (W : Matrix (Fin 3) (Fin 3) ℂ), by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff').mp W.prop, map_one]
      · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff).mp W.prop, map_one]⟩
  let wu : SU3Opˣ :=
    ⟨(w : SU3Op), star (w : SU3Op),
      Unitary.coe_mul_star_self w, Unitary.coe_star_mul_self w⟩
  have hwu_inv : ((wu⁻¹ : SU3Opˣ) : SU3Op) = star (w : SU3Op) := rfl
  have hdiag_smul : Complex.I • Matrix.diagonal d =
      Matrix.diagonal (fun i => Complex.I * d i) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hconj :
      Complex.I • su3ToOp H =
        (wu : SU3Op) * su3ToOp (Matrix.diagonal (fun i => Complex.I * d i)) * (wu⁻¹ : SU3Opˣ) := by
    calc Complex.I • su3ToOp H
        = Complex.I • (su3ToOp (W : Matrix (Fin 3) (Fin 3) ℂ) *
            su3ToOp (Matrix.diagonal d) * su3ToOp (star (W : Matrix (Fin 3) (Fin 3) ℂ))) := by
            rw [hspec, map_mul, map_mul]
      _ = (wu : SU3Op) * (Complex.I • su3ToOp (Matrix.diagonal d)) * (wu⁻¹ : SU3Opˣ) := by
            rw [hwu_inv, ← map_star]
            change Complex.I • ((su3ToOp ↑W * su3ToOp (Matrix.diagonal d)) * su3ToOp (star ↑W)) =
              (su3ToOp ↑W * (Complex.I • su3ToOp (Matrix.diagonal d))) * su3ToOp (star ↑W)
            rw [← smul_mul_assoc Complex.I (su3ToOp ↑W * su3ToOp (Matrix.diagonal d))
                (su3ToOp (star ↑W)),
              ← mul_smul_comm Complex.I (su3ToOp ↑W) (su3ToOp (Matrix.diagonal d))]
      _ = (wu : SU3Op) * su3ToOp (Matrix.diagonal (fun i => Complex.I * d i)) * (wu⁻¹ : SU3Opˣ) := by
            rw [← map_smul, hdiag_smul]
  have hexp :
      ((selfAdjoint.expUnitary (linMatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) =
        (wu : SU3Op) *
          su3ToOp (Matrix.diagonal (fun i => Complex.exp (Complex.I * d i))) *
          (wu⁻¹ : SU3Opˣ) := by
    change NormedSpace.exp (Complex.I • su3ToOp H) = _
    rw [hconj, NormedSpace.exp_units_conj, lin_exp_diagonal_op]
  have hsymm := congrArg su3ToOp.symm hexp
  rw [map_mul, map_mul, hwu_inv, ← map_star, StarAlgEquiv.symm_apply_apply,
    StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply] at hsymm
  exact hsymm

private lemma lin_hermitian_trace_eq_sum_eigenvalues
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    H.trace = ((∑ i : Fin 3, hH.eigenvalues i : ℝ) : ℂ) := by
  let W := hH.eigenvectorUnitary
  let d : Fin 3 → ℂ := Complex.ofReal ∘ hH.eigenvalues
  have hspec : H = (W : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  calc H.trace
      = ((W : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal d *
          star (W : Matrix (Fin 3) (Fin 3) ℂ)).trace := by rw [← hspec]
    _ = (star (W : Matrix (Fin 3) (Fin 3) ℂ) * (W : Matrix (Fin 3) (Fin 3) ℂ) *
          Matrix.diagonal d).trace := by
          rw [Matrix.trace_mul_cycle (W : Matrix (Fin 3) (Fin 3) ℂ) (Matrix.diagonal d)
            (star (W : Matrix (Fin 3) (Fin 3) ℂ))]
    _ = (Matrix.diagonal d).trace := by
          rw [(Matrix.mem_unitaryGroup_iff').mp W.prop, Matrix.one_mul]
    _ = ((∑ i : Fin 3, hH.eigenvalues i : ℝ) : ℂ) := by
          simp [Matrix.trace_diagonal, d]

private lemma lin_hermitian_eigenvalues_le_op_norm
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (i : Fin 3) :
    |hH.eigenvalues i| ≤ ‖su3ToOp H‖ := by
  let W := hH.eigenvectorUnitary
  let d : Fin 3 → ℂ := Complex.ofReal ∘ hH.eigenvalues
  have hspec : H = (W : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hdiag : Matrix.diagonal d =
      star (W : Matrix (Fin 3) (Fin 3) ℂ) * H * (W : Matrix (Fin 3) (Fin 3) ℂ) := by
    calc Matrix.diagonal d
        = (star (W : Matrix (Fin 3) (Fin 3) ℂ) * (W : Matrix (Fin 3) (Fin 3) ℂ)) *
            Matrix.diagonal d * (star (W : Matrix (Fin 3) (Fin 3) ℂ) *
              (W : Matrix (Fin 3) (Fin 3) ℂ)) := by
            rw [(Matrix.mem_unitaryGroup_iff').mp W.prop, Matrix.one_mul, Matrix.mul_one]
      _ = star (W : Matrix (Fin 3) (Fin 3) ℂ) * H * (W : Matrix (Fin 3) (Fin 3) ℂ) := by
            rw [hspec]
            simp only [Matrix.mul_assoc]
  let w : unitary SU3Op :=
    ⟨su3ToOp (W : Matrix (Fin 3) (Fin 3) ℂ), by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff').mp W.prop, map_one]
      · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff).mp W.prop, map_one]⟩
  have hdiag_norm : ‖su3ToOp (Matrix.diagonal d)‖ = ‖su3ToOp H‖ := by
    rw [hdiag, map_mul, map_mul, map_star]
    change ‖(star w : unitary SU3Op) * su3ToOp H * w‖ = ‖su3ToOp H‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hent : |hH.eigenvalues i| ≤ ‖su3ToOp (Matrix.diagonal d)‖ := by
    have h1 := lin_entry_norm_le_op_norm (Matrix.diagonal d) i i
    simpa [d, Matrix.diagonal_apply_eq] using h1
  exact hent.trans_eq hdiag_norm

private lemma lin_expUnitary_det_eq
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    (su3ToOp.symm ((selfAdjoint.expUnitary (linMatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op)).det =
      Complex.exp (Complex.I * H.trace) := by
  let W := hH.eigenvectorUnitary
  have htr : H.trace = ∑ i : Fin 3, (hH.eigenvalues i : ℂ) := by
    rw [lin_hermitian_trace_eq_sum_eigenvalues hH, Complex.ofReal_sum]
  rw [lin_expUnitary_matrix_eq_spectral hH, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, mul_assoc, mul_comm (∏ i, _), ← mul_assoc, ← Matrix.det_mul,
    (Matrix.mem_unitaryGroup_iff).mp W.prop, Matrix.det_one, one_mul,
    ← Complex.exp_sum, htr, Finset.mul_sum]

private lemma lin_small_hermitian_trace_zero
    (U : SU3Matrix) (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian)
    (hHop : ‖su3ToOp H‖ < Real.pi / 3)
    (hU_eq : su3ToOp.symm ((selfAdjoint.expUnitary (linMatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) = U.1) :
    H.trace = 0 := by
  have hdet_one : Complex.exp (Complex.I * H.trace) = 1 := by
    rw [← lin_expUnitary_det_eq hH, hU_eq]
    exact U.prop.2
  have htr_real : H.trace = ((∑ i : Fin 3, hH.eigenvalues i : ℝ) : ℂ) :=
    lin_hermitian_trace_eq_sum_eigenvalues hH
  have hsum_zero : ∑ i : Fin 3, hH.eigenvalues i = 0 := by
    rw [htr_real] at hdet_one
    rcases Complex.exp_eq_one_iff.mp hdet_one with ⟨n, hn⟩
    have hn_real : ∑ i : Fin 3, hH.eigenvalues i = (n : ℝ) * (2 * Real.pi) := by
      have hre := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, add_zero, one_mul, Complex.intCast_re,
        Complex.intCast_im, zero_mul] at hre
      simpa using hre
    have hsum_abs : |∑ i : Fin 3, hH.eigenvalues i| < Real.pi := by
      calc |∑ i : Fin 3, hH.eigenvalues i|
          ≤ ∑ i : Fin 3, |hH.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, ‖su3ToOp H‖ :=
            Finset.sum_le_sum fun i _ => lin_hermitian_eigenvalues_le_op_norm hH i
        _ = 3 * ‖su3ToOp H‖ := by simp [Finset.sum_const]
        _ < 3 * (Real.pi / 3) := by linarith
        _ = Real.pi := by ring
    have hn0 : n = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have hge : 2 * Real.pi ≤ |∑ i : Fin 3, hH.eigenvalues i| := by
        rw [hn_real, abs_mul, abs_of_pos hpi2]
        calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
          _ ≤ |(n : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right habs hpi2.le
      linarith [Real.pi_pos]
    rw [hn_real, hn0]
    simp
  rw [htr_real, hsum_zero, Complex.ofReal_zero]

/-- Public quadratic Taylor remainder bound for the matrix/operator exponential on `SU3Op`:
`‖exp X - (1 + X)‖ ≤ (1 / 2) * ‖X‖ ^ 2 * exp ‖X‖`.
Constructed locally from Mathlib's `NormedSpace.exp` power series without referencing private
lemmas from `LiteralSU3ExpChartHaarLowerBound.lean`. -/
theorem su3_op_norm_exp_sub_one_sub_le (X : SU3Op) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) := by
    simpa using (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).of_norm
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • X ^ i = 1 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [h01] at hsplit
  have hdiff : NormedSpace.exp X - (1 + X) =
      ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    exact sub_eq_of_eq_add' hsplit.symm
  rw [hdiff]
  have hsum_norm : Summable (fun k : ℕ => ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖) := by
    have hnorm := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
    simpa using (summable_nat_add_iff 2).mpr hnorm
  have h1 := norm_tsum_le_tsum_norm hsum_norm
  have hreal_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2)) := by
    have hrx : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) := by
      simpa [Real.norm_of_nonneg (norm_nonneg X), smul_eq_mul] using
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖X‖)
    refine (hrx.mul_left ((1 / 2 : ℝ) * ‖X‖ ^ 2)).congr fun k => ?_
    ring
  have hterm_le : ∀ k : ℕ,
      ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖ ≤
        (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : 2 * k.factorial ≤ (k + 2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      have hge2 : 2 ≤ (k + 2) * (k + 1) := by nlinarith
      calc 2 * k.factorial ≤ ((k + 2) * (k + 1)) * k.factorial :=
            Nat.mul_le_mul_right k.factorial hge2
        _ = (k + 2) * ((k + 1) * k.factorial) := by ring
    have hfacR : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast hfac
    have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < 2 * (k.factorial : ℝ) := by positivity
      calc (((k + 2).factorial : ℝ)⁻¹)
          ≤ ((2 * (k.factorial : ℝ))⁻¹) := inv_anti₀ hpos hfacR
        _ = (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ := by ring
    have hpow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (Nat.succ_pos (k + 1))
    exact mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
  have h2 := hsum_norm.tsum_le_tsum hterm_le hreal_sum
  have h3 :
      (∑' k : ℕ, (1 / 2 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2)) =
        (1 / 2 : ℝ) * ‖X‖ ^ 2 * Real.exp ‖X‖ := by
    have hrexp : Real.exp ‖X‖ = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      simp [smul_eq_mul]
    rw [hrexp, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  exact h1.trans (h2.trans_eq h3)

private lemma lin_trig_bound {θ c d : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < Real.pi / 3)
    (hcos : 2 * (1 - Real.cos θ) = d) (hd : d ≤ 6 * c) :
    θ ≤ (Real.pi / 2) * Real.sqrt (6 * c) := by
  have hθ_half_nn : 0 ≤ θ / 2 := by positivity
  have hθ_half_le : θ / 2 ≤ Real.pi / 2 := by linarith only [hθ_lt, Real.pi_pos]
  have hj := Real.mul_le_sin hθ_half_nn hθ_half_le
  have hsin_lower : θ / Real.pi ≤ Real.sin (θ / 2) := by
    calc θ / Real.pi = 2 / Real.pi * (θ / 2) := by ring
      _ ≤ Real.sin (θ / 2) := hj
  have hcos_half : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have htw := Real.cos_two_mul (θ / 2)
    have hid : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at htw
    linarith only [htw, hid]
  have hnorm_sq_eq : 4 * Real.sin (θ / 2) ^ 2 = d := by linarith only [hcos_half, hcos]
  have hsin_sq : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin_lower 2
  have hsq_bound : ((2 / Real.pi) * θ) ^ 2 ≤ 6 * c := by
    calc ((2 / Real.pi) * θ) ^ 2 = 4 * (θ / Real.pi) ^ 2 := by ring
      _ ≤ 4 * Real.sin (θ / 2) ^ 2 := mul_le_mul_of_nonneg_left hsin_sq (by norm_num)
      _ = d := hnorm_sq_eq
      _ ≤ 6 * c := hd
  have hsqrt : (2 / Real.pi) * θ ≤ Real.sqrt (6 * c) := Real.le_sqrt_of_sq_le hsq_bound
  have hpi2_pos : 0 ≤ Real.pi / 2 := by positivity
  calc θ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [Real.pi_ne_zero]
    _ ≤ (Real.pi / 2) * Real.sqrt (6 * c) := mul_le_mul_of_nonneg_left hsqrt hpi2_pos

/-- On `su3ClassCostBall (1 / 6)`, the Lie-algebra logarithm `su3HermMatrix (su3LogCoords U)` satisfies
strict operator-norm bound `< π / 3` and Jordan-sine cost bound `≤ (π / 2) * sqrt (6 * su3ClassCost U)`. -/
theorem su3_logCoords_op_norm_bounds_of_ball
    {U : SU3Matrix} (hU : U ∈ su3ClassCostBall ((1 : ℝ) / 6)) :
    ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ < Real.pi / 3 ∧
      ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ ≤
        (Real.pi / 2) * Real.sqrt (6 * su3ClassCost U) := by
  have hcost : su3ClassCost U < 1 / 6 := hU
  have hfrob : su3FrobeniusSq (U.1 - 1) < 1 := by
    rw [su3_frobenius_sq_sub_one_eq_six_class_cost]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : unitary SU3Op, u = linMatrixToUnitary U := ⟨_, rfl⟩
  have hu_norm_sq : ‖(u : SU3Op) - 1‖ ^ 2 ≤ 6 * su3ClassCost U := by
    have h1 : (u : SU3Op) - 1 = su3ToOp (U.1 - 1) := by
      rw [hu]
      simp [linMatrixToUnitary, map_sub, map_one]
    rw [h1, ← su3_frobenius_sq_sub_one_eq_six_class_cost]
    exact su3_op_norm_sq_le_frobenius_sq (U.1 - 1)
  have hu_norm_sq_lt : ‖(u : SU3Op) - 1‖ ^ 2 < 1 :=
    hu_norm_sq.trans_lt (by linarith)
  have hu_norm_lt_one : ‖(u : SU3Op) - 1‖ < 1 := by
    nlinarith [norm_nonneg ((u : SU3Op) - 1)]
  have hu_norm_lt_two : ‖(u : SU3Op) - 1‖ < 2 := hu_norm_lt_one.trans (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x : selfAdjoint SU3Op, x = Unitary.argSelfAdjoint u := ⟨_, rfl⟩
  have hx_exp : selfAdjoint.expUnitary x = u := by
    rw [hx]
    exact _root_.expUnitary_argSelfAdjoint hu_norm_lt_two
  have hx_cos : 2 * (1 - Real.cos ‖(x : SU3Op)‖) = ‖(u : SU3Op) - 1‖ ^ 2 := by
    have h := Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint hu_norm_lt_two
    rw [← hx, AddSubgroupClass.coe_norm] at h
    exact h
  have hcos_gt : (1 : ℝ) / 2 < Real.cos ‖(x : SU3Op)‖ := by linarith
  have hx_le_pi : ‖(x : SU3Op)‖ ≤ Real.pi := by
    have h := Unitary.norm_argSelfAdjoint_le_pi u
    rw [← hx, AddSubgroupClass.coe_norm] at h
    exact h
  have hx_lt_pi_div_three : ‖(x : SU3Op)‖ < Real.pi / 3 := by
    by_contra hge
    have hle : Real.pi / 3 ≤ ‖(x : SU3Op)‖ := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, Real.cos_pi_div_three] at hcos_gt
      linarith
    · have hcos_lt : Real.cos ‖(x : SU3Op)‖ < Real.cos (Real.pi / 3) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hx_le_pi hlt
      rw [Real.cos_pi_div_three] at hcos_lt
      linarith
  obtain ⟨H, hH_eq⟩ : ∃ H : Matrix (Fin 3) (Fin 3) ℂ, H = su3ToOp.symm (x : SU3Op) := ⟨_, rfl⟩
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, hH_eq, ← map_star, x.prop.star_eq]
  have hx_eq_sa : linMatrixToSelfAdjoint hH = x := by
    ext1
    change su3ToOp H = (x : SU3Op)
    rw [hH_eq, StarAlgEquiv.apply_symm_apply]
  have hU_eq_exp : selfAdjoint.expUnitary (linMatrixToSelfAdjoint hH) = u := by
    rw [hx_eq_sa]
    exact hx_exp
  have hH_op : ‖su3ToOp H‖ = ‖(x : SU3Op)‖ := by
    rw [hH_eq, StarAlgEquiv.apply_symm_apply]
  have hU_mat_eq :
      su3ToOp.symm ((selfAdjoint.expUnitary (linMatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) =
        U.1 := by
    rw [hU_eq_exp, hu]
    dsimp [linMatrixToUnitary]
    exact StarAlgEquiv.symm_apply_apply su3ToOp U.1
  have hH_trace : H.trace = 0 :=
    lin_small_hermitian_trace_zero U H hH (hH_op.trans_lt hx_lt_pi_div_three) hU_mat_eq
  have hHermEq : su3HermMatrix (su3CoordsOfMatrix H) = H :=
    su3_herm_matrix_coords_eq hH hH_trace
  have hcoords_eq : su3LogCoords U = su3CoordsOfMatrix H := by
    change su3CoordsOfMatrix
        (su3ToOp.symm ((Unitary.argSelfAdjoint (linMatrixToUnitary U) : selfAdjoint SU3Op) : SU3Op)) =
      su3CoordsOfMatrix H
    rw [← hu, ← hx, ← hH_eq]
  have hnorm_eq : ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ = ‖(x : SU3Op)‖ := by
    rw [hcoords_eq, hHermEq, hH_op]
  refine ⟨hnorm_eq.symm ▸ hx_lt_pi_div_three, ?_⟩
  rw [hnorm_eq]
  exact lin_trig_bound (norm_nonneg _) hx_lt_pi_div_three hx_cos hu_norm_sq

/-- **Pointwise first-order exponential-chart Taylor linearization on `su3ClassCostBall (1 / 6)`:**
every `U ∈ su3ClassCostBall (1 / 6)` equals `su3ExpChart (su3LogCoords U)` and satisfies the
explicit `O(su3ClassCost U)` operator-norm remainder bound
`‖su3ToOp (U.1 - (1 + Complex.I • su3HermMatrix (su3LogCoords U)))‖ ≤ (3 * π ^ 2 * exp (π / 3) / 4) * su3ClassCost U`. -/
theorem su3_expChart_linearization_remainder_le_of_ball
    {U : SU3Matrix} (hU : U ∈ su3ClassCostBall ((1 : ℝ) / 6)) :
    su3ExpChart (su3LogCoords U) = U ∧
      ‖su3ToOp (U.1 - (1 + Complex.I • su3HermMatrix (su3LogCoords U)))‖ ≤
        (3 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 4) * su3ClassCost U := by
  have hexp_eq := (su3_expChart_su3LogCoords_eq hU).1
  have ⟨hlt, hle⟩ := su3_logCoords_op_norm_bounds_of_ball hU
  refine ⟨hexp_eq, ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 8 → ℝ, v = su3LogCoords U := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin 3) (Fin 3) ℂ, H = su3HermMatrix v := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : SU3Op, X = Complex.I • su3ToOp H := ⟨_, rfl⟩
  have hchart_op : su3ToOp (su3ExpChart v).1 = NormedSpace.exp X := by
    have h1 : su3ToOp (su3ExpChart v).1 =
        su3ToOp (su3ToOp.symm ((selfAdjoint.expUnitary
          (linMatrixToSelfAdjoint (su3_herm_matrix_isHermitian v)) : unitary SU3Op) : SU3Op)) := by
      rfl
    rw [h1, StarAlgEquiv.apply_symm_apply]
    change NormedSpace.exp (Complex.I • su3ToOp (su3HermMatrix v)) = NormedSpace.exp X
    rw [← hH, ← hX]
  have hlin_op : su3ToOp (1 + Complex.I • H) = 1 + X := by
    rw [map_add, map_one, map_smul, ← hX]
  have hsub_op : su3ToOp (U.1 - (1 + Complex.I • su3HermMatrix (su3LogCoords U))) =
      NormedSpace.exp X - (1 + X) := by
    rw [← hv, ← hH, ← hexp_eq, ← hv, map_sub, hchart_op, hlin_op]
  have hX_norm : ‖X‖ = ‖su3ToOp (su3HermMatrix (su3LogCoords U))‖ := by
    rw [hX, hH, hv, norm_smul, Complex.norm_I, one_mul]
  have hX_lt : ‖X‖ < Real.pi / 3 := hX_norm.symm ▸ hlt
  have hX_le : ‖X‖ ≤ (Real.pi / 2) * Real.sqrt (6 * su3ClassCost U) := hX_norm.symm ▸ hle
  have hcost6_nn : 0 ≤ 6 * su3ClassCost U := by
    rw [← su3_frobenius_sq_sub_one_eq_six_class_cost]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcost_nn : 0 ≤ su3ClassCost U := by linarith only [hcost6_nn]
  have hX_sq : ‖X‖ ^ 2 ≤ (Real.pi / 2) ^ 2 * (6 * su3ClassCost U) := by
    have hp := pow_le_pow_left₀ (norm_nonneg X) hX_le 2
    rw [mul_pow, Real.sq_sqrt hcost6_nn] at hp
    exact hp
  have hexp_norm : Real.exp ‖X‖ ≤ Real.exp (Real.pi / 3) :=
    Real.exp_le_exp.mpr hX_lt.le
  have hrem := su3_op_norm_exp_sub_one_sub_le X
  rw [hsub_op]
  calc ‖NormedSpace.exp X - (1 + X)‖
      ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 * Real.exp ‖X‖ := hrem
    _ ≤ (1 / 2 : ℝ) * ((Real.pi / 2) ^ 2 * (6 * su3ClassCost U)) * Real.exp (Real.pi / 3) := by
        refine mul_le_mul ?_ hexp_norm (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_left hX_sq (by norm_num)
    _ = (3 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 4) * su3ClassCost U := by ring

end LocalTaylorAndLogCoords

section CubeLinearizationProbability

/-- **Deterministic finite-cube gauge-fixed Taylor linearization theorem:**
on any finite 4D torus `[NeZero L]` and any cube radius `R` with `R + 1 ≤ L`, whenever every
plaquette in `su3CubePlaquetteSet L x₀ R` satisfies `su3ClassCost < 1 / (60 * (R + 1) ^ 2)`, the
canonical maximal-tree gauge transform `U := fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links`
sets tree edges to `1`, places every internal cube link inside `su3ClassCostBall (1 / 6)` and
`su3ExpChart (su3LogCoords (U x μ)) = U x μ` with `|su3LogCoords (U x μ) k| ≤ 2`, and gives the
first-order Lie-algebra Taylor remainder bounds in terms of both `su3ClassCost (U x μ)` and the
explicit cube ratio `(R : ℝ) ^ 2 / (R + 1 : ℝ) ^ 2`. -/
theorem su3_cube_tree_gauge_linearization_deterministic
    {L R : ℕ} [NeZero L] (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    {links : FourDimensionalGroupLinks SU3Matrix L}
    (hsmall : links ∈ su3LocalSmallFieldEvent L (1 / (60 * (R + 1 : ℝ) ^ 2))
      (su3CubePlaquetteSet L x₀ R)) :
    let g := su3CubeTreeGauge x₀ R links
    let U := fourDimensionalGaugeTransform g links
    (∀ x μ, IsCubeTreeEdge x₀ R x μ → U x μ = 1) ∧
    (∀ x μ, IsCubeLink x₀ R x μ →
      U x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
      su3ExpChart (su3LogCoords (U x μ)) = U x μ ∧
      (∀ k : Fin 8, |su3LogCoords (U x μ) k| ≤ 2) ∧
      ‖su3ToOp (su3HermMatrix (su3LogCoords (U x μ)))‖ ≤
        (Real.pi / 2) * Real.sqrt (6 * su3ClassCost (U x μ)) ∧
      ‖su3ToOp ((U x μ).1 - (1 + Complex.I • su3HermMatrix (su3LogCoords (U x μ))))‖ ≤
        (3 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 4) * su3ClassCost (U x μ) ∧
      ‖su3ToOp ((U x μ).1 - (1 + Complex.I • su3HermMatrix (su3LogCoords (U x μ))))‖ ≤
        (9 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 80) *
          ((R : ℝ) ^ 2 / (R + 1 : ℝ) ^ 2)) ∧
    (∀ β : ℝ,
      fourDimensionalClassAction L su3ClassCost U β =
        fourDimensionalClassAction L su3ClassCost links β) := by
  have hdet := su3_cube_tree_gauge_localization_deterministic hRL x₀ hsmall
  refine ⟨hdet.1, fun x μ hlink => ?_, hdet.2.2⟩
  obtain ⟨hball, hexp, hcoords⟩ := hdet.2.1 x μ hlink
  have ⟨_, hlog_le⟩ := su3_logCoords_op_norm_bounds_of_ball hball
  have ⟨_, hrem_cost⟩ := su3_expChart_linearization_remainder_le_of_ball hball
  have hε : (0 : ℝ) ≤ 1 / (60 * (R + 1 : ℝ) ^ 2) := by positivity
  have hcost_le := su3_cube_tree_gauge_link_cost_le hRL x₀ links hε hsmall hlink
  have hrem_cube :
      ‖su3ToOp ((fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ).1 -
          (1 + Complex.I • su3HermMatrix (su3LogCoords
            (fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ))))‖ ≤
        (9 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 80) *
          ((R : ℝ) ^ 2 / (R + 1 : ℝ) ^ 2) := by
    have hcoeff_nn : 0 ≤ 3 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 4 := by positivity
    calc
      ‖su3ToOp ((fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ).1 -
          (1 + Complex.I • su3HermMatrix (su3LogCoords
            (fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ))))‖
        ≤ (3 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 4) *
            su3ClassCost (fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ) :=
          hrem_cost
      _ ≤ (3 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 4) *
            (9 * (R : ℝ) ^ 2 * (1 / (60 * (R + 1 : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hcost_le hcoeff_nn
      _ = (9 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 80) *
            ((R : ℝ) ^ 2 / (R + 1 : ℝ) ^ 2) := by
          have hR1 : (R + 1 : ℝ) ≠ 0 := by positivity
          field_simp
          ring
  exact ⟨hball, hexp, hcoords, hlog_le, hrem_cost, hrem_cube⟩

/-- **Even-torus finite-cube gauge-fixed exponential-chart Taylor linearization theorem:**
preserving `[NeZero L]`, `Even L`, `R + 1 ≤ L`, `x₀`, `δ > 0`, and `β ≥ su3CubeLocalizationBeta R δ`,
the literal finite-torus `SU(3)` Wilson Gibbs probability that canonical tree gauge fixing places all
internal `[0..R]^4` cube links inside `su3ClassCostBall (1 / 6)`, recovers each link as
`su3ExpChart (su3LogCoords (U x μ)) = U x μ` with `|su3LogCoords (U x μ) k| ≤ 2`, and satisfies the
explicit first-order Taylor remainder bounds is at least `1 - δ`. -/
theorem su3_even_L_cube_tree_exp_chart_linearization_prob
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3CubeLocalizationBeta R δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_peierls_crossover_beta_ge_one (1 / (60 * (R + 1 : ℝ) ^ 2)),
            su3_cube_localization_beta_ge_crossover R δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          {links | ∀ x μ, IsCubeLink x₀ R x μ →
            let U := fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
            U x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
            su3ExpChart (su3LogCoords (U x μ)) = U x μ ∧
            (∀ k : Fin 8, |su3LogCoords (U x μ) k| ≤ 2) ∧
            ‖su3ToOp (su3HermMatrix (su3LogCoords (U x μ)))‖ ≤
              (Real.pi / 2) * Real.sqrt (6 * su3ClassCost (U x μ)) ∧
            ‖su3ToOp ((U x μ).1 - (1 + Complex.I • su3HermMatrix (su3LogCoords (U x μ))))‖ ≤
              (3 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 4) * su3ClassCost (U x μ) ∧
            ‖su3ToOp ((U x μ).1 - (1 + Complex.I • su3HermMatrix (su3LogCoords (U x μ))))‖ ≤
              (9 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 80) *
                ((R : ℝ) ^ 2 / (R + 1 : ℝ) ^ 2)})) := by
  let ε : ℝ := 1 / (60 * (R + 1 : ℝ) ^ 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hdom := su3_even_L_box_small_field_dominance L hEven (6 * (R + 1) ^ 4) hε hδ hβ
    (su3CubePlaquetteSet_subset L x₀ R) (su3CubePlaquetteSet_card_le L x₀ R)
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one ε,
        su3_cube_localization_beta_ge_crossover R δ]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R) ⊆
        {links | ∀ x μ, IsCubeLink x₀ R x μ →
          let U := fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
          U x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
          su3ExpChart (su3LogCoords (U x μ)) = U x μ ∧
          (∀ k : Fin 8, |su3LogCoords (U x μ) k| ≤ 2) ∧
          ‖su3ToOp (su3HermMatrix (su3LogCoords (U x μ)))‖ ≤
            (Real.pi / 2) * Real.sqrt (6 * su3ClassCost (U x μ)) ∧
          ‖su3ToOp ((U x μ).1 - (1 + Complex.I • su3HermMatrix (su3LogCoords (U x μ))))‖ ≤
            (3 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 4) * su3ClassCost (U x μ) ∧
          ‖su3ToOp ((U x μ).1 - (1 + Complex.I • su3HermMatrix (su3LogCoords (U x μ))))‖ ≤
            (9 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 80) *
              ((R : ℝ) ^ 2 / (R + 1 : ℝ) ^ 2)} := by
    intro links hlinks x μ hlink
    exact (su3_cube_tree_gauge_linearization_deterministic hRL x₀ hlinks).2.1 x μ hlink
  exact hdom.trans (measureReal_mono hsub (measure_ne_top μ _))

end CubeLinearizationProbability

end RequestProject.YangMills
