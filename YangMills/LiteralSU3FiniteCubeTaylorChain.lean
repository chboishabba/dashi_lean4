import YangMills.LiteralSU3CubeTreeExpChartLinearization
import YangMills.LiteralSU3WilsonSmallBetaClustering

/-!
# Public Finite-Dimensional Exponential-Chart Taylor Chain on Literal SU(3)

## Source Attribution
- **External sources (lattice Wilson action, small-field Lie-algebra expansion & remainder bounds):**
  - K. G. Wilson, "Confinement of Quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`.
  - T. Bałaban, "Large Field Renormalization. I. The Basic Step of the R Operation",
    *Communications in Mathematical Physics* 122 (1989), 175–202,
    DOI `10.1007/BF01257412`
    (finite-block small-field Lie-algebra quadratic expansion around axial/tree gauge).
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (maximal-tree gauge fixing and finite-lattice Wilson Boltzmann weights).
  - B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
    2nd ed., Graduate Texts in Mathematics 222, Springer, 2015,
    DOI `10.1007/978-3-319-13467-3`
    (Lie group exponential series and cubic remainder estimate).
- **DASHI formalization & exact scope boundary:**
  - Builds solely on public declarations from `LiteralSU3CubeTreeExpChartLinearization`,
    `LiteralSU3CubeTreeExpChartLocalization`, `LiteralSU3ExpChartHaarLowerBound`,
    `LiteralSU3HaarBallLowerBound`, and `LiteralSU3WilsonSmallBetaClustering`
    (commit `8b2baa802370602cb71eea3edaa9e6527b58b22e`), with no private lemma references.
  - Implements the complete constructive finite-cube Taylor chain on literal `SU3Matrix` / `SU3Op`:
    1. Public cubic `NormedSpace.exp` remainder bound `(exp r / 6) * ‖X‖ ^ 3`.
    2. Explicit public 4-factor quadratic truncation `su3FourFactorQuad` / `su3PlaquetteQuad`
       and explicit `C_prod(r) * max_norm ^ 3` and `C_prod(r) * ∑ ‖Yᵢ‖ ^ 3` remainder bounds.
    3. Literal Wilson plaquette potential comparison against `(1 / 6) * su3FrobeniusSq (H₁ + H₂ - H₃ - H₄)`,
       proving exact trace-zero and commutator-trace cancellation on `su3ToOp.symm (su3PlaquetteQuad ...)`.
    4. Finite-cube Wilson action `su3CubeAction` vs quadratic curvature action `su3CubeQuadAction`,
       proving the explicit `≤ 6 * (R + 1) ^ 4 * β * C_prod(r) * r ^ 3` bound on the `1 - δ`
       even-torus cube localization event (both at `r = π / 3` for `β ≥ su3CubeLocalizationBeta R δ`
       and for arbitrary `0 < r` above `su3CubeTaylorBeta R r δ`).
    5. Unnormalized finite-cube `su3WilsonModel.plaquetteActivity` product comparison against
       `Real.exp (-(su3CubeQuadAction L x₀ R links β))`.
    6. Explicit `r ^ (-130)` scaling lower bound on `su3CubeTaylorBeta R r δ` (recording the
       mismatch with Gaussian-scale `r ~ β ^ (-1/2) * sqrt(log β)`).
    7. Unconditional maximal-tree gauge measure factorization for `su3CubeTreeGaugeLinks x₀ R`
       under `fourDimensionalNativeLinkHaar SU3Matrix L` and `su3WilsonPartition L β` onto the
       non-tree link product Haar measure, consuming `su3_cube_tree_gauge_transform_measurable`
       and `su3_cube_tree_gauge_at_root` from `LiteralSU3CubeTreeExpChartLocalization.lean`.
    8. Left-trivialized `SU(3)` exponential-chart differential `su3LeftTrivializedDExp` and
       Jacobian determinant (`su3ExpChartJacobian 0 = 1`), `su3_expChart_continuous`, plus the
       minimal typed `SU3ExpChartHaarChangeOfVariables` interface and chart-integral consumer
       (with the Haar-to-Lebesgue Radon-Nikodym density on `su3ClassCostBall` remaining open).
  - **What is NOT claimed:** Gaussian normalization, Haar-to-Lebesgue Jacobian, running coupling,
    Bałaban RG steps, odd-`L` bounds, continuum limits, physical-time `C₀`/generator, continuum mass
    gap, `D1`/`E1`/`D2`/`N1`, or Clay promotion.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

section CubicExpAndFourFactor

/-- Operator-norm exponential bound on `SU3Op`: `‖exp X‖ ≤ exp ‖X‖`. -/
theorem su3_op_norm_exp_le (X : SU3Op) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  have hsum_norm : Summable (fun k : ℕ => ‖((k.factorial : ℂ)⁻¹) • X ^ k‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  have h1 : ‖NormedSpace.exp X‖ ≤ ∑' k : ℕ, ‖((k.factorial : ℂ)⁻¹) • X ^ k‖ := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact norm_tsum_le_tsum_norm hsum_norm
  have hreal_sum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) := by
    simpa [Real.norm_of_nonneg (norm_nonneg X), smul_eq_mul] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖X‖)
  have hterm : ∀ k : ℕ, ‖((k.factorial : ℂ)⁻¹) • X ^ k‖ ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖X ^ k‖ ≤ ‖X‖ ^ k := by
      cases k with
      | zero => simp
      | succ m => exact norm_pow_le' X (Nat.succ_pos m)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have h2 := hsum_norm.tsum_le_tsum hterm hreal_sum
  have h3 : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) = Real.exp ‖X‖ := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    simp [smul_eq_mul]
  exact h1.trans (h2.trans_eq h3)

/-- **Item 1 (Public cubic exponential remainder bound on `SU3Op`):**
for every `X : SU3Op` with `‖X‖ ≤ r`,
`‖NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2)‖ ≤ (Real.exp r / 6) * ‖X‖ ^ 3`,
proved locally from `NormedSpace.exp_eq_tsum` (`sum_add_tsum_nat_add 3`) and `6 * k! ≤ (k + 3)!`. -/
theorem su3_op_norm_exp_sub_quad_le
    (X : SU3Op) {r : ℝ} (hr : ‖X‖ ≤ r) :
    ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2)‖ ≤
      (Real.exp r / 6) * ‖X‖ ^ 3 := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) := by
    simpa using (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).of_norm
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have h012 :
      ∑ i ∈ Finset.range 3, ((i.factorial : ℂ)⁻¹) • X ^ i =
        1 + X + (1 / 2 : ℂ) • X ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, inv_one, one_smul]
    norm_num
  rw [h012] at hsplit
  have hdiff : NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2) =
      ∑' k : ℕ, (((k + 3).factorial : ℂ)⁻¹) • X ^ (k + 3) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    exact sub_eq_of_eq_add' hsplit.symm
  rw [hdiff]
  have hsum_norm : Summable (fun k : ℕ => ‖(((k + 3).factorial : ℂ)⁻¹) • X ^ (k + 3)‖) := by
    have hnorm := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
    simpa using (summable_nat_add_iff 3).mpr hnorm
  have h1 := norm_tsum_le_tsum_norm hsum_norm
  have hreal_sum : Summable (fun k : ℕ => (1 / 6 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 3)) := by
    have hrx : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) := by
      simpa [Real.norm_of_nonneg (norm_nonneg X), smul_eq_mul] using
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖X‖)
    refine (hrx.mul_left ((1 / 6 : ℝ) * ‖X‖ ^ 3)).congr fun k => ?_
    ring
  have hterm_le : ∀ k : ℕ,
      ‖(((k + 3).factorial : ℂ)⁻¹) • X ^ (k + 3)‖ ≤
        (1 / 6 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 3) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : 6 * k.factorial ≤ (k + 3).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      have hge6 : 6 ≤ (k + 3) * (k + 2) * (k + 1) := by
        calc 6 = 3 * 2 * 1 := by norm_num
          _ ≤ (k + 3) * (k + 2) * (k + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      calc 6 * k.factorial
          ≤ ((k + 3) * (k + 2) * (k + 1)) * k.factorial := Nat.mul_le_mul_right k.factorial hge6
        _ = (k + 3) * ((k + 2) * ((k + 1) * k.factorial)) := by ring
    have hfacR : (6 : ℝ) * (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      exact_mod_cast hfac
    have hinv : (((k + 3).factorial : ℝ)⁻¹) ≤ (1 / 6 : ℝ) * (k.factorial : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < 6 * (k.factorial : ℝ) := by positivity
      calc (((k + 3).factorial : ℝ)⁻¹)
          ≤ ((6 * (k.factorial : ℝ))⁻¹) := inv_anti₀ hpos hfacR
        _ = (1 / 6 : ℝ) * (k.factorial : ℝ)⁻¹ := by ring
    have hpow : ‖X ^ (k + 3)‖ ≤ ‖X‖ ^ (k + 3) := norm_pow_le' X (Nat.succ_pos (k + 2))
    exact mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
  have h2 := hsum_norm.tsum_le_tsum hterm_le hreal_sum
  have h3 :
      (∑' k : ℕ, (1 / 6 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 3)) =
        (Real.exp ‖X‖ / 6) * ‖X‖ ^ 3 := by
    have hrexp : Real.exp ‖X‖ = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      simp [smul_eq_mul]
    calc (∑' k : ℕ, (1 / 6 : ℝ) * (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 3))
        = ∑' k : ℕ, ((1 / 6 : ℝ) * ‖X‖ ^ 3) * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) :=
            tsum_congr fun k => by ring
      _ = ((1 / 6 : ℝ) * ‖X‖ ^ 3) * ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := tsum_mul_left
      _ = (Real.exp ‖X‖ / 6) * ‖X‖ ^ 3 := by rw [← hrexp]; ring
  have h4 : (Real.exp ‖X‖ / 6) * ‖X‖ ^ 3 ≤ (Real.exp r / 6) * ‖X‖ ^ 3 := by
    have hexp_le : Real.exp ‖X‖ ≤ Real.exp r := Real.exp_le_exp.mpr hr
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp_le (by norm_num)) (by positivity)
  exact h1.trans ((h2.trans_eq h3).trans h4)

/-- Single-factor quadratic Taylor truncation `1 + Y + (1 / 2 : ℂ) • Y ^ 2` on `SU3Op`. -/
def su3QuadFactor (Y : SU3Op) : SU3Op :=
  1 + Y + (1 / 2 : ℂ) • Y ^ 2

/-- Explicit four-factor quadratic truncation `1 + ∑ Yᵢ + (1 / 2) ∑ Yᵢ^2 + ∑_{i < j} Yᵢ * Yⱼ`. -/
def su3FourFactorQuad (Y₁ Y₂ Y₃ Y₄ : SU3Op) : SU3Op :=
  1 + (Y₁ + Y₂ + Y₃ + Y₄) +
    (1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2 + Y₃ ^ 2 + Y₄ ^ 2) +
    (Y₁ * Y₂ + Y₁ * Y₃ + Y₁ * Y₄ + Y₂ * Y₃ + Y₂ * Y₄ + Y₃ * Y₄)

/-- Plaquette specialization `Y = (X₁, X₂, -X₃, -X₄)` of `su3FourFactorQuad`. -/
def su3PlaquetteQuad (X₁ X₂ X₃ X₄ : SU3Op) : SU3Op :=
  su3FourFactorQuad X₁ X₂ (-X₃) (-X₄)

/-- Explicit polynomial-exponential constant `C_prod(r)` for the 4-factor quadratic truncation error. -/
def su3FourFactorProdConst (r : ℝ) : ℝ :=
  2 * Real.exp r ^ 4 / 3 +
    (1 + r / 4) * (1 + r + r ^ 2 / 2) ^ 2 +
    (1 + 2 * r + 2 * r ^ 2) * (1 + r / 4) +
    (8 + 4 * r)

theorem su3FourFactorProdConst_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ su3FourFactorProdConst r := by
  unfold su3FourFactorProdConst
  positivity

private lemma su3_one_add_quad_le_exp {r : ℝ} (hr : 0 ≤ r) :
    1 + r + r ^ 2 / 2 ≤ Real.exp r := by
  have hrx : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * r ^ k) := by
    simpa [Real.norm_of_nonneg hr, smul_eq_mul] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) r)
  have hsum :
      ∑ k ∈ Finset.range 3, (k.factorial : ℝ)⁻¹ * r ^ k ≤
        ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * r ^ k :=
    hrx.sum_le_tsum (Finset.range 3) fun k _ => by positivity
  have h012 : ∑ k ∈ Finset.range 3, (k.factorial : ℝ)⁻¹ * r ^ k = 1 + r + r ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial]
    ring
  have hrexp : Real.exp r = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * r ^ k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    simp [smul_eq_mul]
  rw [h012, ← hrexp] at hsum
  exact hsum

private lemma su3_norm_add3_le (a b c : SU3Op) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

private lemma su3_norm_add4_le (a b c d : SU3Op) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans (add_le_add (su3_norm_add3_le a b c) le_rfl)

private lemma su3_quad_factor_norm_le (Y : SU3Op) {r : ℝ} (hr : ‖Y‖ ≤ r) :
    ‖su3QuadFactor Y‖ ≤ 1 + r + r ^ 2 / 2 := by
  have hY0 : 0 ≤ ‖Y‖ := norm_nonneg Y
  have h2 : ‖(1 / 2 : ℂ) • Y ^ 2‖ ≤ r ^ 2 / 2 := by
    rw [norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hpow : ‖Y ^ 2‖ ≤ r ^ 2 :=
      (norm_pow_le' Y (by decide : 0 < 2)).trans (pow_le_pow_left₀ hY0 hr 2)
    rw [hhalf]
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq (by ring)
  unfold su3QuadFactor
  calc ‖1 + Y + (1 / 2 : ℂ) • Y ^ 2‖
      ≤ ‖(1 : SU3Op)‖ + ‖Y‖ + ‖(1 / 2 : ℂ) • Y ^ 2‖ :=
        su3_norm_add3_le 1 Y ((1 / 2 : ℂ) • Y ^ 2)
    _ ≤ 1 + r + r ^ 2 / 2 := by
        rw [norm_one]
        exact add_le_add (add_le_add le_rfl hr) h2

private lemma su3_two_factor_quad_eq (A B : SU3Op) :
    su3QuadFactor A * su3QuadFactor B =
      (1 + (A + B) + ((1 / 2 : ℂ) • (A ^ 2 + B ^ 2) + A * B)) +
        (A * ((1 / 2 : ℂ) • B ^ 2) + ((1 / 2 : ℂ) • A ^ 2) * B +
          ((1 / 2 : ℂ) • A ^ 2) * ((1 / 2 : ℂ) • B ^ 2)) := by
  simp only [su3QuadFactor, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul]
  abel

private lemma su3_two_pair_quad_diff (Y₁ Y₂ Y₃ Y₄ : SU3Op) :
    (1 + (Y₁ + Y₂) + ((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂)) *
        (1 + (Y₃ + Y₄) + ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄)) -
      su3FourFactorQuad Y₁ Y₂ Y₃ Y₄ =
      (Y₁ + Y₂) * ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄) +
        ((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂) * (Y₃ + Y₄) +
        ((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂) *
          ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄) := by
  apply sub_eq_of_eq_add
  simp only [su3FourFactorQuad, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul, mul_assoc]
  abel

private lemma su3_four_factor_poly_rem_le
    (Y₁ Y₂ Y₃ Y₄ : SU3Op) {r : ℝ}
    (h₁ : ‖Y₁‖ ≤ r) (h₂ : ‖Y₂‖ ≤ r) (h₃ : ‖Y₃‖ ≤ r) (h₄ : ‖Y₄‖ ≤ r) :
    ‖su3QuadFactor Y₁ * su3QuadFactor Y₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄) -
        su3FourFactorQuad Y₁ Y₂ Y₃ Y₄‖ ≤
      ((1 + r / 4) * (1 + r + r ^ 2 / 2) ^ 2 +
        (1 + 2 * r + 2 * r ^ 2) * (1 + r / 4) +
        (8 + 4 * r)) *
        (max (max ‖Y₁‖ ‖Y₂‖) (max ‖Y₃‖ ‖Y₄‖)) ^ 3 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max ‖Y₁‖ ‖Y₂‖) (max ‖Y₃‖ ‖Y₄‖) := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact le_trans (norm_nonneg Y₁) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM1 : ‖Y₁‖ ≤ M := hM ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : ‖Y₂‖ ≤ M := hM ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : ‖Y₃‖ ≤ M := hM ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hM4 : ‖Y₄‖ ≤ M := hM ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hMr : M ≤ r := by
    rw [hM]
    exact max_le (max_le h₁ h₂) (max_le h₃ h₄)
  have hr0 : 0 ≤ r := hM0.trans hMr
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hpair_norm : ∀ A B : SU3Op, ‖A‖ ≤ M → ‖B‖ ≤ M →
      ‖A * ((1 / 2 : ℂ) • B ^ 2) + ((1 / 2 : ℂ) • A ^ 2) * B +
          ((1 / 2 : ℂ) • A ^ 2) * ((1 / 2 : ℂ) • B ^ 2)‖ ≤
        (1 + r / 4) * M ^ 3 := by
    intro A B hA hB
    have hA2 : ‖A ^ 2‖ ≤ M ^ 2 := (norm_pow_le' A (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)
    have hB2 : ‖B ^ 2‖ ≤ M ^ 2 := (norm_pow_le' B (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) hB 2)
    have ht1 : ‖A * ((1 / 2 : ℂ) • B ^ 2)‖ ≤ (1 / 2 : ℝ) * M ^ 3 := by
      calc ‖A * ((1 / 2 : ℂ) • B ^ 2)‖
          ≤ ‖A‖ * ‖(1 / 2 : ℂ) • B ^ 2‖ := norm_mul_le _ _
        _ = ‖A‖ * ((1 / 2 : ℝ) * ‖B ^ 2‖) := by rw [norm_smul, hhalf_norm]
        _ ≤ M * ((1 / 2 : ℝ) * M ^ 2) := mul_le_mul hA (mul_le_mul_of_nonneg_left hB2 (by norm_num)) (by positivity) hM0
        _ = (1 / 2 : ℝ) * M ^ 3 := by ring
    have ht2 : ‖((1 / 2 : ℂ) • A ^ 2) * B‖ ≤ (1 / 2 : ℝ) * M ^ 3 := by
      calc ‖((1 / 2 : ℂ) • A ^ 2) * B‖
          ≤ ‖(1 / 2 : ℂ) • A ^ 2‖ * ‖B‖ := norm_mul_le _ _
        _ = ((1 / 2 : ℝ) * ‖A ^ 2‖) * ‖B‖ := by rw [norm_smul, hhalf_norm]
        _ ≤ ((1 / 2 : ℝ) * M ^ 2) * M := mul_le_mul (mul_le_mul_of_nonneg_left hA2 (by norm_num)) hB (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * M ^ 3 := by ring
    have ht3 : ‖((1 / 2 : ℂ) • A ^ 2) * ((1 / 2 : ℂ) • B ^ 2)‖ ≤ (r / 4) * M ^ 3 := by
      have hm4 : M ^ 4 ≤ r * M ^ 3 := by
        calc M ^ 4 = M * M ^ 3 := by ring
          _ ≤ r * M ^ 3 := mul_le_mul_of_nonneg_right hMr (pow_nonneg hM0 3)
      calc ‖((1 / 2 : ℂ) • A ^ 2) * ((1 / 2 : ℂ) • B ^ 2)‖
          ≤ ‖(1 / 2 : ℂ) • A ^ 2‖ * ‖(1 / 2 : ℂ) • B ^ 2‖ := norm_mul_le _ _
        _ = ((1 / 2 : ℝ) * ‖A ^ 2‖) * ((1 / 2 : ℝ) * ‖B ^ 2‖) := by rw [norm_smul, norm_smul, hhalf_norm]
        _ ≤ ((1 / 2 : ℝ) * M ^ 2) * ((1 / 2 : ℝ) * M ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA2 (by norm_num)) (mul_le_mul_of_nonneg_left hB2 (by norm_num)) (by positivity) (by positivity)
        _ = (1 / 4 : ℝ) * M ^ 4 := by ring
        _ ≤ (1 / 4 : ℝ) * (r * M ^ 3) := mul_le_mul_of_nonneg_left hm4 (by norm_num)
        _ = (r / 4) * M ^ 3 := by ring
    calc ‖A * ((1 / 2 : ℂ) • B ^ 2) + ((1 / 2 : ℂ) • A ^ 2) * B +
          ((1 / 2 : ℂ) • A ^ 2) * ((1 / 2 : ℂ) • B ^ 2)‖
        ≤ ‖A * ((1 / 2 : ℂ) • B ^ 2)‖ + ‖((1 / 2 : ℂ) • A ^ 2) * B‖ +
            ‖((1 / 2 : ℂ) • A ^ 2) * ((1 / 2 : ℂ) • B ^ 2)‖ := su3_norm_add3_le _ _ _
      _ ≤ ((1 / 2 : ℝ) * M ^ 3 + (1 / 2 : ℝ) * M ^ 3) + (r / 4) * M ^ 3 :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = (1 + r / 4) * M ^ 3 := by ring
  let A₁₂ := 1 + (Y₁ + Y₂) + ((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂)
  let R₁₂ := Y₁ * ((1 / 2 : ℂ) • Y₂ ^ 2) + ((1 / 2 : ℂ) • Y₁ ^ 2) * Y₂ +
    ((1 / 2 : ℂ) • Y₁ ^ 2) * ((1 / 2 : ℂ) • Y₂ ^ 2)
  let A₃₄ := 1 + (Y₃ + Y₄) + ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄)
  let R₃₄ := Y₃ * ((1 / 2 : ℂ) • Y₄ ^ 2) + ((1 / 2 : ℂ) • Y₃ ^ 2) * Y₄ +
    ((1 / 2 : ℂ) • Y₃ ^ 2) * ((1 / 2 : ℂ) • Y₄ ^ 2)
  have hP12 : su3QuadFactor Y₁ * su3QuadFactor Y₂ = A₁₂ + R₁₂ := su3_two_factor_quad_eq Y₁ Y₂
  have hP34 : su3QuadFactor Y₃ * su3QuadFactor Y₄ = A₃₄ + R₃₄ := su3_two_factor_quad_eq Y₃ Y₄
  have hdecomp :
      su3QuadFactor Y₁ * su3QuadFactor Y₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄) -
          su3FourFactorQuad Y₁ Y₂ Y₃ Y₄ =
        R₁₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄) + A₁₂ * R₃₄ +
          (A₁₂ * A₃₄ - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄) := by
    rw [hP12]
    calc (A₁₂ + R₁₂) * (su3QuadFactor Y₃ * su3QuadFactor Y₄) - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄
        = R₁₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄) +
            A₁₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄) - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄ := by
            rw [add_mul, add_comm (A₁₂ * _)]
      _ = R₁₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄) + A₁₂ * R₃₄ +
            (A₁₂ * A₃₄ - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄) := by
            rw [hP34]
            simp only [mul_add]
            abel
  have hR12_norm : ‖R₁₂‖ ≤ (1 + r / 4) * M ^ 3 := hpair_norm Y₁ Y₂ hM1 hM2
  have hR34_norm : ‖R₃₄‖ ≤ (1 + r / 4) * M ^ 3 := hpair_norm Y₃ Y₄ hM3 hM4
  have hP34_norm : ‖su3QuadFactor Y₃ * su3QuadFactor Y₄‖ ≤ (1 + r + r ^ 2 / 2) ^ 2 := by
    calc ‖su3QuadFactor Y₃ * su3QuadFactor Y₄‖
        ≤ ‖su3QuadFactor Y₃‖ * ‖su3QuadFactor Y₄‖ := norm_mul_le _ _
      _ ≤ (1 + r + r ^ 2 / 2) * (1 + r + r ^ 2 / 2) :=
          mul_le_mul (su3_quad_factor_norm_le Y₃ h₃) (su3_quad_factor_norm_le Y₄ h₄)
            (norm_nonneg _) (by positivity)
      _ = (1 + r + r ^ 2 / 2) ^ 2 := by ring
  have hL_norm : ∀ A B : SU3Op, ‖A‖ ≤ M → ‖B‖ ≤ M → ‖A + B‖ ≤ 2 * M := fun A B hA hB =>
    (norm_add_le A B).trans ((add_le_add hA hB).trans_eq (two_mul M).symm)
  have hS_norm : ∀ A B : SU3Op, ‖A‖ ≤ M → ‖B‖ ≤ M →
      ‖(1 / 2 : ℂ) • (A ^ 2 + B ^ 2) + A * B‖ ≤ 2 * M ^ 2 := by
    intro A B hA hB
    have hA2 : ‖A ^ 2‖ ≤ M ^ 2 := (norm_pow_le' A (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)
    have hB2 : ‖B ^ 2‖ ≤ M ^ 2 := (norm_pow_le' B (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) hB 2)
    have hsq : ‖(1 / 2 : ℂ) • (A ^ 2 + B ^ 2)‖ ≤ M ^ 2 := by
      rw [norm_smul, hhalf_norm]
      have had : ‖A ^ 2 + B ^ 2‖ ≤ 2 * M ^ 2 :=
        (norm_add_le _ _).trans ((add_le_add hA2 hB2).trans_eq (two_mul (M ^ 2)).symm)
      exact (mul_le_mul_of_nonneg_left had (by norm_num)).trans_eq (by ring)
    have hmul : ‖A * B‖ ≤ M ^ 2 :=
      (norm_mul_le _ _).trans ((mul_le_mul hA hB (norm_nonneg _) hM0).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add hsq hmul).trans_eq (two_mul (M ^ 2)).symm)
  have hA12_norm : ‖A₁₂‖ ≤ 1 + 2 * r + 2 * r ^ 2 := by
    have hL12 : ‖Y₁ + Y₂‖ ≤ 2 * r :=
      (hL_norm Y₁ Y₂ hM1 hM2).trans (mul_le_mul_of_nonneg_left hMr (by norm_num))
    have hS12 : ‖(1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂‖ ≤ 2 * r ^ 2 := by
      have hm2 : M ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hM0 hMr 2
      exact (hS_norm Y₁ Y₂ hM1 hM2).trans (mul_le_mul_of_nonneg_left hm2 (by norm_num))
    dsimp only [A₁₂]
    calc ‖1 + (Y₁ + Y₂) + ((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂)‖
        ≤ ‖(1 : SU3Op)‖ + ‖Y₁ + Y₂‖ + ‖(1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂‖ :=
          su3_norm_add3_le _ _ _
      _ ≤ 1 + 2 * r + 2 * r ^ 2 := by
          rw [norm_one]
          exact add_le_add (add_le_add le_rfl hL12) hS12
  have hmid_norm : ‖A₁₂ * A₃₄ - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄‖ ≤ (8 + 4 * r) * M ^ 3 := by
    rw [su3_two_pair_quad_diff]
    have hL12 := hL_norm Y₁ Y₂ hM1 hM2
    have hL34 := hL_norm Y₃ Y₄ hM3 hM4
    have hS12 := hS_norm Y₁ Y₂ hM1 hM2
    have hS34 := hS_norm Y₃ Y₄ hM3 hM4
    have hm4 : M ^ 4 ≤ r * M ^ 3 := by
      calc M ^ 4 = M * M ^ 3 := by ring
        _ ≤ r * M ^ 3 := mul_le_mul_of_nonneg_right hMr (pow_nonneg hM0 3)
    have ht1 : ‖(Y₁ + Y₂) * ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄)‖ ≤ 4 * M ^ 3 := by
      calc _ ≤ ‖Y₁ + Y₂‖ * ‖(1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄‖ := norm_mul_le _ _
        _ ≤ (2 * M) * (2 * M ^ 2) := mul_le_mul hL12 hS34 (norm_nonneg _) (by positivity)
        _ = 4 * M ^ 3 := by ring
    have ht2 : ‖((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂) * (Y₃ + Y₄)‖ ≤ 4 * M ^ 3 := by
      calc _ ≤ ‖(1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂‖ * ‖Y₃ + Y₄‖ := norm_mul_le _ _
        _ ≤ (2 * M ^ 2) * (2 * M) := mul_le_mul hS12 hL34 (norm_nonneg _) (by positivity)
        _ = 4 * M ^ 3 := by ring
    have ht3 :
        ‖((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂) *
            ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄)‖ ≤ 4 * r * M ^ 3 := by
      calc _ ≤ ‖(1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂‖ *
              ‖(1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄‖ := norm_mul_le _ _
        _ ≤ (2 * M ^ 2) * (2 * M ^ 2) := mul_le_mul hS12 hS34 (norm_nonneg _) (by positivity)
        _ = 4 * M ^ 4 := by ring
        _ ≤ 4 * (r * M ^ 3) := mul_le_mul_of_nonneg_left hm4 (by norm_num)
        _ = 4 * r * M ^ 3 := by ring
    calc ‖(Y₁ + Y₂) * ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄) +
          ((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂) * (Y₃ + Y₄) +
          ((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂) *
            ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄)‖
        ≤ ‖(Y₁ + Y₂) * ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄)‖ +
            ‖((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂) * (Y₃ + Y₄)‖ +
            ‖((1 / 2 : ℂ) • (Y₁ ^ 2 + Y₂ ^ 2) + Y₁ * Y₂) *
              ((1 / 2 : ℂ) • (Y₃ ^ 2 + Y₄ ^ 2) + Y₃ * Y₄)‖ := su3_norm_add3_le _ _ _
      _ ≤ 4 * M ^ 3 + 4 * M ^ 3 + 4 * r * M ^ 3 :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = (8 + 4 * r) * M ^ 3 := by ring
  have htA : ‖R₁₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄)‖ ≤
      ((1 + r / 4) * M ^ 3) * (1 + r + r ^ 2 / 2) ^ 2 :=
    (norm_mul_le _ _).trans (mul_le_mul hR12_norm hP34_norm (norm_nonneg _) (by positivity))
  have htB : ‖A₁₂ * R₃₄‖ ≤ (1 + 2 * r + 2 * r ^ 2) * ((1 + r / 4) * M ^ 3) :=
    (norm_mul_le _ _).trans (mul_le_mul hA12_norm hR34_norm (norm_nonneg _) (by positivity))
  rw [hdecomp]
  calc ‖R₁₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄) + A₁₂ * R₃₄ +
          (A₁₂ * A₃₄ - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄)‖
      ≤ ‖R₁₂ * (su3QuadFactor Y₃ * su3QuadFactor Y₄)‖ + ‖A₁₂ * R₃₄‖ +
          ‖A₁₂ * A₃₄ - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄‖ := su3_norm_add3_le _ _ _
    _ ≤ ((1 + r / 4) * M ^ 3) * (1 + r + r ^ 2 / 2) ^ 2 +
          (1 + 2 * r + 2 * r ^ 2) * ((1 + r / 4) * M ^ 3) +
          (8 + 4 * r) * M ^ 3 := add_le_add (add_le_add htA htB) hmid_norm
    _ = ((1 + r / 4) * (1 + r + r ^ 2 / 2) ^ 2 +
          (1 + 2 * r + 2 * r ^ 2) * (1 + r / 4) +
          (8 + 4 * r)) * M ^ 3 := by ring

/-- **Item 2 (General 4-factor exponential-product quadratic remainder bound):**
for `Y₁, Y₂, Y₃, Y₄ : SU3Op` with `‖Yᵢ‖ ≤ r`,
`‖exp Y₁ * exp Y₂ * exp Y₃ * exp Y₄ - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄‖ ≤ su3FourFactorProdConst r * (max_norm) ^ 3`. -/
theorem su3_four_factor_exp_sub_quad_le_max
    (Y₁ Y₂ Y₃ Y₄ : SU3Op) {r : ℝ}
    (h₁ : ‖Y₁‖ ≤ r) (h₂ : ‖Y₂‖ ≤ r) (h₃ : ‖Y₃‖ ≤ r) (h₄ : ‖Y₄‖ ≤ r) :
    ‖NormedSpace.exp Y₁ * NormedSpace.exp Y₂ * NormedSpace.exp Y₃ * NormedSpace.exp Y₄ -
        su3FourFactorQuad Y₁ Y₂ Y₃ Y₄‖ ≤
      su3FourFactorProdConst r * (max (max ‖Y₁‖ ‖Y₂‖) (max ‖Y₃‖ ‖Y₄‖)) ^ 3 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max ‖Y₁‖ ‖Y₂‖) (max ‖Y₃‖ ‖Y₄‖) := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact le_trans (norm_nonneg Y₁) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM1 : ‖Y₁‖ ≤ M := hM ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : ‖Y₂‖ ≤ M := hM ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : ‖Y₃‖ ≤ M := hM ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hM4 : ‖Y₄‖ ≤ M := hM ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hMr : M ≤ r := by
    rw [hM]
    exact max_le (max_le h₁ h₂) (max_le h₃ h₄)
  have hr0 : 0 ≤ r := hM0.trans hMr
  let E₁ := NormedSpace.exp Y₁
  let E₂ := NormedSpace.exp Y₂
  let E₃ := NormedSpace.exp Y₃
  let E₄ := NormedSpace.exp Y₄
  let P₁ := su3QuadFactor Y₁
  let P₂ := su3QuadFactor Y₂
  let P₃ := su3QuadFactor Y₃
  let P₄ := su3QuadFactor Y₄
  have hE1 : ‖E₁‖ ≤ Real.exp r := (su3_op_norm_exp_le Y₁).trans (Real.exp_le_exp.mpr h₁)
  have hE2 : ‖E₂‖ ≤ Real.exp r := (su3_op_norm_exp_le Y₂).trans (Real.exp_le_exp.mpr h₂)
  have hE3 : ‖E₃‖ ≤ Real.exp r := (su3_op_norm_exp_le Y₃).trans (Real.exp_le_exp.mpr h₃)
  have hE4 : ‖E₄‖ ≤ Real.exp r := (su3_op_norm_exp_le Y₄).trans (Real.exp_le_exp.mpr h₄)
  have hquad_exp := su3_one_add_quad_le_exp hr0
  have hP1 : ‖P₁‖ ≤ Real.exp r := (su3_quad_factor_norm_le Y₁ h₁).trans hquad_exp
  have hP2 : ‖P₂‖ ≤ Real.exp r := (su3_quad_factor_norm_le Y₂ h₂).trans hquad_exp
  have hP3 : ‖P₃‖ ≤ Real.exp r := (su3_quad_factor_norm_le Y₃ h₃).trans hquad_exp
  have hP4 : ‖P₄‖ ≤ Real.exp r := (su3_quad_factor_norm_le Y₄ h₄).trans hquad_exp
  have hD1 : ‖E₁ - P₁‖ ≤ (Real.exp r / 6) * M ^ 3 :=
    (su3_op_norm_exp_sub_quad_le Y₁ h₁).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM1 3) (by positivity))
  have hD2 : ‖E₂ - P₂‖ ≤ (Real.exp r / 6) * M ^ 3 :=
    (su3_op_norm_exp_sub_quad_le Y₂ h₂).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM2 3) (by positivity))
  have hD3 : ‖E₃ - P₃‖ ≤ (Real.exp r / 6) * M ^ 3 :=
    (su3_op_norm_exp_sub_quad_le Y₃ h₃).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM3 3) (by positivity))
  have hD4 : ‖E₄ - P₄‖ ≤ (Real.exp r / 6) * M ^ 3 :=
    (su3_op_norm_exp_sub_quad_le Y₄ h₄).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM4 3) (by positivity))
  have htele :
      E₁ * E₂ * E₃ * E₄ - P₁ * P₂ * (P₃ * P₄) =
        (E₁ - P₁) * (E₂ * (E₃ * E₄)) +
        P₁ * ((E₂ - P₂) * (E₃ * E₄)) +
        (P₁ * P₂) * ((E₃ - P₃) * E₄) +
        (P₁ * P₂ * P₃) * (E₄ - P₄) := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  have htele_norm : ‖E₁ * E₂ * E₃ * E₄ - P₁ * P₂ * (P₃ * P₄)‖ ≤ (2 * Real.exp r ^ 4 / 3) * M ^ 3 := by
    have hE234 : ‖E₂ * (E₃ * E₄)‖ ≤ Real.exp r ^ 3 := by
      calc ‖E₂ * (E₃ * E₄)‖ ≤ ‖E₂‖ * (‖E₃‖ * ‖E₄‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.exp r * (Real.exp r * Real.exp r) :=
            mul_le_mul hE2 (mul_le_mul hE3 hE4 (norm_nonneg _) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp r ^ 3 := by ring
    have hE34 : ‖E₃ * E₄‖ ≤ Real.exp r ^ 2 := by
      calc ‖E₃ * E₄‖ ≤ ‖E₃‖ * ‖E₄‖ := norm_mul_le _ _
        _ ≤ Real.exp r * Real.exp r := mul_le_mul hE3 hE4 (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp r ^ 2 := by ring
    have hP12 : ‖P₁ * P₂‖ ≤ Real.exp r ^ 2 := by
      calc ‖P₁ * P₂‖ ≤ ‖P₁‖ * ‖P₂‖ := norm_mul_le _ _
        _ ≤ Real.exp r * Real.exp r := mul_le_mul hP1 hP2 (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp r ^ 2 := by ring
    have hP123 : ‖P₁ * P₂ * P₃‖ ≤ Real.exp r ^ 3 := by
      calc ‖P₁ * P₂ * P₃‖ ≤ ‖P₁ * P₂‖ * ‖P₃‖ := norm_mul_le _ _
        _ ≤ Real.exp r ^ 2 * Real.exp r := mul_le_mul hP12 hP3 (norm_nonneg _) (by positivity)
        _ = Real.exp r ^ 3 := by ring
    have ht1 : ‖(E₁ - P₁) * (E₂ * (E₃ * E₄))‖ ≤ (Real.exp r ^ 4 / 6) * M ^ 3 := by
      calc _ ≤ ‖E₁ - P₁‖ * ‖E₂ * (E₃ * E₄)‖ := norm_mul_le _ _
        _ ≤ ((Real.exp r / 6) * M ^ 3) * Real.exp r ^ 3 := mul_le_mul hD1 hE234 (norm_nonneg _) (by positivity)
        _ = (Real.exp r ^ 4 / 6) * M ^ 3 := by ring
    have ht2 : ‖P₁ * ((E₂ - P₂) * (E₃ * E₄))‖ ≤ (Real.exp r ^ 4 / 6) * M ^ 3 := by
      have hsub : ‖(E₂ - P₂) * (E₃ * E₄)‖ ≤ ((Real.exp r / 6) * M ^ 3) * Real.exp r ^ 2 :=
        (norm_mul_le _ _).trans (mul_le_mul hD2 hE34 (norm_nonneg _) (by positivity))
      calc _ ≤ ‖P₁‖ * ‖(E₂ - P₂) * (E₃ * E₄)‖ := norm_mul_le _ _
        _ ≤ Real.exp r * (((Real.exp r / 6) * M ^ 3) * Real.exp r ^ 2) :=
            mul_le_mul hP1 hsub (norm_nonneg _) (Real.exp_pos _).le
        _ = (Real.exp r ^ 4 / 6) * M ^ 3 := by ring
    have ht3 : ‖(P₁ * P₂) * ((E₃ - P₃) * E₄)‖ ≤ (Real.exp r ^ 4 / 6) * M ^ 3 := by
      have hsub : ‖(E₃ - P₃) * E₄‖ ≤ ((Real.exp r / 6) * M ^ 3) * Real.exp r :=
        (norm_mul_le _ _).trans (mul_le_mul hD3 hE4 (norm_nonneg _) (by positivity))
      calc _ ≤ ‖P₁ * P₂‖ * ‖(E₃ - P₃) * E₄‖ := norm_mul_le _ _
        _ ≤ Real.exp r ^ 2 * (((Real.exp r / 6) * M ^ 3) * Real.exp r) :=
            mul_le_mul hP12 hsub (norm_nonneg _) (by positivity)
        _ = (Real.exp r ^ 4 / 6) * M ^ 3 := by ring
    have ht4 : ‖(P₁ * P₂ * P₃) * (E₄ - P₄)‖ ≤ (Real.exp r ^ 4 / 6) * M ^ 3 := by
      calc _ ≤ ‖P₁ * P₂ * P₃‖ * ‖E₄ - P₄‖ := norm_mul_le _ _
        _ ≤ Real.exp r ^ 3 * ((Real.exp r / 6) * M ^ 3) :=
            mul_le_mul hP123 hD4 (norm_nonneg _) (by positivity)
        _ = (Real.exp r ^ 4 / 6) * M ^ 3 := by ring
    rw [htele]
    calc ‖(E₁ - P₁) * (E₂ * (E₃ * E₄)) + P₁ * ((E₂ - P₂) * (E₃ * E₄)) +
            (P₁ * P₂) * ((E₃ - P₃) * E₄) + (P₁ * P₂ * P₃) * (E₄ - P₄)‖
        ≤ ‖(E₁ - P₁) * (E₂ * (E₃ * E₄))‖ + ‖P₁ * ((E₂ - P₂) * (E₃ * E₄))‖ +
            ‖(P₁ * P₂) * ((E₃ - P₃) * E₄)‖ + ‖(P₁ * P₂ * P₃) * (E₄ - P₄)‖ :=
          su3_norm_add4_le _ _ _ _
      _ ≤ (Real.exp r ^ 4 / 6) * M ^ 3 + (Real.exp r ^ 4 / 6) * M ^ 3 +
            (Real.exp r ^ 4 / 6) * M ^ 3 + (Real.exp r ^ 4 / 6) * M ^ 3 :=
          add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
      _ = (2 * Real.exp r ^ 4 / 3) * M ^ 3 := by ring
  have hpoly := hM ▸ su3_four_factor_poly_rem_le Y₁ Y₂ Y₃ Y₄ h₁ h₂ h₃ h₄
  have hsplit_all :
      E₁ * E₂ * E₃ * E₄ - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄ =
        (E₁ * E₂ * E₃ * E₄ - P₁ * P₂ * (P₃ * P₄)) +
          (P₁ * P₂ * (P₃ * P₄) - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄) := by
    abel
  rw [show NormedSpace.exp Y₁ * NormedSpace.exp Y₂ * NormedSpace.exp Y₃ * NormedSpace.exp Y₄ -
        su3FourFactorQuad Y₁ Y₂ Y₃ Y₄ =
      (E₁ * E₂ * E₃ * E₄ - P₁ * P₂ * (P₃ * P₄)) +
        (P₁ * P₂ * (P₃ * P₄) - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄) from hsplit_all]
  calc _ ≤ ‖E₁ * E₂ * E₃ * E₄ - P₁ * P₂ * (P₃ * P₄)‖ +
          ‖P₁ * P₂ * (P₃ * P₄) - su3FourFactorQuad Y₁ Y₂ Y₃ Y₄‖ := norm_add_le _ _
    _ ≤ (2 * Real.exp r ^ 4 / 3) * M ^ 3 +
          ((1 + r / 4) * (1 + r + r ^ 2 / 2) ^ 2 +
            (1 + 2 * r + 2 * r ^ 2) * (1 + r / 4) +
            (8 + 4 * r)) * M ^ 3 := add_le_add htele_norm hpoly
    _ = su3FourFactorProdConst r * M ^ 3 := by
        unfold su3FourFactorProdConst
        ring

/-- **Item 2 (Sum-of-cubes specialization for `Y = (X₁, X₂, -X₃, -X₄)`):**
`‖exp X₁ * exp X₂ * exp (-X₃) * exp (-X₄) - su3PlaquetteQuad X₁ X₂ X₃ X₄‖ ≤ su3FourFactorProdConst r * (‖X₁‖ ^ 3 + ‖X₂‖ ^ 3 + ‖X₃‖ ^ 3 + ‖X₄‖ ^ 3)`. -/
theorem su3_plaquette_exp_sub_quad_le_sum
    (X₁ X₂ X₃ X₄ : SU3Op) {r : ℝ}
    (h₁ : ‖X₁‖ ≤ r) (h₂ : ‖X₂‖ ≤ r) (h₃ : ‖X₃‖ ≤ r) (h₄ : ‖X₄‖ ≤ r) :
    ‖NormedSpace.exp X₁ * NormedSpace.exp X₂ * NormedSpace.exp (-X₃) * NormedSpace.exp (-X₄) -
        su3PlaquetteQuad X₁ X₂ X₃ X₄‖ ≤
      su3FourFactorProdConst r * (‖X₁‖ ^ 3 + ‖X₂‖ ^ 3 + ‖X₃‖ ^ 3 + ‖X₄‖ ^ 3) := by
  have hmax := su3_four_factor_exp_sub_quad_le_max X₁ X₂ (-X₃) (-X₄) h₁ h₂
    (by simpa [norm_neg] using h₃) (by simpa [norm_neg] using h₄)
  have hnorm_sum :
      (max (max ‖X₁‖ ‖X₂‖) (max ‖-X₃‖ ‖-X₄‖)) ^ 3 ≤
        ‖X₁‖ ^ 3 + ‖X₂‖ ^ 3 + ‖X₃‖ ^ 3 + ‖X₄‖ ^ 3 := by
    simp only [norm_neg]
    have hnn1 : 0 ≤ ‖X₁‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
    have hnn2 : 0 ≤ ‖X₂‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
    have hnn3 : 0 ≤ ‖X₃‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
    have hnn4 : 0 ≤ ‖X₄‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
    rcases le_total (max ‖X₁‖ ‖X₂‖) (max ‖X₃‖ ‖X₄‖) with h12 | h34
    · rw [max_eq_right h12]
      rcases le_total ‖X₃‖ ‖X₄‖ with hle | hge
      · rw [max_eq_right hle]; linarith only [hnn1, hnn2, hnn3]
      · rw [max_eq_left hge]; linarith only [hnn1, hnn2, hnn4]
    · rw [max_eq_left h34]
      rcases le_total ‖X₁‖ ‖X₂‖ with hle | hge
      · rw [max_eq_right hle]; linarith only [hnn1, hnn3, hnn4]
      · rw [max_eq_left hge]; linarith only [hnn2, hnn3, hnn4]
  have hr0 : 0 ≤ r := (norm_nonneg X₁).trans h₁
  exact hmax.trans (mul_le_mul_of_nonneg_left hnorm_sum (su3FourFactorProdConst_nonneg hr0))

end CubicExpAndFourFactor

section PlaquettePotentialLinearization

private lemma chain_basis_vec_norm (j : Fin 3) :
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

private lemma chain_entry_norm_le_op_norm (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    ‖M i j‖ ≤ ‖su3ToOp M‖ := by
  let ej : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := chain_basis_vec_norm j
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

private lemma chain_frobenius_sq_eq_trace (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq M = ((Matrix.conjTranspose M * M).trace).re := by
  unfold su3FrobeniusSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma chain_abs_trace_re_div_three_le_op_norm (D : Matrix (Fin 3) (Fin 3) ℂ) :
    |(D.trace).re / 3| ≤ ‖su3ToOp D‖ := by
  have hpos3 : (0 : ℝ) < 3 := by norm_num
  have htr : |((D.trace).re)| ≤ 3 * ‖su3ToOp D‖ := by
    calc |((D.trace).re)|
        ≤ ‖D.trace‖ := Complex.abs_re_le_norm D.trace
      _ = ‖∑ i : Fin 3, D i i‖ := by rfl
      _ ≤ ∑ i : Fin 3, ‖D i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ‖su3ToOp D‖ := Finset.sum_le_sum fun i _ => chain_entry_norm_le_op_norm D i i
      _ = 3 * ‖su3ToOp D‖ := by simp [Finset.sum_const]
  rw [abs_div, abs_of_pos hpos3, div_le_iff₀ hpos3]
  linarith only [htr]

private lemma chain_expChart_op_eq (v : Fin 8 → ℝ) :
    su3ToOp (su3ExpChart v).1 = NormedSpace.exp (Complex.I • su3ToOp (su3HermMatrix v)) := by
  change su3ToOp (su3ToOp.symm _) = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

private lemma chain_expChart_inv_op_eq (v : Fin 8 → ℝ) :
    su3ToOp ((su3ExpChart v)⁻¹).1 =
      NormedSpace.exp (-(Complex.I • su3ToOp (su3HermMatrix v))) := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  let X : SU3Op := Complex.I • su3ToOp (su3HermMatrix v)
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
          rw [← mul_assoc, chain_expChart_op_eq]
    _ = NormedSpace.exp (-X) := by rw [hmul_one, one_mul]

/-- **Item 3 (Exact trace & commutator cancellation for `su3PlaquetteQuad`):**
for any traceless Hermitian matrices `H₁, H₂, H₃, H₄`, the normalized real trace functional
`1 - Re Tr(Q_mat) / 3` of `Q_mat := su3ToOp.symm (su3PlaquetteQuad (I • su3ToOp H₁) ...)` equals
`(1 / 6) * su3FrobeniusSq (H₁ + H₂ - H₃ - H₄)`. -/
theorem su3_plaquetteQuad_trace_re
    {H₁ H₂ H₃ H₄ : Matrix (Fin 3) (Fin 3) ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hH₃ : H₃.IsHermitian) (hH₄ : H₄.IsHermitian)
    (htr₁ : H₁.trace = 0) (htr₂ : H₂.trace = 0)
    (htr₃ : H₃.trace = 0) (htr₄ : H₄.trace = 0) :
    1 - ((su3ToOp.symm (su3PlaquetteQuad (Complex.I • su3ToOp H₁) (Complex.I • su3ToOp H₂)
        (Complex.I • su3ToOp H₃) (Complex.I • su3ToOp H₄))).trace).re / 3 =
      (1 / 6 : ℝ) * su3FrobeniusSq (H₁ + H₂ - H₃ - H₄) := by
  let X₁ := Complex.I • su3ToOp H₁
  let X₂ := Complex.I • su3ToOp H₂
  let X₃ := Complex.I • su3ToOp H₃
  let X₄ := Complex.I • su3ToOp H₄
  have hs1 : su3ToOp.symm X₁ = Complex.I • H₁ := by
    rw [show X₁ = Complex.I • su3ToOp H₁ from rfl, map_smul, StarAlgEquiv.symm_apply_apply]
  have hs2 : su3ToOp.symm X₂ = Complex.I • H₂ := by
    rw [show X₂ = Complex.I • su3ToOp H₂ from rfl, map_smul, StarAlgEquiv.symm_apply_apply]
  have hs3 : su3ToOp.symm X₃ = Complex.I • H₃ := by
    rw [show X₃ = Complex.I • su3ToOp H₃ from rfl, map_smul, StarAlgEquiv.symm_apply_apply]
  have hs4 : su3ToOp.symm X₄ = Complex.I • H₄ := by
    rw [show X₄ = Complex.I • su3ToOp H₄ from rfl, map_smul, StarAlgEquiv.symm_apply_apply]
  have himul : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, (Complex.I • A) * (Complex.I • B) = -(A * B) := by
    intro A B
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hQ_mat :
      su3ToOp.symm (su3PlaquetteQuad X₁ X₂ X₃ X₄) =
        1 + Complex.I • (H₁ + H₂ - H₃ - H₄) -
          (1 / 2 : ℂ) • (H₁ ^ 2 + H₂ ^ 2 + H₃ ^ 2 + H₄ ^ 2) -
          (H₁ * H₂ - H₁ * H₃ - H₁ * H₄ - H₂ * H₃ - H₂ * H₄ + H₃ * H₄) := by
    unfold su3PlaquetteQuad su3FourFactorQuad
    simp only [map_add, map_neg, map_mul, map_one, map_smul,
      hs1, hs2, hs3, hs4, pow_two, neg_mul, mul_neg, neg_neg, himul]
    simp only [smul_add, smul_neg, neg_add, sub_eq_add_neg]
    abel
  have hlin_tr : (Complex.I • (H₁ + H₂ - H₃ - H₄)).trace = 0 := by
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
      htr₁, htr₂, htr₃, htr₄]
    simp
  let F := H₁ + H₂ - H₃ - H₄
  have hF_sq :
      (F ^ 2).trace =
        (H₁ ^ 2 + H₂ ^ 2 + H₃ ^ 2 + H₄ ^ 2).trace +
          2 * (H₁ * H₂ - H₁ * H₃ - H₁ * H₄ - H₂ * H₃ - H₂ * H₄ + H₃ * H₄).trace := by
    have hF_exp :
        F ^ 2 =
          (H₁ ^ 2 + H₂ ^ 2 + H₃ ^ 2 + H₄ ^ 2) +
            (H₁ * H₂ + H₂ * H₁) - (H₁ * H₃ + H₃ * H₁) - (H₁ * H₄ + H₄ * H₁) -
            (H₂ * H₃ + H₃ * H₂) - (H₂ * H₄ + H₄ * H₂) + (H₃ * H₄ + H₄ * H₃) := by
      dsimp only [F]
      simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub]
      abel
    rw [hF_exp]
    simp only [Matrix.trace_add, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm H₂ H₁, Matrix.trace_mul_comm H₃ H₁, Matrix.trace_mul_comm H₄ H₁,
      Matrix.trace_mul_comm H₃ H₂, Matrix.trace_mul_comm H₄ H₂, Matrix.trace_mul_comm H₄ H₃]
    ring
  have hQ_tr :
      (su3ToOp.symm (su3PlaquetteQuad X₁ X₂ X₃ X₄)).trace =
        (3 : ℂ) - (1 / 2 : ℂ) * (F ^ 2).trace := by
    rw [hQ_mat]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, hlin_tr, add_zero,
      Matrix.trace_smul, smul_eq_mul]
    rw [hF_sq]
    norm_num
    ring
  have hF_herm : Matrix.conjTranspose F = F := by
    change Matrix.conjTranspose (H₁ + H₂ - H₃ - H₄) = H₁ + H₂ - H₃ - H₄
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      hH₁.eq, hH₂.eq, hH₃.eq, hH₄.eq]
  have hF_frob : su3FrobeniusSq F = ((F ^ 2).trace).re := by
    rw [chain_frobenius_sq_eq_trace, hF_herm, pow_two]
  rw [hQ_tr]
  simp only [Complex.sub_re, Complex.mul_re]
  have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have h3re : ((3 : ℂ)).re = 3 := by norm_num
  rw [hhalf_im, hhalf_re, h3re, ← hF_frob]
  ring

/-- **Item 3 (Literal SU(3) Wilson plaquette potential vs Lie-algebra quadratic curvature):**
given `U₁, U₂, U₃, U₄ : SU3Matrix` inside `su3ClassCostBall (1 / 6)` with logarithmic operators
`Xᵢ := Complex.I • su3ToOp (su3HermMatrix (su3LogCoords Uᵢ))` of norm at most `r`,
`|su3ClassCost (U₁ * U₂ * U₃⁻¹ * U₄⁻¹) - (1 / 6) * su3FrobeniusSq (H₁ + H₂ - H₃ - H₄)| ≤ su3FourFactorProdConst r * (max_norm) ^ 3`. -/
theorem su3_plaquette_cost_sub_quad_le_max
    {U₁ U₂ U₃ U₄ : SU3Matrix}
    (h₁ : U₁ ∈ su3ClassCostBall ((1 : ℝ) / 6))
    (h₂ : U₂ ∈ su3ClassCostBall ((1 : ℝ) / 6))
    (h₃ : U₃ ∈ su3ClassCostBall ((1 : ℝ) / 6))
    (h₄ : U₄ ∈ su3ClassCostBall ((1 : ℝ) / 6))
    {r : ℝ}
    (hr₁ : ‖su3ToOp (su3HermMatrix (su3LogCoords U₁))‖ ≤ r)
    (hr₂ : ‖su3ToOp (su3HermMatrix (su3LogCoords U₂))‖ ≤ r)
    (hr₃ : ‖su3ToOp (su3HermMatrix (su3LogCoords U₃))‖ ≤ r)
    (hr₄ : ‖su3ToOp (su3HermMatrix (su3LogCoords U₄))‖ ≤ r) :
    |su3ClassCost (U₁ * U₂ * U₃⁻¹ * U₄⁻¹) -
        (1 / 6 : ℝ) * su3FrobeniusSq
          (su3HermMatrix (su3LogCoords U₁) + su3HermMatrix (su3LogCoords U₂) -
            su3HermMatrix (su3LogCoords U₃) - su3HermMatrix (su3LogCoords U₄))| ≤
      su3FourFactorProdConst r *
        (max
          (max ‖su3ToOp (su3HermMatrix (su3LogCoords U₁))‖
               ‖su3ToOp (su3HermMatrix (su3LogCoords U₂))‖)
          (max ‖su3ToOp (su3HermMatrix (su3LogCoords U₃))‖
               ‖su3ToOp (su3HermMatrix (su3LogCoords U₄))‖)) ^ 3 := by
  let v₁ := su3LogCoords U₁
  let v₂ := su3LogCoords U₂
  let v₃ := su3LogCoords U₃
  let v₄ := su3LogCoords U₄
  let H₁ := su3HermMatrix v₁
  let H₂ := su3HermMatrix v₂
  let H₃ := su3HermMatrix v₃
  let H₄ := su3HermMatrix v₄
  let X₁ := Complex.I • su3ToOp H₁
  let X₂ := Complex.I • su3ToOp H₂
  let X₃ := Complex.I • su3ToOp H₃
  let X₄ := Complex.I • su3ToOp H₄
  have heq₁ : su3ExpChart v₁ = U₁ := (su3_expChart_su3LogCoords_eq h₁).1
  have heq₂ : su3ExpChart v₂ = U₂ := (su3_expChart_su3LogCoords_eq h₂).1
  have heq₃ : su3ExpChart v₃ = U₃ := (su3_expChart_su3LogCoords_eq h₃).1
  have heq₄ : su3ExpChart v₄ = U₄ := (su3_expChart_su3LogCoords_eq h₄).1
  have hP_op :
      su3ToOp (U₁ * U₂ * U₃⁻¹ * U₄⁻¹).1 =
        NormedSpace.exp X₁ * NormedSpace.exp X₂ * NormedSpace.exp (-X₃) * NormedSpace.exp (-X₄) := by
    rw [← heq₁, ← heq₂, ← heq₃, ← heq₄]
    change su3ToOp ((su3ExpChart v₁).1 * (su3ExpChart v₂).1 * ((su3ExpChart v₃)⁻¹).1 *
      ((su3ExpChart v₄)⁻¹).1) = _
    rw [map_mul, map_mul, map_mul, chain_expChart_op_eq v₁, chain_expChart_op_eq v₂,
      chain_expChart_inv_op_eq v₃, chain_expChart_inv_op_eq v₄]
  let Q_mat := su3ToOp.symm (su3PlaquetteQuad X₁ X₂ X₃ X₄)
  have hQ_cost :
      1 - (Q_mat.trace).re / 3 = (1 / 6 : ℝ) * su3FrobeniusSq (H₁ + H₂ - H₃ - H₄) :=
    su3_plaquetteQuad_trace_re
      (su3_herm_matrix_isHermitian v₁) (su3_herm_matrix_isHermitian v₂)
      (su3_herm_matrix_isHermitian v₃) (su3_herm_matrix_isHermitian v₄)
      (su3_herm_matrix_trace v₁) (su3_herm_matrix_trace v₂)
      (su3_herm_matrix_trace v₃) (su3_herm_matrix_trace v₄)
  have hdiff_cost :
      su3ClassCost (U₁ * U₂ * U₃⁻¹ * U₄⁻¹) -
          (1 / 6 : ℝ) * su3FrobeniusSq (H₁ + H₂ - H₃ - H₄) =
        ((Q_mat - (U₁ * U₂ * U₃⁻¹ * U₄⁻¹).1).trace).re / 3 := by
    rw [← hQ_cost]
    unfold su3ClassCost
    rw [Matrix.trace_sub, Complex.sub_re]
    ring
  have hX₁ : ‖X₁‖ = ‖su3ToOp H₁‖ := by rw [show X₁ = Complex.I • su3ToOp H₁ from rfl, norm_smul, Complex.norm_I, one_mul]
  have hX₂ : ‖X₂‖ = ‖su3ToOp H₂‖ := by rw [show X₂ = Complex.I • su3ToOp H₂ from rfl, norm_smul, Complex.norm_I, one_mul]
  have hX₃ : ‖-X₃‖ = ‖su3ToOp H₃‖ := by rw [norm_neg, show X₃ = Complex.I • su3ToOp H₃ from rfl, norm_smul, Complex.norm_I, one_mul]
  have hX₄ : ‖-X₄‖ = ‖su3ToOp H₄‖ := by rw [norm_neg, show X₄ = Complex.I • su3ToOp H₄ from rfl, norm_smul, Complex.norm_I, one_mul]
  have hprod := su3_four_factor_exp_sub_quad_le_max X₁ X₂ (-X₃) (-X₄)
    (hX₁ ▸ hr₁) (hX₂ ▸ hr₂) (hX₃ ▸ hr₃) (hX₄ ▸ hr₄)
  have hnorm_diff :
      ‖su3ToOp (Q_mat - (U₁ * U₂ * U₃⁻¹ * U₄⁻¹).1)‖ =
        ‖NormedSpace.exp X₁ * NormedSpace.exp X₂ * NormedSpace.exp (-X₃) * NormedSpace.exp (-X₄) -
            su3PlaquetteQuad X₁ X₂ X₃ X₄‖ := by
    rw [map_sub, StarAlgEquiv.apply_symm_apply, hP_op, norm_sub_rev]
  rw [hdiff_cost]
  calc |((Q_mat - (U₁ * U₂ * U₃⁻¹ * U₄⁻¹).1).trace).re / 3|
      ≤ ‖su3ToOp (Q_mat - (U₁ * U₂ * U₃⁻¹ * U₄⁻¹).1)‖ :=
        chain_abs_trace_re_div_three_le_op_norm _
    _ = ‖NormedSpace.exp X₁ * NormedSpace.exp X₂ * NormedSpace.exp (-X₃) * NormedSpace.exp (-X₄) -
          su3PlaquetteQuad X₁ X₂ X₃ X₄‖ := hnorm_diff
    _ ≤ su3FourFactorProdConst r * (max (max ‖X₁‖ ‖X₂‖) (max ‖-X₃‖ ‖-X₄‖)) ^ 3 := hprod
    _ = su3FourFactorProdConst r *
          (max (max ‖su3ToOp H₁‖ ‖su3ToOp H₂‖) (max ‖su3ToOp H₃‖ ‖su3ToOp H₄‖)) ^ 3 := by
        rw [hX₁, hX₂, hX₃, hX₄]

end PlaquettePotentialLinearization

section FiniteCubeQuadraticAction

/-- Maximal-tree gauge-transformed link configuration on the `[0..R]^4` cube at `x₀`. -/
noncomputable def su3CubeTreeGaugeLinks
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) : FourDimensionalGroupLinks SU3Matrix L :=
  fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links

/-- Literal finite-cube Wilson action restricted to `su3CubePlaquetteSet L x₀ R`. -/
noncomputable def su3CubeAction
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) : ℝ :=
  β * ∑ p ∈ su3CubePlaquetteSet L x₀ R,
    su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)

/-- Lie-algebra discrete plaquette curvature `H₁ + H₂ - H₃ - H₄` in `su(3)` for `U` at `p`. -/
noncomputable def su3PlaquetteLogCurvature
    {L : ℕ} (U : FourDimensionalGroupLinks SU3Matrix L)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  su3HermMatrix (su3LogCoords (U p.1 p.2.1)) +
    su3HermMatrix (su3LogCoords (U (fourDimensionalShift p.1 p.2.1) p.2.2)) -
    su3HermMatrix (su3LogCoords (U (fourDimensionalShift p.1 p.2.2) p.2.1)) -
    su3HermMatrix (su3LogCoords (U p.1 p.2.2))

/-- Quadratic curvature potential `(1 / 6) * su3FrobeniusSq (H₁ + H₂ - H₃ - H₄)` of a plaquette. -/
noncomputable def su3PlaquetteQuadPotential
    {L : ℕ} (U : FourDimensionalGroupLinks SU3Matrix L)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) : ℝ :=
  (1 / 6 : ℝ) * su3FrobeniusSq (su3PlaquetteLogCurvature U p)

/-- Quadratic finite-cube action on `su3CubePlaquetteSet L x₀ R` in tree-gauge log coordinates. -/
noncomputable def su3CubeQuadAction
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) : ℝ :=
  β * ∑ p ∈ su3CubePlaquetteSet L x₀ R,
    su3PlaquetteQuadPotential (su3CubeTreeGaugeLinks x₀ R links) p

theorem su3CubeAction_nonneg
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ su3CubeAction L x₀ R links β := by
  unfold su3CubeAction
  exact mul_nonneg hβ (Finset.sum_nonneg fun p _ => (su3_class_cost_bounds _).1)

theorem su3CubeQuadAction_nonneg
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ su3CubeQuadAction L x₀ R links β := by
  unfold su3CubeQuadAction su3PlaquetteQuadPotential su3FrobeniusSq
  exact mul_nonneg hβ (Finset.sum_nonneg fun p _ => mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem su3CubeAction_gauge_invariant
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) :
    su3CubeAction L x₀ R (su3CubeTreeGaugeLinks x₀ R links) β =
      su3CubeAction L x₀ R links β := by
  unfold su3CubeAction su3CubeTreeGaugeLinks
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [four_dimensional_plaquette_gauge_covariant, su3_class_cost_conj_invariant]

private lemma chain_shift_cubeSite
    {L R : ℕ} (x₀ : FourDimensionalTorusSite L) (c : Fin 4 → Fin (R + 1)) (μ : Fin 4)
    (hcμ : (c μ).val < R) :
    fourDimensionalShift (su3CubeSite x₀ (fun α => (c α).val)) μ =
      su3CubeSite x₀ (fun α => (Function.update c μ ⟨(c μ).val + 1, by omega⟩ α).val) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp [fourDimensionalShift, su3CubeSite, Nat.cast_add, add_assoc]
  · simp [fourDimensionalShift, su3CubeSite, hα]

private lemma chain_cubePlaquette_edges_mem
    {L R : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L}
    {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ su3CubePlaquetteSet L x₀ R) :
    IsCubeLink x₀ R p.1 p.2.1 ∧
      IsCubeLink x₀ R (fourDimensionalShift p.1 p.2.1) p.2.2 ∧
      IsCubeLink x₀ R (fourDimensionalShift p.1 p.2.2) p.2.1 ∧
      IsCubeLink x₀ R p.1 p.2.2 := by
  classical
  have hp_f : p ∈ fourDimensionalPlaquetteSet L := su3CubePlaquetteSet_subset L x₀ R hp
  have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp_f).2
  have hne : p.2.1 ≠ p.2.2 := ne_of_lt hlt
  obtain ⟨c, hc1, hc2, hsite⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨⟨c, hc1, hsite⟩, ?_, ?_, ⟨c, hc2, hsite⟩⟩
  · let c₁ : Fin 4 → Fin (R + 1) := Function.update c p.2.1 ⟨(c p.2.1).val + 1, by omega⟩
    refine ⟨c₁, ?_, ?_⟩
    · simpa [c₁, hne.symm] using hc2
    · rw [← hsite]
      exact (chain_shift_cubeSite x₀ c p.2.1 hc1).symm
  · let c₂ : Fin 4 → Fin (R + 1) := Function.update c p.2.2 ⟨(c p.2.2).val + 1, by omega⟩
    refine ⟨c₂, ?_, ?_⟩
    · simpa [c₂, hne] using hc1
    · rw [← hsite]
      exact (chain_shift_cubeSite x₀ c p.2.2 hc2).symm

/-- **Item 4 (Deterministic finite-cube Wilson action vs quadratic action remainder):**
whenever all internal cube links of `U := su3CubeTreeGaugeLinks x₀ R links` lie in
`su3ClassCostBall (1 / 6)` with logarithmic operator norms bounded by `r` (`0 ≤ r`), the difference
between `su3CubeAction` and `su3CubeQuadAction` satisfies the explicit `6 * (R + 1) ^ 4` bound. -/
theorem su3_cube_action_sub_quad_action_le_of_bounds
    {L R : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hcube : ∀ x μ, IsCubeLink x₀ R x μ →
      su3CubeTreeGaugeLinks x₀ R links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
      ‖su3ToOp (su3HermMatrix (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)))‖ ≤ r) :
    |su3CubeAction L x₀ R links β - su3CubeQuadAction L x₀ R links β| ≤
      6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r * r ^ 3) := by
  let U := su3CubeTreeGaugeLinks x₀ R links
  have hp_bound : ∀ p ∈ su3CubePlaquetteSet L x₀ R,
      |su3ClassCost (fourDimensionalPlaquette U p.1 p.2.1 p.2.2) - su3PlaquetteQuadPotential U p| ≤
        su3FourFactorProdConst r * r ^ 3 := by
    intro p hp
    obtain ⟨he1, he2, he3, he4⟩ := chain_cubePlaquette_edges_mem hp
    obtain ⟨hb1, hn1⟩ := hcube _ _ he1
    obtain ⟨hb2, hn2⟩ := hcube _ _ he2
    obtain ⟨hb3, hn3⟩ := hcube _ _ he3
    obtain ⟨hb4, hn4⟩ := hcube _ _ he4
    have hplaq := su3_plaquette_cost_sub_quad_le_max hb1 hb2 hb3 hb4 hn1 hn2 hn3 hn4
    have hmax_le :
        (max
          (max ‖su3ToOp (su3HermMatrix (su3LogCoords (U p.1 p.2.1)))‖
               ‖su3ToOp (su3HermMatrix (su3LogCoords (U (fourDimensionalShift p.1 p.2.1) p.2.2)))‖)
          (max ‖su3ToOp (su3HermMatrix (su3LogCoords (U (fourDimensionalShift p.1 p.2.2) p.2.1)))‖
               ‖su3ToOp (su3HermMatrix (su3LogCoords (U p.1 p.2.2)))‖)) ^ 3 ≤ r ^ 3 := by
      have hmax0 : 0 ≤
          max
            (max ‖su3ToOp (su3HermMatrix (su3LogCoords (U p.1 p.2.1)))‖
                 ‖su3ToOp (su3HermMatrix (su3LogCoords (U (fourDimensionalShift p.1 p.2.1) p.2.2)))‖)
            (max ‖su3ToOp (su3HermMatrix (su3LogCoords (U (fourDimensionalShift p.1 p.2.2) p.2.1)))‖
                 ‖su3ToOp (su3HermMatrix (su3LogCoords (U p.1 p.2.2)))‖) :=
        le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
      exact pow_le_pow_left₀ hmax0 (max_le (max_le hn1 hn2) (max_le hn3 hn4)) 3
    have hplaq' :
        |su3ClassCost (fourDimensionalPlaquette U p.1 p.2.1 p.2.2) - su3PlaquetteQuadPotential U p| ≤
          su3FourFactorProdConst r *
            (max
              (max ‖su3ToOp (su3HermMatrix (su3LogCoords (U p.1 p.2.1)))‖
                   ‖su3ToOp (su3HermMatrix (su3LogCoords (U (fourDimensionalShift p.1 p.2.1) p.2.2)))‖)
              (max ‖su3ToOp (su3HermMatrix (su3LogCoords (U (fourDimensionalShift p.1 p.2.2) p.2.1)))‖
                   ‖su3ToOp (su3HermMatrix (su3LogCoords (U p.1 p.2.2)))‖)) ^ 3 := by
      simpa [fourDimensionalPlaquette, su3PlaquetteQuadPotential, su3PlaquetteLogCurvature] using hplaq
    exact hplaq'.trans (mul_le_mul_of_nonneg_left hmax_le (su3FourFactorProdConst_nonneg hr))
  rw [← su3CubeAction_gauge_invariant L x₀ R links β]
  have hact_diff :
      su3CubeAction L x₀ R U β - su3CubeQuadAction L x₀ R links β =
        β * ∑ p ∈ su3CubePlaquetteSet L x₀ R,
          (su3ClassCost (fourDimensionalPlaquette U p.1 p.2.1 p.2.2) - su3PlaquetteQuadPotential U p) := by
    unfold su3CubeAction su3CubeQuadAction
    rw [Finset.sum_sub_distrib, mul_sub]
  rw [hact_diff, abs_mul, abs_of_nonneg hβ]
  have hsum_abs :
      |∑ p ∈ su3CubePlaquetteSet L x₀ R,
          (su3ClassCost (fourDimensionalPlaquette U p.1 p.2.1 p.2.2) - su3PlaquetteQuadPotential U p)| ≤
        ((su3CubePlaquetteSet L x₀ R).card : ℝ) * (su3FourFactorProdConst r * r ^ 3) := by
    calc |∑ p ∈ su3CubePlaquetteSet L x₀ R,
            (su3ClassCost (fourDimensionalPlaquette U p.1 p.2.1 p.2.2) - su3PlaquetteQuadPotential U p)|
        ≤ ∑ p ∈ su3CubePlaquetteSet L x₀ R,
            |su3ClassCost (fourDimensionalPlaquette U p.1 p.2.1 p.2.2) - su3PlaquetteQuadPotential U p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ su3CubePlaquetteSet L x₀ R, (su3FourFactorProdConst r * r ^ 3) :=
          Finset.sum_le_sum hp_bound
      _ = ((su3CubePlaquetteSet L x₀ R).card : ℝ) * (su3FourFactorProdConst r * r ^ 3) := by
          simp [Finset.sum_const, mul_comm]
  have hcardR : ((su3CubePlaquetteSet L x₀ R).card : ℝ) ≤ 6 * (R + 1 : ℝ) ^ 4 := by
    exact_mod_cast su3CubePlaquetteSet_card_le L x₀ R
  calc β * |∑ p ∈ su3CubePlaquetteSet L x₀ R,
            (su3ClassCost (fourDimensionalPlaquette U p.1 p.2.1 p.2.2) - su3PlaquetteQuadPotential U p)|
      ≤ β * (((su3CubePlaquetteSet L x₀ R).card : ℝ) * (su3FourFactorProdConst r * r ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum_abs hβ
    _ ≤ β * ((6 * (R + 1 : ℝ) ^ 4) * (su3FourFactorProdConst r * r ^ 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ hβ
        exact mul_le_mul_of_nonneg_right hcardR (mul_nonneg (su3FourFactorProdConst_nonneg hr) (pow_nonneg hr 3))
    _ = 6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r * r ^ 3) := by ring

/-- Explicit threshold ensuring both `su3ClassCostBall (1 / 6)` localization and operator-norm radius `r`
for every internal `[0..R]^4` cube link on even tori `L = 2 * M` with probability `≥ 1 - δ`. -/
noncomputable def su3CubeTaylorBeta (R : ℕ) (r δ : ℝ) : ℝ :=
  su3BoxSmallFieldBeta (6 * (R + 1) ^ 4)
    (min (1 / (60 * (R + 1 : ℝ) ^ 2)) (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2))) δ

theorem su3_cube_taylor_beta_ge_crossover (R : ℕ) (r δ : ℝ) :
    su3PeierlsCrossoverBeta
        (min (1 / (60 * (R + 1 : ℝ) ^ 2)) (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2))) ≤
      su3CubeTaylorBeta R r δ :=
  su3_box_small_field_beta_ge_crossover _ _ _

/-- **Item 4 (`1 - δ` cube-action remainder on the already-proved `su3CubeLocalizationBeta` event at `r = π / 3`):**
no additional coupling condition beyond `su3CubeLocalizationBeta R δ ≤ β` is needed. -/
theorem su3_even_L_cube_action_sub_quad_action_prob
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3CubeLocalizationBeta R δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_peierls_crossover_beta_ge_one (1 / (60 * (R + 1 : ℝ) ^ 2)),
            su3_cube_localization_beta_ge_crossover R δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          {links |
            |su3CubeAction L x₀ R links β - su3CubeQuadAction L x₀ R links β| ≤
              6 * (R + 1 : ℝ) ^ 4 * β *
                (su3FourFactorProdConst (Real.pi / 3) * (Real.pi / 3) ^ 3)})) := by
  have hβ0 : 0 ≤ β := by
    linarith [su3_peierls_crossover_beta_ge_one (1 / (60 * (R + 1 : ℝ) ^ 2)),
      su3_cube_localization_beta_ge_crossover R δ]
  have hloc := su3_even_L_cube_tree_exp_chart_linearization_prob L hEven hRL x₀ hδ hβ
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one (1 / (60 * (R + 1 : ℝ) ^ 2)),
        su3_cube_localization_beta_ge_crossover R δ]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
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
          (9 * Real.pi ^ 2 * Real.exp (Real.pi / 3) / 80) * ((R : ℝ) ^ 2 / (R + 1 : ℝ) ^ 2)} ⊆
      {links |
        |su3CubeAction L x₀ R links β - su3CubeQuadAction L x₀ R links β| ≤
          6 * (R + 1 : ℝ) ^ 4 * β *
            (su3FourFactorProdConst (Real.pi / 3) * (Real.pi / 3) ^ 3)} := by
    intro links hlinks
    refine su3_cube_action_sub_quad_action_le_of_bounds x₀ links hβ0 (by positivity) fun x μ hlink => ?_
    have hball := (hlinks x μ hlink).1
    exact ⟨hball, (su3_logCoords_op_norm_bounds_of_ball hball).1.le⟩
  exact hloc.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- **Item 4 (Arbitrary radius `0 < r` finite-cube action Taylor remainder probability theorem):**
for any `[NeZero L]`, `Even L`, `R + 1 ≤ L`, `0 < r`, `0 < δ`, and `su3CubeTaylorBeta R r δ ≤ β`,
the `su3FiniteWilsonProbability` that `|su3CubeAction - su3CubeQuadAction| ≤ 6 * (R + 1)^4 * β * C_prod(r) * r^3`
is at least `1 - δ`. -/
theorem su3_even_L_cube_action_sub_quad_action_prob_of_radius
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {r δ β : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hβ : su3CubeTaylorBeta R r δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by
            have h1 := su3_peierls_crossover_beta_ge_one
              (min (1 / (60 * (R + 1 : ℝ) ^ 2)) (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2)))
            have h2 := su3_cube_taylor_beta_ge_crossover R r δ
            linarith) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          {links |
            |su3CubeAction L x₀ R links β - su3CubeQuadAction L x₀ R links β| ≤
              6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r * r ^ 3)})) := by
  let ε : ℝ := min (1 / (60 * (R + 1 : ℝ) ^ 2)) (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hβ0 : 0 ≤ β := by
    linarith [su3_peierls_crossover_beta_ge_one ε, su3_cube_taylor_beta_ge_crossover R r δ]
  have hdom := su3_even_L_box_small_field_dominance L hEven (6 * (R + 1) ^ 4) hε hδ hβ
    (su3CubePlaquetteSet_subset L x₀ R) (su3CubePlaquetteSet_card_le L x₀ R)
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one ε,
        su3_cube_taylor_beta_ge_crossover R r δ]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R) ⊆
        {links |
          |su3CubeAction L x₀ R links β - su3CubeQuadAction L x₀ R links β| ≤
            6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r * r ^ 3)} := by
    intro links hlinks
    refine su3_cube_action_sub_quad_action_le_of_bounds x₀ links hβ0 hr.le fun x μ hlink => ?_
    have hcost := su3_cube_tree_gauge_link_cost_le hRL x₀ links hε.le hlinks hlink
    have hε₁ : ε ≤ 1 / (60 * (R + 1 : ℝ) ^ 2) := min_le_left _ _
    have hε₂ : ε ≤ r ^ 2 / (140 * (R + 1 : ℝ) ^ 2) := min_le_right _ _
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hR1_pos : (0 : ℝ) < (R + 1 : ℝ) ^ 2 := by positivity
    have hball : su3CubeTreeGaugeLinks x₀ R links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) := by
      have hRsq : (R : ℝ) ^ 2 < (R + 1 : ℝ) ^ 2 := by nlinarith
      calc su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)
          ≤ 9 * (R : ℝ) ^ 2 * ε := hcost
        _ ≤ 9 * (R : ℝ) ^ 2 * (1 / (60 * (R + 1 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hε₁ (by positivity)
        _ < 9 * (R + 1 : ℝ) ^ 2 * (1 / (60 * (R + 1 : ℝ) ^ 2)) := by
            have hinv : (0 : ℝ) < 1 / (60 * (R + 1 : ℝ) ^ 2) := by positivity
            nlinarith
        _ = 9 / 60 := by field_simp
        _ < 1 / 6 := by norm_num
    have hlog := (su3_logCoords_op_norm_bounds_of_ball hball).2
    have hcost_r : 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ) ≤ 54 * (r ^ 2 / 140) := by
      have hRsq : (R : ℝ) ^ 2 ≤ (R + 1 : ℝ) ^ 2 := by nlinarith
      calc 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)
          ≤ 6 * (9 * (R : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_left hcost (by norm_num)
        _ ≤ 6 * (9 * (R + 1 : ℝ) ^ 2 * (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2))) := by
            gcongr
        _ = 54 * (r ^ 2 / 140) := by field_simp; ring
    have hpi_bound : (Real.pi / 2) ^ 2 * (54 / 140 : ℝ) ≤ 1 := by
      have hpi := Real.pi_lt_d2
      have hpi0 := Real.pi_pos
      nlinarith
    have hsq_r : ((Real.pi / 2) * Real.sqrt (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ))) ^ 2 ≤ r ^ 2 := by
      have hcost_nn : 0 ≤ 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ) := by
        linarith only [(su3_class_cost_bounds (su3CubeTreeGaugeLinks x₀ R links x μ)).1]
      calc ((Real.pi / 2) * Real.sqrt (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ))) ^ 2
          = (Real.pi / 2) ^ 2 * 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ) := by
            rw [mul_pow, Real.sq_sqrt hcost_nn]; ring
        _ ≤ (Real.pi / 2) ^ 2 * (54 * (r ^ 2 / 140)) := by
            have hpi_sq_nn : 0 ≤ (Real.pi / 2) ^ 2 := by positivity
            calc (Real.pi / 2) ^ 2 * 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)
                = (Real.pi / 2) ^ 2 * (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)) := by ring
              _ ≤ (Real.pi / 2) ^ 2 * (54 * (r ^ 2 / 140)) := mul_le_mul_of_nonneg_left hcost_r hpi_sq_nn
        _ = ((Real.pi / 2) ^ 2 * (54 / 140)) * r ^ 2 := by ring
        _ ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right hpi_bound (by positivity)
        _ = r ^ 2 := one_mul _
    have hlog_r :
        ‖su3ToOp (su3HermMatrix (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)))‖ ≤ r := by
      have hlin : (Real.pi / 2) * Real.sqrt (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)) ≤ r :=
        (le_of_sq_le_sq hsq_r hr.le)
      exact hlog.trans hlin
    exact ⟨hball, hlog_r⟩
  exact hdom.trans (measureReal_mono hsub (measure_ne_top μ _))

end FiniteCubeQuadraticAction

section UnnormalizedActivityComparison

/-- Exact identification of the finite-cube product of `su3WilsonModel.plaquetteActivity` with
`Real.exp (-(su3CubeAction L x₀ R links β))`. -/
theorem su3_cube_plaquetteActivity_prod_eq
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) :
    (∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) =
      Real.exp (-(su3CubeAction L x₀ R links β)) := by
  unfold CompactGroupWilsonModel.plaquetteActivity CompactGroupWilsonModel.plaquetteObservable
    su3CubeAction
  rw [← Real.exp_sum]
  congr 1
  change (∑ p ∈ su3CubePlaquetteSet L x₀ R,
      -(β * su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))) = _
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]

private lemma chain_abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have helper : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ y - x := by
    intro x y hx hxy
    have hdiff_nn : 0 ≤ Real.exp (-x) - Real.exp (-y) := by
      have hle : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith only [hxy])
      linarith only [hle]
    rw [abs_of_nonneg hdiff_nn]
    have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have h1 : 1 - Real.exp (-(y - x)) ≤ y - x := by
      linarith only [Real.add_one_le_exp (-(y - x))]
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx])
    have h1_nn : 0 ≤ 1 - Real.exp (-(y - x)) := by
      have hle : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hxy])
      linarith only [hle]
    rw [hfac]
    calc Real.exp (-x) * (1 - Real.exp (-(y - x)))
        ≤ 1 * (y - x) := mul_le_mul hexp_le h1 h1_nn (by norm_num)
      _ = y - x := one_mul _
  rcases le_total a b with hab | hba
  · simpa [abs_of_nonpos (sub_nonpos.mpr hab)] using helper a b ha hab
  · simpa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)] using helper b a hb hba

/-- **Item 5 (Unnormalized finite-cube `plaquetteActivity` comparison, `1 - δ` probability bound at `r = π / 3`):**
under `su3CubeLocalizationBeta R δ ≤ β`, the unnormalized finite-cube product of `su3WilsonModel.plaquetteActivity`
tracks `Real.exp (-(su3CubeQuadAction L x₀ R links β))` within the explicit cubic Taylor remainder
with `su3FiniteWilsonProbability` at least `1 - δ`. -/
theorem su3_even_L_cube_activity_prod_sub_quad_prob
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3CubeLocalizationBeta R δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_peierls_crossover_beta_ge_one (1 / (60 * (R + 1 : ℝ) ^ 2)),
            su3_cube_localization_beta_ge_crossover R δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          {links |
            |(∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) -
                Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
              6 * (R + 1 : ℝ) ^ 4 * β *
                (su3FourFactorProdConst (Real.pi / 3) * (Real.pi / 3) ^ 3)})) := by
  have hβ0 : 0 ≤ β := by
    linarith [su3_peierls_crossover_beta_ge_one (1 / (60 * (R + 1 : ℝ) ^ 2)),
      su3_cube_localization_beta_ge_crossover R δ]
  have hact := su3_even_L_cube_action_sub_quad_action_prob L hEven hRL x₀ hδ hβ
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one (1 / (60 * (R + 1 : ℝ) ^ 2)),
        su3_cube_localization_beta_ge_crossover R δ]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      {links |
        |su3CubeAction L x₀ R links β - su3CubeQuadAction L x₀ R links β| ≤
          6 * (R + 1 : ℝ) ^ 4 * β *
            (su3FourFactorProdConst (Real.pi / 3) * (Real.pi / 3) ^ 3)} ⊆
      {links |
        |(∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) -
            Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
          6 * (R + 1 : ℝ) ^ 4 * β *
            (su3FourFactorProdConst (Real.pi / 3) * (Real.pi / 3) ^ 3)} := by
    intro links hlinks
    dsimp only [Set.mem_setOf_eq] at hlinks ⊢
    rw [su3_cube_plaquetteActivity_prod_eq]
    have hexp := chain_abs_exp_neg_sub_exp_neg_le
      (su3CubeAction_nonneg L x₀ R links hβ0)
      (su3CubeQuadAction_nonneg L x₀ R links hβ0)
    exact hexp.trans hlinks
  exact hact.trans (measureReal_mono hsub (measure_ne_top μ _))

end UnnormalizedActivityComparison

section LocalizationScalingMismatch

/-- **Explicit `r ^ (-130)` scaling mismatch of `su3CubeTaylorBeta`:**
for every `0 < r ≤ 1`, `R : ℕ`, and `δ : ℝ`, `su3CubeTaylorBeta R r δ` is bounded below by
`C(R) / r ^ 130` (coming from `su3PeierlsCrossoverBeta ε ~ ε ^ (-65)` at `ε ≤ r ^ 2 / (140 * (R + 1) ^ 2)`).
Consequently, the current Peierls localization threshold cannot establish Gaussian-scale
`r ~ β ^ (-1/2) * sqrt(log β)` at large `β`. -/
theorem su3_cube_taylor_beta_r_pow_neg_130_le
    (R : ℕ) {r δ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ((Nat.factorial 65 : ℝ) * 24 ^ 65 *
        (2 * (257 : ℝ) ^ 2 * (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64) *
        (140 * (R + 1 : ℝ) ^ 2) ^ 65) / r ^ 130 ≤
      su3CubeTaylorBeta R r δ := by
  let ε : ℝ := min (1 / (60 * (R + 1 : ℝ) ^ 2)) (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ r ^ 2 / (140 * (R + 1 : ℝ) ^ 2) := min_le_right _ _
  have hε_pow : ε ^ 65 ≤ (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2)) ^ 65 :=
    pow_le_pow_left₀ hε_pos.le hε_le 65
  have hA_nn : 0 ≤ (Nat.factorial 65 : ℝ) * 24 ^ 65 *
      (2 * (257 : ℝ) ^ 2 * (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64) := by
    have := su3_haar_ball_lower_coeff_pos
    positivity
  have hcross :
      (Nat.factorial 65 : ℝ) * 24 ^ 65 *
          (2 * (257 : ℝ) ^ 2 * (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64) /
          (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2)) ^ 65 ≤
        su3PeierlsCrossoverBeta ε := by
    refine le_trans (div_le_div_of_nonneg_left hA_nn (pow_pos hε_pos 65) hε_pow) ?_
    exact le_max_right 1 _
  have h_eq :
      ((Nat.factorial 65 : ℝ) * 24 ^ 65 *
          (2 * (257 : ℝ) ^ 2 * (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64) *
          (140 * (R + 1 : ℝ) ^ 2) ^ 65) / r ^ 130 =
        (Nat.factorial 65 : ℝ) * 24 ^ 65 *
          (2 * (257 : ℝ) ^ 2 * (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64) /
          (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2)) ^ 65 := by
    have hR1 : (140 * (R + 1 : ℝ) ^ 2) ≠ 0 := by positivity
    have hr_ne : r ≠ 0 := hr0.ne'
    field_simp
  have _ := hr1
  rw [h_eq]
  exact hcross.trans (su3_cube_taylor_beta_ge_crossover R r δ)

end LocalizationScalingMismatch

section GaussianScaleCubeLocalization

/-- Gaussian-scale single-plaquette threshold `ε_G(β) = 264 * Real.log β / β`, chosen so that
`su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε_G(β) / 4)) = ((1 / su3HaarBallLowerCoeff) ^ 16 * exp 64 * 6^64) / β^2`. -/
noncomputable def su3GaussianScaleEpsilon (β : ℝ) : ℝ :=
  264 * Real.log β / β

/-- Matching Gaussian-scale operator-norm radius `r_G(R, β) = (R + 1) * sqrt (36960 * Real.log β / β)`
so that `su3GaussianScaleEpsilon β = r_G(R, β) ^ 2 / (140 * (R + 1) ^ 2)`. -/
noncomputable def su3GaussianScaleRadius (R : ℕ) (β : ℝ) : ℝ :=
  (R + 1 : ℝ) * Real.sqrt (36960 * Real.log β / β)

/-- Uniform constant multiplying `(R + 1) ^ 4 / β ^ 2` in the single-plaquette chessboard union bound
on the `[0..R]^4` cube. -/
noncomputable def su3GaussianEntropyConst : ℝ :=
  6 * ((1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 : ℝ) ^ 64)

/-- Polynomial-in-`(R + 1, δ⁻¹/²)` coupling threshold for Gaussian-scale finite-cube localization via
`su3_wilson_even_L_single_plaquette_exponential_suppression` (bypassing the degree-65 `r ^ (-130)`
Peierls Taylor truncation in `su3CubeTaylorBeta`). -/
noncomputable def su3GaussianCubeBeta (R : ℕ) (δ : ℝ) : ℝ :=
  max 2 (max ((73920 * (R + 1 : ℝ) ^ 2) ^ 2)
    (Real.sqrt (su3GaussianEntropyConst * (R + 1 : ℝ) ^ 4 / δ)))

lemma su3_gaussian_cube_beta_ge_two (R : ℕ) (δ : ℝ) :
    2 ≤ su3GaussianCubeBeta R δ :=
  le_max_left _ _

lemma su3_gaussian_cube_beta_ge_one (R : ℕ) (δ : ℝ) :
    1 ≤ su3GaussianCubeBeta R δ :=
  le_trans (by norm_num) (su3_gaussian_cube_beta_ge_two R δ)

lemma su3_gaussian_scale_epsilon_pos {β : ℝ} (hβ2 : 2 ≤ β) :
    0 < su3GaussianScaleEpsilon β := by
  have hlog : 0 < Real.log β := Real.log_pos (by linarith)
  have hβ0 : 0 < β := by linarith
  dsimp [su3GaussianScaleEpsilon]
  positivity

lemma su3_gaussian_scale_radius_pos (R : ℕ) {β : ℝ} (hβ2 : 2 ≤ β) :
    0 < su3GaussianScaleRadius R β := by
  have hlog : 0 < Real.log β := Real.log_pos (by linarith)
  have hβ0 : 0 < β := by linarith
  dsimp [su3GaussianScaleRadius]
  positivity

lemma su3_log_div_self_le_two_div_sqrt {β : ℝ} (hβ : 0 < β) :
    Real.log β / β ≤ 2 / Real.sqrt β := by
  let s : ℝ := Real.sqrt β
  have hs0 : 0 < s := Real.sqrt_pos.mpr hβ
  have hs2 : s ^ 2 = β := Real.sq_sqrt hβ.le
  have hlog : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  calc
    Real.log β / β = Real.log (s ^ 2) / s ^ 2 := by rw [hs2]
    _ = (2 * Real.log s) / (s * s) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (2 * s) / (s * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 2 / s := by field_simp

private lemma su3_gaussian_arg_le_inv_sq {R : ℕ} {δ β : ℝ}
    (hβ : su3GaussianCubeBeta R δ ≤ β) :
    36960 * Real.log β / β ≤ 1 / (R + 1 : ℝ) ^ 2 := by
  have hβ2 : 2 ≤ β := (su3_gaussian_cube_beta_ge_two R δ).trans hβ
  have hβ0 : 0 < β := by linarith
  have hsq_le : (73920 * (R + 1 : ℝ) ^ 2) ^ 2 ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hs_ge : 73920 * (R + 1 : ℝ) ^ 2 ≤ Real.sqrt β :=
    Real.le_sqrt_of_sq_le hsq_le
  have hlog_div : Real.log β / β ≤ 2 / Real.sqrt β := su3_log_div_self_le_two_div_sqrt hβ0
  have hR1 : (0 : ℝ) < (R + 1 : ℝ) ^ 2 := by positivity
  have hs0 : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  calc
    36960 * Real.log β / β = 36960 * (Real.log β / β) := by ring
    _ ≤ 36960 * (2 / Real.sqrt β) := mul_le_mul_of_nonneg_left hlog_div (by norm_num)
    _ = 73920 / Real.sqrt β := by ring
    _ ≤ 73920 / (73920 * (R + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_ge
    _ = 1 / (R + 1 : ℝ) ^ 2 := by field_simp

lemma su3_gaussian_scale_radius_le_one {R : ℕ} {δ β : ℝ}
    (hβ : su3GaussianCubeBeta R δ ≤ β) :
    su3GaussianScaleRadius R β ≤ 1 := by
  have harg := su3_gaussian_arg_le_inv_sq hβ
  have hR1 : (0 : ℝ) ≤ R + 1 := by positivity
  have hsqrt : Real.sqrt (36960 * Real.log β / β) ≤ 1 / (R + 1 : ℝ) := by
    calc
      Real.sqrt (36960 * Real.log β / β)
          ≤ Real.sqrt (1 / (R + 1 : ℝ) ^ 2) := Real.sqrt_le_sqrt harg
      _ = 1 / (R + 1 : ℝ) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hR1]
  calc
    su3GaussianScaleRadius R β = (R + 1 : ℝ) * Real.sqrt (36960 * Real.log β / β) := rfl
    _ ≤ (R + 1 : ℝ) * (1 / (R + 1 : ℝ)) := mul_le_mul_of_nonneg_left hsqrt hR1
    _ = 1 := by field_simp

lemma su3_gaussian_scale_epsilon_le_sq_div {R : ℕ} {δ β : ℝ}
    (hβ : su3GaussianCubeBeta R δ ≤ β) :
    su3GaussianScaleEpsilon β ≤ 1 / (60 * (R + 1 : ℝ) ^ 2) := by
  have harg := su3_gaussian_arg_le_inv_sq hβ
  have hR1 : (0 : ℝ) < (R + 1 : ℝ) ^ 2 := by positivity
  calc
    su3GaussianScaleEpsilon β = (36960 * Real.log β / β) / 140 := by
        dsimp [su3GaussianScaleEpsilon]; ring
    _ ≤ (1 / (R + 1 : ℝ) ^ 2) / 140 := div_le_div_of_nonneg_right harg (by norm_num)
    _ = 1 / (140 * (R + 1 : ℝ) ^ 2) := by field_simp
    _ ≤ 1 / (60 * (R + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

lemma su3_gaussian_scale_epsilon_eq_radius_sq (R : ℕ) {β : ℝ} (hβ2 : 2 ≤ β) :
    su3GaussianScaleEpsilon β =
      su3GaussianScaleRadius R β ^ 2 / (140 * (R + 1 : ℝ) ^ 2) := by
  have hlog : 0 ≤ Real.log β := (Real.log_pos (by linarith)).le
  have hβ0 : 0 ≤ β := by linarith
  have harg_nn : 0 ≤ 36960 * Real.log β / β := by positivity
  have hR1 : (R + 1 : ℝ) ≠ 0 := by positivity
  dsimp [su3GaussianScaleEpsilon, su3GaussianScaleRadius]
  rw [mul_pow, Real.sq_sqrt harg_nn]
  field_simp
  ring

private lemma su3_gaussian_weak_coupling_tail_eq {β : ℝ} (hβ2 : 2 ≤ β) :
    su3WeakCouplingEntropyCoeff β * Real.exp (-(β * su3GaussianScaleEpsilon β / 4)) =
      ((1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 : ℝ) ^ 64) / β ^ 2 := by
  have hβ0 : 0 < β := by linarith
  have hβne : β ≠ 0 := hβ0.ne'
  have harg : -(β * su3GaussianScaleEpsilon β / 4) = (-Real.log β) * ((66 : ℕ) : ℝ) := by
    dsimp [su3GaussianScaleEpsilon]
    field_simp
    ring
  have hexp_eq : Real.exp (-(β * su3GaussianScaleEpsilon β / 4)) = (β⁻¹) ^ 66 := by
    rw [harg, Real.exp_mul, Real.exp_neg, Real.exp_log hβ0, Real.rpow_natCast]
  rw [hexp_eq, su3WeakCouplingEntropyCoeff]
  rw [mul_pow]
  field_simp

/-- **Gaussian-scale `[0..R]^4` cube small-field dominance from chessboard single-plaquette suppression:**
directly consumes `su3_wilson_even_L_single_plaquette_exponential_suppression` at `ε_G(β) = 264 * log β / β`
under the polynomial threshold `su3GaussianCubeBeta R δ ≤ β`, without any `r ^ (-130)` Peierls truncation. -/
theorem su3_even_L_cube_small_field_gaussian_prob
    (L : ℕ) [NeZero L] (hEven : Even L) (R : ℕ)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta R δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_gaussian_cube_beta_ge_one R δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          (su3LocalSmallFieldEvent L (su3GaussianScaleEpsilon β) (su3CubePlaquetteSet L x₀ R)))) := by
  have hβ2 : 2 ≤ β := (su3_gaussian_cube_beta_ge_two R δ).trans hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  let ε : ℝ := su3GaussianScaleEpsilon β
  have hε : 0 < ε := su3_gaussian_scale_epsilon_pos hβ2
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β hβ0.le :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hcompl_le :
      μ.real (su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R))ᶜ ≤
        ∑ p ∈ su3CubePlaquetteSet L x₀ R, μ.real (su3PlaquetteDefectEvent L ε p) := by
    rw [su3LocalSmallFieldEvent_compl_eq_biUnion]
    exact measureReal_biUnion_finset_le (su3CubePlaquetteSet L x₀ R) (su3PlaquetteDefectEvent L ε)
  have hterm : ∀ p ∈ su3CubePlaquetteSet L x₀ R,
      μ.real (su3PlaquetteDefectEvent L ε p) ≤
        ((1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 : ℝ) ^ 64) / β ^ 2 := by
    intro p hp
    have hp4 := su3CubePlaquetteSet_subset L x₀ R hp
    have hsup := su3_wilson_even_L_single_plaquette_exponential_suppression L hEven β hβ1 hε hp4
    exact hsup.trans_eq (su3_gaussian_weak_coupling_tail_eq hβ2)
  have htail_nn : 0 ≤ ((1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 : ℝ) ^ 64) / β ^ 2 := by
    have := su3_haar_ball_lower_coeff_pos
    positivity
  have hbad_le :
      μ.real (su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R))ᶜ ≤
        su3GaussianEntropyConst * (R + 1 : ℝ) ^ 4 / β ^ 2 := by
    calc
      μ.real (su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R))ᶜ
          ≤ ∑ _p ∈ su3CubePlaquetteSet L x₀ R,
              (((1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 : ℝ) ^ 64) / β ^ 2) :=
            hcompl_le.trans (Finset.sum_le_sum hterm)
      _ = ((su3CubePlaquetteSet L x₀ R).card : ℝ) *
            (((1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 : ℝ) ^ 64) / β ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * (R + 1 : ℝ) ^ 4) *
            (((1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 : ℝ) ^ 64) / β ^ 2) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast su3CubePlaquetteSet_card_le L x₀ R) htail_nn
      _ = su3GaussianEntropyConst * (R + 1 : ℝ) ^ 4 / β ^ 2 := by
          dsimp [su3GaussianEntropyConst]; ring
  have hsqrt_le : Real.sqrt (su3GaussianEntropyConst * (R + 1 : ℝ) ^ 4 / δ) ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hEnt_nn : 0 ≤ su3GaussianEntropyConst := by
    have := su3_haar_ball_lower_coeff_pos
    dsimp [su3GaussianEntropyConst]
    positivity
  have hdiv_le_sq : su3GaussianEntropyConst * (R + 1 : ℝ) ^ 4 / δ ≤ β ^ 2 := by
    calc
      su3GaussianEntropyConst * (R + 1 : ℝ) ^ 4 / δ
          = (Real.sqrt (su3GaussianEntropyConst * (R + 1 : ℝ) ^ 4 / δ)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
      _ ≤ β ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hdelta_le : su3GaussianEntropyConst * (R + 1 : ℝ) ^ 4 / β ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hdiv_le_sq hδ.le
    rw [div_mul_cancel₀ _ hδ.ne'] at h1
    linarith [h1]
  have huniv : μ.real (Set.univ : Set (FourDimensionalGroupLinks SU3Matrix L)) = 1 := by
    simp [Measure.real_def]
  have hle_univ : μ.real (Set.univ : Set (FourDimensionalGroupLinks SU3Matrix L)) ≤
      μ.real (su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R)) +
        μ.real (su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R))ᶜ := by
    rw [← Set.union_compl_self (su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R))]
    exact measureReal_union_le _ _
  linarith

lemma su3_fourFactorProdConst_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    su3FourFactorProdConst r₁ ≤ su3FourFactorProdConst r₂ := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans h
  unfold su3FourFactorProdConst
  have hexp : 2 * Real.exp r₁ ^ 4 / 3 ≤ 2 * Real.exp r₂ ^ 4 / 3 := by
    have : Real.exp r₁ ^ 4 ≤ Real.exp r₂ ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos r₁).le (Real.exp_le_exp.mpr h) 4
    linarith
  have ht2 : (1 + r₁ / 4) * (1 + r₁ + r₁ ^ 2 / 2) ^ 2 ≤
      (1 + r₂ / 4) * (1 + r₂ + r₂ ^ 2 / 2) ^ 2 := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [pow_le_pow_left₀ hr₁ h 2]) 2
  have ht3 : (1 + 2 * r₁ + 2 * r₁ ^ 2) * (1 + r₁ / 4) ≤
      (1 + 2 * r₂ + 2 * r₂ ^ 2) * (1 + r₂ / 4) := by
    exact mul_le_mul (by nlinarith [pow_le_pow_left₀ hr₁ h 2]) (by linarith)
      (by positivity) (by positivity)
  linarith

/-- **Gaussian-scale unnormalized finite-cube `plaquetteActivity` comparison (`1 - δ` probability):**
at the physical Gaussian scale `r_G(R, β) = (R + 1) * sqrt (36960 * Real.log β / β)` under the
polynomial-in-`(R + 1, δ⁻¹/²)` threshold `su3GaussianCubeBeta R δ ≤ β`, simultaneously gives
(a) `U x μ ∈ su3ClassCostBall (1 / 6)` and `‖su3ToOp (su3HermMatrix (su3LogCoords (U x μ)))‖ ≤ r_G(R, β)`
for all internal cube links in maximal-tree gauge, and
(b) `|(∏ p, plaquetteActivity) - exp(-su3CubeQuadAction)| ≤ 6 * (R + 1)^4 * β * C_prod(r_G) * r_G^3`. -/
theorem su3_even_L_cube_activity_prod_sub_quad_prob_gaussian_scale
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta R δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_gaussian_cube_beta_ge_one R δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          {links |
            (∀ x μ, IsCubeLink x₀ R x μ →
              su3CubeTreeGaugeLinks x₀ R links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
              ‖su3ToOp (su3HermMatrix (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)))‖ ≤
                su3GaussianScaleRadius R β) ∧
            |(∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) -
                Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
              6 * (R + 1 : ℝ) ^ 4 * β *
                (su3FourFactorProdConst (su3GaussianScaleRadius R β) *
                  (su3GaussianScaleRadius R β) ^ 3)})) := by
  have hβ2 : 2 ≤ β := (su3_gaussian_cube_beta_ge_two R δ).trans hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 ≤ β := by linarith
  let ε : ℝ := su3GaussianScaleEpsilon β
  let r : ℝ := su3GaussianScaleRadius R β
  have hr : 0 < r := su3_gaussian_scale_radius_pos R hβ2
  have hε_pos : 0 < ε := su3_gaussian_scale_epsilon_pos hβ2
  have hε₁ : ε ≤ 1 / (60 * (R + 1 : ℝ) ^ 2) := su3_gaussian_scale_epsilon_le_sq_div hβ
  have hε₂ : ε = r ^ 2 / (140 * (R + 1 : ℝ) ^ 2) := su3_gaussian_scale_epsilon_eq_radius_sq R hβ2
  have hdom := su3_even_L_cube_small_field_gaussian_prob L hEven R x₀ hδ hβ
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β hβ0 :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R) ⊆
        {links |
          (∀ x μ, IsCubeLink x₀ R x μ →
            su3CubeTreeGaugeLinks x₀ R links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
            ‖su3ToOp (su3HermMatrix (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)))‖ ≤ r) ∧
          |(∏ p ∈ su3CubePlaquetteSet L x₀ R, su3WilsonModel.plaquetteActivity L β p links) -
              Real.exp (-(su3CubeQuadAction L x₀ R links β))| ≤
            6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst r * r ^ 3)} := by
    intro links hlinks
    have hlinks_bnd : ∀ x μ, IsCubeLink x₀ R x μ →
        su3CubeTreeGaugeLinks x₀ R links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
        ‖su3ToOp (su3HermMatrix (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)))‖ ≤ r := by
      intro x μ hlink
      have hcost := su3_cube_tree_gauge_link_cost_le hRL x₀ links hε_pos.le hlinks hlink
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have hR1_pos : (0 : ℝ) < (R + 1 : ℝ) ^ 2 := by positivity
      have hball : su3CubeTreeGaugeLinks x₀ R links x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) := by
        have hRsq : (R : ℝ) ^ 2 < (R + 1 : ℝ) ^ 2 := by nlinarith
        calc
          su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)
              ≤ 9 * (R : ℝ) ^ 2 * ε := hcost
          _ ≤ 9 * (R : ℝ) ^ 2 * (1 / (60 * (R + 1 : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hε₁ (by positivity)
          _ < 9 * (R + 1 : ℝ) ^ 2 * (1 / (60 * (R + 1 : ℝ) ^ 2)) := by
              have hinv : (0 : ℝ) < 1 / (60 * (R + 1 : ℝ) ^ 2) := by positivity
              nlinarith
          _ = 9 / 60 := by field_simp
          _ < 1 / 6 := by norm_num
      have hlog := (su3_logCoords_op_norm_bounds_of_ball hball).2
      have hcost_r : 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ) ≤ 54 * (r ^ 2 / 140) := by
        have hRsq : (R : ℝ) ^ 2 ≤ (R + 1 : ℝ) ^ 2 := by nlinarith
        calc
          6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)
              ≤ 6 * (9 * (R : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_left hcost (by norm_num)
          _ = 6 * (9 * (R : ℝ) ^ 2 * (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2))) := by rw [hε₂]
          _ ≤ 6 * (9 * (R + 1 : ℝ) ^ 2 * (r ^ 2 / (140 * (R + 1 : ℝ) ^ 2))) := by gcongr
          _ = 54 * (r ^ 2 / 140) := by field_simp; ring
      have hpi_bound : (Real.pi / 2) ^ 2 * (54 / 140 : ℝ) ≤ 1 := by
        have hpi := Real.pi_lt_d2
        have hpi0 := Real.pi_pos
        nlinarith
      have hsq_r : ((Real.pi / 2) * Real.sqrt (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ))) ^ 2 ≤ r ^ 2 := by
        have hcost_nn : 0 ≤ 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ) := by
          linarith only [(su3_class_cost_bounds (su3CubeTreeGaugeLinks x₀ R links x μ)).1]
        calc
          ((Real.pi / 2) * Real.sqrt (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ))) ^ 2
              = (Real.pi / 2) ^ 2 * 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ) := by
                rw [mul_pow, Real.sq_sqrt hcost_nn]; ring
          _ ≤ (Real.pi / 2) ^ 2 * (54 * (r ^ 2 / 140)) := by
                have hpi_sq_nn : 0 ≤ (Real.pi / 2) ^ 2 := by positivity
                calc
                  (Real.pi / 2) ^ 2 * 6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)
                      = (Real.pi / 2) ^ 2 * (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ R links x μ)) := by ring
                  _ ≤ (Real.pi / 2) ^ 2 * (54 * (r ^ 2 / 140)) := mul_le_mul_of_nonneg_left hcost_r hpi_sq_nn
          _ = ((Real.pi / 2) ^ 2 * (54 / 140)) * r ^ 2 := by ring
          _ ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right hpi_bound (by positivity)
          _ = r ^ 2 := one_mul _
      have hlog_r :
          ‖su3ToOp (su3HermMatrix (su3LogCoords (su3CubeTreeGaugeLinks x₀ R links x μ)))‖ ≤ r :=
        hlog.trans (le_of_sq_le_sq hsq_r hr.le)
      exact ⟨hball, hlog_r⟩
    refine ⟨hlinks_bnd, ?_⟩
    rw [su3_cube_plaquetteActivity_prod_eq]
    have hexp := chain_abs_exp_neg_sub_exp_neg_le
      (su3CubeAction_nonneg L x₀ R links hβ0)
      (su3CubeQuadAction_nonneg L x₀ R links hβ0)
    have hact := su3_cube_action_sub_quad_action_le_of_bounds x₀ links hβ0 hr.le hlinks_bnd
    exact hexp.trans hact
  exact hdom.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- Explicit `O((R + 1)^7 * (log β)^(3/2) * β^(-1/2))` identity for the Gaussian-scale cubic
Taylor remainder coefficient. -/
theorem su3_gaussian_scale_remainder_le
    {R : ℕ} {δ β : ℝ} (hβ : su3GaussianCubeBeta R δ ≤ β) :
    6 * (R + 1 : ℝ) ^ 4 * β *
        (su3FourFactorProdConst (su3GaussianScaleRadius R β) *
          (su3GaussianScaleRadius R β) ^ 3) ≤
      6 * su3FourFactorProdConst 1 * 36960 * Real.sqrt 36960 * (R + 1 : ℝ) ^ 7 *
        (Real.log β * Real.sqrt (Real.log β / β)) := by
  have hβ2 : 2 ≤ β := (su3_gaussian_cube_beta_ge_two R δ).trans hβ
  have hβ0 : 0 < β := by linarith
  have hlog0 : 0 ≤ Real.log β := (Real.log_pos (by linarith)).le
  have hr0 : 0 ≤ su3GaussianScaleRadius R β := (su3_gaussian_scale_radius_pos R hβ2).le
  have hr1 : su3GaussianScaleRadius R β ≤ 1 := su3_gaussian_scale_radius_le_one hβ
  have hC : su3FourFactorProdConst (su3GaussianScaleRadius R β) ≤ su3FourFactorProdConst 1 :=
    su3_fourFactorProdConst_mono hr0 hr1
  have hr_cubed :
      (su3GaussianScaleRadius R β) ^ 3 =
        (R + 1 : ℝ) ^ 3 * (36960 * (Real.log β / β)) *
          (Real.sqrt 36960 * Real.sqrt (Real.log β / β)) := by
    have hsq : Real.sqrt (36960 * Real.log β / β) ^ 2 = 36960 * Real.log β / β :=
      Real.sq_sqrt (by positivity)
    have hsqrt_mul :
        Real.sqrt (36960 * Real.log β / β) = Real.sqrt 36960 * Real.sqrt (Real.log β / β) := by
      rw [show 36960 * Real.log β / β = 36960 * (Real.log β / β) by ring,
        Real.sqrt_mul (by norm_num)]
    calc
      (su3GaussianScaleRadius R β) ^ 3
          = (R + 1 : ℝ) ^ 3 * (Real.sqrt (36960 * Real.log β / β) ^ 2 *
              Real.sqrt (36960 * Real.log β / β)) := by
            dsimp [su3GaussianScaleRadius]; ring
      _ = (R + 1 : ℝ) ^ 3 * (36960 * (Real.log β / β)) *
            (Real.sqrt 36960 * Real.sqrt (Real.log β / β)) := by
            rw [hsq, hsqrt_mul]; ring
  have h_eq :
      6 * (R + 1 : ℝ) ^ 4 * β * (su3FourFactorProdConst 1 * (su3GaussianScaleRadius R β) ^ 3) =
        6 * su3FourFactorProdConst 1 * 36960 * Real.sqrt 36960 * (R + 1 : ℝ) ^ 7 *
          (Real.log β * Real.sqrt (Real.log β / β)) := by
    rw [hr_cubed]
    have hβne : β ≠ 0 := hβ0.ne'
    field_simp
  calc
    6 * (R + 1 : ℝ) ^ 4 * β *
        (su3FourFactorProdConst (su3GaussianScaleRadius R β) * (su3GaussianScaleRadius R β) ^ 3)
        ≤ 6 * (R + 1 : ℝ) ^ 4 * β *
            (su3FourFactorProdConst 1 * (su3GaussianScaleRadius R β) ^ 3) := by
          gcongr
    _ = 6 * su3FourFactorProdConst 1 * 36960 * Real.sqrt 36960 * (R + 1 : ℝ) ^ 7 *
          (Real.log β * Real.sqrt (Real.log β / β)) := h_eq

end GaussianScaleCubeLocalization

section MaximalTreeGaugeFactorization

/-- Non-tree link indices for the canonical spanning tree of `[0..R]^4` at `x₀`. -/
def SU3CubeNonTreeIndex (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) : Type :=
  {e : FourDimensionalLinkIndex L // ¬ IsCubeTreeEdge x₀ R e.1 e.2}

/-- Tree link indices for the canonical spanning tree of `[0..R]^4` at `x₀`. -/
def SU3CubeTreeIndex (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) : Type :=
  {e : FourDimensionalLinkIndex L // IsCubeTreeEdge x₀ R e.1 e.2}

noncomputable instance instFintypeSU3CubeNonTreeIndex
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Fintype (SU3CubeNonTreeIndex L x₀ R) := by
  classical
  exact Subtype.fintype _

noncomputable instance instFintypeSU3CubeTreeIndex
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Fintype (SU3CubeTreeIndex L x₀ R) := by
  classical
  exact Subtype.fintype _

/-- Product normalized Haar measure on the non-tree link variables. -/
noncomputable def su3CubeNonTreeHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CubeNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

/-- Embed a non-tree link configuration into `FourDimensionalGroupLinks SU3Matrix L` by setting
all tree edges `IsCubeTreeEdge x₀ R` to `1`. -/
noncomputable def su3CubeTreeGaugeInsertOnes
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u : SU3CubeNonTreeIndex L x₀ R → SU3Matrix) :
    FourDimensionalGroupLinks SU3Matrix L :=
  fun x μ => by
    classical
    exact if h : IsCubeTreeEdge x₀ R x μ then 1 else u ⟨(x, μ), h⟩

private lemma chain_shift_cube4
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (i₀ i₁ i₂ i₃ : ℕ) (μ : Fin 4) :
    fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) μ =
      su3CubeSite x₀ (Function.update (cube4 i₀ i₁ i₂ i₃) μ (cube4 i₀ i₁ i₂ i₃ μ + 1)) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp [fourDimensionalShift, su3CubeSite, Nat.cast_add, add_assoc]
  · simp [fourDimensionalShift, su3CubeSite, hα]

private lemma su3_cube_tree_gauge_step_eq
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    {x : FourDimensionalTorusSite L} {μ : Fin 4} (hm : IsCubeTreeEdge x₀ R x μ) :
    su3CubeTreeGauge x₀ R links (fourDimensionalShift x μ) =
      su3CubeTreeGauge x₀ R links x * links x μ := by
  have hf := su3_cube_tree_gauge_fixes_tree hRL x₀ links hm
  have h1 : su3CubeTreeGauge x₀ R links x * links x μ *
      (su3CubeTreeGauge x₀ R links (fourDimensionalShift x μ))⁻¹ = 1 := hf
  calc su3CubeTreeGauge x₀ R links (fourDimensionalShift x μ)
      = 1 * su3CubeTreeGauge x₀ R links (fourDimensionalShift x μ) := (one_mul _).symm
    _ = (su3CubeTreeGauge x₀ R links x * links x μ *
          (su3CubeTreeGauge x₀ R links (fourDimensionalShift x μ))⁻¹) *
          su3CubeTreeGauge x₀ R links (fourDimensionalShift x μ) := by rw [h1]
    _ = su3CubeTreeGauge x₀ R links x * links x μ := by group

private lemma su3_cube_tree_gauge_insertOnes_measurable
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measurable (su3CubeTreeGaugeInsertOnes (L := L) x₀ R) := by
  classical
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  by_cases h : IsCubeTreeEdge x₀ R x μ
  · simp [su3CubeTreeGaugeInsertOnes, h]
  · simp only [su3CubeTreeGaugeInsertOnes, dif_neg h]
    exact measurable_pi_apply (⟨(x, μ), h⟩ : SU3CubeNonTreeIndex L x₀ R)

private lemma su3_cube_tree_gauge_depends_only_on_tree
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    {links links' : FourDimensionalGroupLinks SU3Matrix L}
    (htree : ∀ x μ, IsCubeTreeEdge x₀ R x μ → links x μ = links' x μ) :
    su3CubeTreeGauge x₀ R links = su3CubeTreeGauge x₀ R links' := by
  classical
  have hroot : su3CubeTreeGauge x₀ R links x₀ = su3CubeTreeGauge x₀ R links' x₀ := by
    rw [su3_cube_tree_gauge_at_root hRL x₀ links, su3_cube_tree_gauge_at_root hRL x₀ links']
  have hstep : ∀ (x : FourDimensionalTorusSite L) (μ : Fin 4),
      IsCubeTreeEdge x₀ R x μ →
      su3CubeTreeGauge x₀ R links x = su3CubeTreeGauge x₀ R links' x →
      su3CubeTreeGauge x₀ R links (fourDimensionalShift x μ) =
        su3CubeTreeGauge x₀ R links' (fourDimensionalShift x μ) := by
    intro x μ hm hgx
    rw [su3_cube_tree_gauge_step_eq hRL x₀ links hm,
      su3_cube_tree_gauge_step_eq hRL x₀ links' hm, hgx, htree x μ hm]
  have hcube4 : ∀ i₀ i₁ i₂ i₃ : ℕ, i₀ ≤ R → i₁ ≤ R → i₂ ≤ R → i₃ ≤ R →
      su3CubeTreeGauge x₀ R links (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) =
        su3CubeTreeGauge x₀ R links' (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) := by
    intro i₀ i₁ i₂ i₃ h0 h1 h2 h3
    have hi0 : su3CubeTreeGauge x₀ R links (su3CubeSite x₀ (cube4 i₀ 0 0 0)) =
        su3CubeTreeGauge x₀ R links' (su3CubeSite x₀ (cube4 i₀ 0 0 0)) := by
      induction i₀ with
      | zero =>
        have hz : su3CubeSite x₀ (cube4 0 0 0 0) = x₀ := by
          ext α; fin_cases α <;> simp [su3CubeSite, cube4]
        rw [hz]
        exact hroot
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 k 0 0 0)) 0 =
            su3CubeSite x₀ (cube4 (k + 1) 0 0 0) := by
          rw [chain_shift_cube4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 0 ⟨k, 0, 0, 0, by omega, Nat.zero_le R, Nat.zero_le R, Nat.zero_le R,
          Or.inl ⟨rfl, by omega, rfl, rfl, rfl⟩, rfl⟩ (ih (by omega))
    have hi1 : su3CubeTreeGauge x₀ R links (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) =
        su3CubeTreeGauge x₀ R links' (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) := by
      induction i₁ with
      | zero => exact hi0
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ k 0 0)) 1 =
            su3CubeSite x₀ (cube4 i₀ (k + 1) 0 0) := by
          rw [chain_shift_cube4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 1 ⟨i₀, k, 0, 0, h0, by omega, Nat.zero_le R, Nat.zero_le R,
          Or.inr (Or.inl ⟨rfl, by omega, rfl, rfl⟩), rfl⟩ (ih (by omega))
    have hi2 : su3CubeTreeGauge x₀ R links (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) =
        su3CubeTreeGauge x₀ R links' (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) := by
      induction i₂ with
      | zero => exact hi1
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ k 0)) 2 =
            su3CubeSite x₀ (cube4 i₀ i₁ (k + 1) 0) := by
          rw [chain_shift_cube4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 2 ⟨i₀, i₁, k, 0, h0, h1, by omega, Nat.zero_le R,
          Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)), rfl⟩ (ih (by omega))
    induction i₃ with
    | zero => exact hi2
    | succ k ih =>
      have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ k)) 3 =
          su3CubeSite x₀ (cube4 i₀ i₁ i₂ (k + 1)) := by
        rw [chain_shift_cube4]; congr 1; ext α; fin_cases α <;> rfl
      rw [← hsh]
      exact hstep _ 3 ⟨i₀, i₁, i₂, k, h0, h1, h2, by omega,
        Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)), rfl⟩ (ih (by omega))
  funext y
  by_cases hy : ∃ c : Fin 4 → Fin (R + 1), su3CubeSite x₀ (fun α => (c α).val) = y
  · rcases hy with ⟨c, rfl⟩
    have hsite : su3CubeSite x₀ (fun α => (c α).val) =
        su3CubeSite x₀ (cube4 (c 0).val (c 1).val (c 2).val (c 3).val) := by
      ext α; fin_cases α <;> rfl
    rw [hsite]
    exact hcube4 (c 0).val (c 1).val (c 2).val (c 3).val
      (Nat.lt_succ_iff.mp (c 0).isLt) (Nat.lt_succ_iff.mp (c 1).isLt)
      (Nat.lt_succ_iff.mp (c 2).isLt) (Nat.lt_succ_iff.mp (c 3).isLt)
  · simp [su3CubeTreeGauge, hy]

private lemma su3_native_haar_isMulRightInvariant :
    Measure.IsMulRightInvariant (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix) := by
  let μ : Measure SU3Matrix := (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  haveI : Measure.IsMulLeftInvariant μ := ⟨fun g => compact_group_native_haar_left_invariant SU3Matrix g⟩
  refine ⟨fun b => ?_⟩
  let ν : Measure SU3Matrix := Measure.map (fun x => x * b) μ
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (continuous_mul_right b).measurable.aemeasurable
  haveI : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun a => ?_⟩
    dsimp [ν]
    rw [Measure.map_map (continuous_mul_left a).measurable (continuous_mul_right b).measurable]
    have hcomp : (fun x => a * x) ∘ (fun x => x * b) = (fun x => x * b) ∘ (fun x => a * x) := by
      funext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map (continuous_mul_right b).measurable (continuous_mul_left a).measurable,
      MeasureTheory.map_mul_left_eq_self μ a]
  exact compact_group_left_invariant_probability_unique ν μ

/-- **Unconditional maximal-tree gauge Haar measure factorization on `[0..R]^4`:**
for any `[NeZero L]`, `R + 1 ≤ L`, and anchor `x₀`, the pushforward of
`fourDimensionalNativeLinkHaar SU3Matrix L` under `su3CubeTreeGaugeLinks x₀ R` equals the
pushforward of the non-tree product Haar measure `su3CubeNonTreeHaar L x₀ R` under
`su3CubeTreeGaugeInsertOnes x₀ R` (setting all tree edges to `1`). -/
theorem su3_cube_tree_gauge_links_haar_factorization
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L) :
    Measure.map (su3CubeTreeGaugeLinks x₀ R)
        ((fourDimensionalNativeLinkHaar SU3Matrix L :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) =
      Measure.map (su3CubeTreeGaugeInsertOnes x₀ R) (su3CubeNonTreeHaar L x₀ R) := by
  classical
  have hg_meas : Measurable (su3CubeTreeGaugeLinks (L := L) x₀ R) :=
    su3_cube_tree_gauge_transform_measurable L x₀ R
  let h1 : Measure SU3Matrix := (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)
  haveI : IsProbabilityMeasure h1 := by dsimp [h1]; infer_instance
  haveI : Measure.IsMulLeftInvariant h1 := ⟨fun g => compact_group_native_haar_left_invariant SU3Matrix g⟩
  haveI : Measure.IsMulRightInvariant h1 := su3_native_haar_isMulRightInvariant
  let P : FourDimensionalLinkIndex L → Prop := fun e => IsCubeTreeEdge x₀ R e.1 e.2
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FourDimensionalLinkIndex L => SU3Matrix) P
  have hSplit :
      MeasurePreserving eqv
        (Measure.pi (fun _ : FourDimensionalLinkIndex L => h1))
        ((Measure.pi (fun _ : SU3CubeTreeIndex L x₀ R => h1)).prod
          (su3CubeNonTreeHaar L x₀ R)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : FourDimensionalLinkIndex L => h1) P
  have hunflatten_meas : Measurable (@fourDimensionalUnflattenLinks SU3Matrix _ L) :=
    measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => measurable_pi_apply (x, μ)
  let unsplit : (SU3CubeTreeIndex L x₀ R → SU3Matrix) × (SU3CubeNonTreeIndex L x₀ R → SU3Matrix) →
      FourDimensionalGroupLinks SU3Matrix L :=
    fun p => fourDimensionalUnflattenLinks (eqv.symm p)
  have hunsplit_meas : Measurable unsplit :=
    hunflatten_meas.comp eqv.symm.measurable
  have hProd_eq :
      Measure.map unsplit
          ((Measure.pi (fun _ : SU3CubeTreeIndex L x₀ R => h1)).prod
            (su3CubeNonTreeHaar L x₀ R)) =
        ((fourDimensionalNativeLinkHaar SU3Matrix L :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
    have h1_map :
        Measure.map eqv.symm
            ((Measure.pi (fun _ : SU3CubeTreeIndex L x₀ R => h1)).prod
              (su3CubeNonTreeHaar L x₀ R)) =
          Measure.pi (fun _ : FourDimensionalLinkIndex L => h1) :=
      hSplit.symm.map_eq
    have h2_map :
        Measure.map fourDimensionalUnflattenLinks
            (Measure.pi (fun _ : FourDimensionalLinkIndex L => h1)) =
          ((fourDimensionalNativeLinkHaar SU3Matrix L :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
            Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
      rw [four_dimensional_native_haar_eq_product_haar_closed SU3Matrix L]
      have h := Measure.infinitePi_map_curry
        (fun (_ : FourDimensionalTorusSite L) (_ : Fin 4) => h1)
      simpa [fourDimensionalProductLinkHaar, fourDimensionalUnflattenLinks,
        Measure.infinitePi_eq_pi, h1] using h
    change Measure.map (fourDimensionalUnflattenLinks ∘ eqv.symm) _ = _
    rw [← Measure.map_map hunflatten_meas eqv.symm.measurable, h1_map, h2_map]
  rw [← hProd_eq, Measure.map_map hg_meas hunsplit_meas]
  ext s hs
  rw [Measure.map_apply (hg_meas.comp hunsplit_meas) hs,
    Measure.map_apply (su3_cube_tree_gauge_insertOnes_measurable L x₀ R) hs]
  have hpre_meas :
      MeasurableSet ((su3CubeTreeGaugeLinks x₀ R ∘ unsplit) ⁻¹' s) :=
    hs.preimage (hg_meas.comp hunsplit_meas)
  haveI : IsProbabilityMeasure (su3CubeNonTreeHaar L x₀ R) := by
    dsimp [su3CubeNonTreeHaar]; infer_instance
  rw [Measure.prod_apply hpre_meas]
  have hinner : ∀ u_tree : SU3CubeTreeIndex L x₀ R → SU3Matrix,
      su3CubeNonTreeHaar L x₀ R
          (Prod.mk u_tree ⁻¹' ((su3CubeTreeGaugeLinks x₀ R ∘ unsplit) ⁻¹' s)) =
        su3CubeNonTreeHaar L x₀ R (su3CubeTreeGaugeInsertOnes x₀ R ⁻¹' s) := by
    intro u_tree
    let links_ref : FourDimensionalGroupLinks SU3Matrix L :=
      unsplit (u_tree, fun _ => 1)
    let g := su3CubeTreeGauge x₀ R links_ref
    let fT : SU3CubeNonTreeIndex L x₀ R → SU3Matrix → SU3Matrix :=
      fun e x => g e.1.1 * x * (g (fourDimensionalShift e.1.1 e.1.2))⁻¹
    let T : (SU3CubeNonTreeIndex L x₀ R → SU3Matrix) → (SU3CubeNonTreeIndex L x₀ R → SU3Matrix) :=
      fun u_nt e => fT e (u_nt e)
    have hT_mp : MeasurePreserving T (su3CubeNonTreeHaar L x₀ R) (su3CubeNonTreeHaar L x₀ R) :=
      MeasureTheory.measurePreserving_pi (fun _ => h1) (fun _ => h1) fun e => by
        have hL : MeasurePreserving (fun x : SU3Matrix => g e.1.1 * x) h1 h1 :=
          ⟨(continuous_mul_left _).measurable, MeasureTheory.map_mul_left_eq_self h1 _⟩
        have hR : MeasurePreserving (fun x : SU3Matrix => x * (g (fourDimensionalShift e.1.1 e.1.2))⁻¹) h1 h1 :=
          ⟨(continuous_mul_right _).measurable, MeasureTheory.map_mul_right_eq_self h1 _⟩
        exact hR.comp hL
    have hcomp_eq : ∀ u_nt,
        su3CubeTreeGaugeLinks x₀ R (unsplit (u_tree, u_nt)) =
          su3CubeTreeGaugeInsertOnes x₀ R (T u_nt) := by
      intro u_nt
      have hg_eq : su3CubeTreeGauge x₀ R (unsplit (u_tree, u_nt)) = g := by
        refine su3_cube_tree_gauge_depends_only_on_tree hRL x₀ fun x μ hm => ?_
        dsimp [unsplit, links_ref, fourDimensionalUnflattenLinks, eqv]
        simp [P, hm]
      funext x μ
      by_cases hm : IsCubeTreeEdge x₀ R x μ
      · unfold su3CubeTreeGaugeLinks
        rw [su3_cube_tree_gauge_fixes_tree hRL x₀ _ hm]
        simp [su3CubeTreeGaugeInsertOnes, hm]
      · unfold su3CubeTreeGaugeLinks fourDimensionalGaugeTransform
        rw [hg_eq]
        have hu : unsplit (u_tree, u_nt) x μ = u_nt ⟨(x, μ), hm⟩ := by
          dsimp [unsplit, fourDimensionalUnflattenLinks, eqv]
          simp [P, hm]
        rw [hu]
        simp [su3CubeTreeGaugeInsertOnes, hm, T, fT]
    have hpre_eq :
        Prod.mk u_tree ⁻¹' ((su3CubeTreeGaugeLinks x₀ R ∘ unsplit) ⁻¹' s) =
          T ⁻¹' (su3CubeTreeGaugeInsertOnes x₀ R ⁻¹' s) := by
      ext u_nt
      simp [hcomp_eq u_nt]
    rw [hpre_eq]
    exact hT_mp.measure_preimage (hs.preimage (su3_cube_tree_gauge_insertOnes_measurable L x₀ R)).nullMeasurableSet
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- **Unconditional maximal-tree gauge Wilson partition factorization:**
`su3WilsonPartition L β` equals the non-tree product Haar integral with all tree edges fixed to `1`. -/
theorem su3_wilson_partition_eq_nonTree_integral
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L) (β : ℝ) :
    su3WilsonPartition L β =
      ∫ u, Real.exp (-(fourDimensionalClassAction L su3ClassCost
          (su3CubeTreeGaugeInsertOnes x₀ R u) β)) ∂(su3CubeNonTreeHaar L x₀ R) := by
  have hg_meas : Measurable (su3CubeTreeGaugeLinks (L := L) x₀ R) :=
    su3_cube_tree_gauge_transform_measurable L x₀ R
  have hact_inv :
      (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))) =
      (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        Real.exp (-(fourDimensionalClassAction L su3ClassCost (su3CubeTreeGaugeLinks x₀ R links) β))) := by
    funext links
    unfold su3CubeTreeGaugeLinks
    rw [four_dimensional_class_action_gauge_invariant L su3ClassCost su3_class_cost_conj_invariant]
  change ∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
      ∂((fourDimensionalNativeLinkHaar SU3Matrix L :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) = _
  rw [hact_inv]
  have hmeas_exp : Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))) :=
    su3_four_dimensional_class_action_measurable L β
  rw [← integral_map hg_meas.aemeasurable hmeas_exp.aestronglyMeasurable,
    su3_cube_tree_gauge_links_haar_factorization L hRL x₀,
    integral_map (su3_cube_tree_gauge_insertOnes_measurable L x₀ R).aemeasurable
    hmeas_exp.aestronglyMeasurable]

end MaximalTreeGaugeFactorization

section ExpChartJacobianAndChangeOfVariables

private lemma chain_op_norm_herm_le (v : Fin 8 → ℝ) {B : ℝ} (hB : ∀ k : Fin 8, |v k| ≤ B) :
    ‖su3ToOp (su3HermMatrix v)‖ ≤ 5 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg (v 0)).trans (hB 0)
  have hfrob : su3FrobeniusSq (su3HermMatrix v) ≤ 18 * B ^ 2 :=
    su3_herm_matrix_frobenius_sq_le v hB
  have hop : ‖su3ToOp (su3HermMatrix v)‖ ^ 2 ≤ 18 * B ^ 2 :=
    (su3_op_norm_sq_le_frobenius_sq (su3HermMatrix v)).trans hfrob
  have h25 : ‖su3ToOp (su3HermMatrix v)‖ ^ 2 ≤ (5 * B) ^ 2 := by
    calc ‖su3ToOp (su3HermMatrix v)‖ ^ 2 ≤ 18 * B ^ 2 := hop
      _ ≤ 25 * B ^ 2 := by nlinarith [sq_nonneg B]
      _ = (5 * B) ^ 2 := by ring
  exact le_of_sq_le_sq h25 (by positivity)

/-- `su3ExpChart` is continuous (from `su3_expChart_op_norm_sub_le`). -/
theorem su3_expChart_continuous :
    Continuous su3ExpChart := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / 5, by positivity, fun w hw => ?_⟩
  have hB : ∀ k : Fin 8, |(w - v) k| ≤ dist w v := fun k => by
    change |w k - v k| ≤ dist w v
    rw [← Real.dist_eq]
    exact dist_le_pi_dist w v k
  have hop : ‖su3ToOp ((su3ExpChart w).1 - (su3ExpChart v).1)‖ ≤ 5 * dist w v :=
    (su3_expChart_op_norm_sub_le w v).trans (chain_op_norm_herm_le (w - v) hB)
  have hentry : ‖((su3ExpChart w).1 - (su3ExpChart v).1) i j‖ ≤
      ‖su3ToOp ((su3ExpChart w).1 - (su3ExpChart v).1)‖ :=
    chain_entry_norm_le_op_norm _ i j
  rw [dist_eq_norm]
  calc ‖(su3ExpChart w).1 i j - (su3ExpChart v).1 i j‖
      ≤ 5 * dist w v := hentry.trans hop
    _ < 5 * (ε / 5) := by linarith
    _ = ε := by ring

/-- Left-trivialized Lie-algebra differential `v ↦ (-I • (su3ExpChart v)⁻¹ * d(su3ExpChart)_v)`
expressed in `Fin 8 → ℝ` coordinates. -/
noncomputable def su3LeftTrivializedDExp (v : Fin 8 → ℝ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun w := su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v)⁻¹.1 *
    Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w)))
  map_add' w₁ w₂ := by
    rw [map_add]
    change su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v)⁻¹.1 *
      (Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w₁) +
       Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w₂)))) = _
    rw [mul_add, smul_add]
    ext k; fin_cases k <;> simp [su3CoordsOfMatrix]
  map_smul' c w := by
    rw [map_smul]
    change su3CoordsOfMatrix ((-Complex.I) • ((su3ExpChart v)⁻¹.1 *
      (c • Matrix.of (fderiv ℝ (fun u : Fin 8 → ℝ => fun i j => (su3ExpChart u).1 i j) v w)))) = _
    rw [mul_smul_comm, smul_comm (-Complex.I) c]
    ext k; fin_cases k <;> simp [su3CoordsOfMatrix]

/-- Absolute Jacobian determinant `|det (su3LeftTrivializedDExp v)|` of `su3ExpChart` at `v`. -/
noncomputable def su3ExpChartJacobian (v : Fin 8 → ℝ) : ℝ :=
  |LinearMap.det (su3LeftTrivializedDExp v)|

/-- At `v = 0`, the left-trivialized differential of `su3ExpChart` is the identity on `Fin 8 → ℝ`. -/
theorem su3_leftTrivializedDExp_zero :
    su3LeftTrivializedDExp 0 = LinearMap.id := by
  let Llin : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 3 → ℂ) :=
    { toFun := fun w i j => (Complex.I • su3HermMatrix w) i j
      map_add' := fun w₁ w₂ => by ext i j; simp [map_add]; ring
      map_smul' := fun c w => by ext i j; simp [map_smul]; ring }
  let Lmap : (Fin 8 → ℝ) →L[ℝ] (Fin 3 → Fin 3 → ℂ) :=
    LinearMap.toContinuousLinearMap Llin
  have hzero : su3ExpChart 0 = 1 := by
    let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
    apply Subtype.ext
    apply su3ToOp.injective
    change su3ToOp (su3ExpChart 0).1 = su3ToOp (1 : Matrix (Fin 3) (Fin 3) ℂ)
    have h0 : Complex.I • su3ToOp (su3HermMatrix (0 : Fin 8 → ℝ)) = 0 := by
      rw [map_zero, map_zero]
      ext x
      simp
    rw [chain_expChart_op_eq 0, h0, NormedSpace.exp_zero, map_one]
  have hquad_bound : ∀ v : Fin 8 → ℝ, ‖v‖ ≤ 1 / 5 →
      ‖(fun i j => (su3ExpChart v).1 i j) - (fun i j => (su3ExpChart 0).1 i j) - Lmap v‖ ≤
        (25 * (Real.exp 1 / 6 + 1 / 2)) * ‖v‖ ^ 2 := by
    intro v hv
    have hB : ∀ k : Fin 8, |v k| ≤ ‖v‖ := fun k => norm_le_pi_norm v k
    have hop_v : ‖su3ToOp (su3HermMatrix v)‖ ≤ 5 * ‖v‖ := chain_op_norm_herm_le v hB
    let X : SU3Op := Complex.I • su3ToOp (su3HermMatrix v)
    have hX_norm : ‖X‖ = ‖su3ToOp (su3HermMatrix v)‖ := by
      dsimp [X]; rw [norm_smul, Complex.norm_I, one_mul]
    have hX_le1 : ‖X‖ ≤ 1 := by rw [hX_norm]; linarith
    have hrem := su3_op_norm_exp_sub_quad_le X hX_le1
    have hquad_sq : ‖(1 / 2 : ℂ) • X ^ 2‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
      rw [norm_smul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      have hpow : ‖X ^ 2‖ ≤ ‖X‖ ^ 2 := norm_pow_le' X (by decide : 0 < 2)
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hX3_le : ‖X‖ ^ 3 ≤ ‖X‖ ^ 2 := by
      calc ‖X‖ ^ 3 = ‖X‖ * ‖X‖ ^ 2 := by ring
        _ ≤ 1 * ‖X‖ ^ 2 := mul_le_mul_of_nonneg_right hX_le1 (sq_nonneg _)
        _ = ‖X‖ ^ 2 := one_mul _
    have hlin_op : ‖NormedSpace.exp X - (1 + X)‖ ≤ (Real.exp 1 / 6 + 1 / 2) * ‖X‖ ^ 2 := by
      have hsplit : NormedSpace.exp X - (1 + X) =
          (NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2)) + (1 / 2 : ℂ) • X ^ 2 := by
        abel
      rw [hsplit]
      calc ‖(NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2)) + (1 / 2 : ℂ) • X ^ 2‖
          ≤ ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2)‖ + ‖(1 / 2 : ℂ) • X ^ 2‖ :=
            norm_add_le _ _
        _ ≤ (Real.exp 1 / 6) * ‖X‖ ^ 3 + (1 / 2 : ℝ) * ‖X‖ ^ 2 := add_le_add hrem hquad_sq
        _ ≤ (Real.exp 1 / 6) * ‖X‖ ^ 2 + (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
            gcongr
        _ = (Real.exp 1 / 6 + 1 / 2) * ‖X‖ ^ 2 := by ring
    have hdiff_op :
        su3ToOp ((su3ExpChart v).1 - (su3ExpChart 0).1 - Complex.I • su3HermMatrix v) =
          NormedSpace.exp X - (1 + X) := by
      rw [hzero, show (1 : SU3Matrix).1 = 1 from rfl, map_sub, map_sub,
        chain_expChart_op_eq v, map_one, map_smul]
      change NormedSpace.exp X - 1 - X = NormedSpace.exp X - (1 + X)
      abel
    have hop_mat : ‖su3ToOp ((su3ExpChart v).1 - (su3ExpChart 0).1 - Complex.I • su3HermMatrix v)‖ ≤
        (25 * (Real.exp 1 / 6 + 1 / 2)) * ‖v‖ ^ 2 := by
      rw [hdiff_op]
      calc ‖NormedSpace.exp X - (1 + X)‖
          ≤ (Real.exp 1 / 6 + 1 / 2) * ‖X‖ ^ 2 := hlin_op
        _ ≤ (Real.exp 1 / 6 + 1 / 2) * (5 * ‖v‖) ^ 2 := by
            have hc : 0 ≤ Real.exp 1 / 6 + 1 / 2 := by positivity
            have hX5 : ‖X‖ ≤ 5 * ‖v‖ := hX_norm.symm ▸ hop_v
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hX5 2) hc
        _ = (25 * (Real.exp 1 / 6 + 1 / 2)) * ‖v‖ ^ 2 := by ring
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    exact (chain_entry_norm_le_op_norm ((su3ExpChart v).1 - (su3ExpChart 0).1 -
      Complex.I • su3HermMatrix v) i j).trans hop_mat
  have hhas : HasFDerivAt (fun v : Fin 8 → ℝ => fun i j => (su3ExpChart v).1 i j) Lmap 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let C : ℝ := 25 * (Real.exp 1 / 6 + 1 / 2)
    have hC : 0 < C := by dsimp [C]; positivity
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Fin 8 → ℝ)
      (show 0 < min (1 / 5 : ℝ) (c / C) by positivity)) fun v hv => ?_
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hv1 : ‖v‖ ≤ 1 / 5 := (hv.trans_le (min_le_left _ _)).le
    have hv2 : ‖v‖ ≤ c / C := (hv.trans_le (min_le_right _ _)).le
    have h1 := hquad_bound v hv1
    calc ‖(fun i j => (su3ExpChart (0 + v)).1 i j) - (fun i j => (su3ExpChart 0).1 i j) - Lmap v‖
        = ‖(fun i j => (su3ExpChart v).1 i j) - (fun i j => (su3ExpChart 0).1 i j) - Lmap v‖ := by simp
      _ ≤ C * ‖v‖ ^ 2 := h1
      _ = (C * ‖v‖) * ‖v‖ := by ring
      _ ≤ (C * (c / C)) * ‖v‖ := by
          gcongr
      _ = c * ‖v‖ := by
          have hC_ne : C ≠ 0 := hC.ne'
          field_simp
  have hfderiv0 : fderiv ℝ (fun v : Fin 8 → ℝ => fun i j => (su3ExpChart v).1 i j) 0 = Lmap :=
    hhas.fderiv
  ext w k
  dsimp [su3LeftTrivializedDExp]
  rw [hfderiv0, hzero, inv_one]
  have hL : Matrix.of (Lmap (Pi.single w 1)) = Complex.I • su3HermMatrix (Pi.single w 1) := by
    ext i j; rfl
  rw [hL, show (1 : SU3Matrix).1 = 1 from rfl, Matrix.one_mul, smul_smul,
    show (-Complex.I) * Complex.I = 1 by ring_nf; simp [Complex.I_sq], one_smul]
  rw [su3_coords_of_su3_herm_matrix]

/-- At `v = 0`, `su3ExpChartJacobian 0 = 1`. -/
theorem su3_expChartJacobian_zero :
    su3ExpChartJacobian 0 = 1 := by
  unfold su3ExpChartJacobian
  rw [su3_leftTrivializedDExp_zero, LinearMap.det_id, abs_one]

/-- **Minimal typed Haar-to-Lebesgue change-of-variables interface on `su3ClassCostBall r`:**
records the exact missing Radon-Nikodym / chart-density identification between
`compactGroupNativeHaar SU3Matrix` restricted to `su3ClassCostBall r` and the pushforward
under `su3ExpChart` of `volume` on `su3LogCoords '' su3ClassCostBall r` with density `density`. -/
structure SU3ExpChartHaarChangeOfVariables (r : ℝ) where
  hr_pos : 0 < r
  hr_le : r ≤ 1 / 6
  density : (Fin 8 → ℝ) → ℝ
  density_measurable : Measurable density
  density_nonneg : ∀ v ∈ su3LogCoords '' su3ClassCostBall r, 0 ≤ density v
  haar_restrict_eq_map :
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix).restrict
        (su3ClassCostBall r) =
      Measure.map su3ExpChart
        ((MeasureTheory.volume.restrict (su3LogCoords '' su3ClassCostBall r)).withDensity
          (fun v => ENNReal.ofReal (density v)))

private lemma su3_expChart_measurable :
    Measurable su3ExpChart :=
  su3_expChart_continuous.measurable

/-- **Live consumer of `SU3ExpChartHaarChangeOfVariables`:**
any `lintegral` of a measurable function `f : SU3Matrix → ℝ≥0∞` over `su3ClassCostBall r`
against `compactGroupNativeHaar SU3Matrix` reduces to the 8D Lebesgue `lintegral` over
`su3LogCoords '' su3ClassCostBall r` weighted by `ENNReal.ofReal (cov.density v)`. -/
theorem su3_one_link_haar_chart_lintegral_of_changeOfVariables
    {r : ℝ} (cov : SU3ExpChartHaarChangeOfVariables r)
    {f : SU3Matrix → ENNReal} (hf : Measurable f) :
    ∫⁻ U in su3ClassCostBall r, f U
        ∂((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix) =
      ∫⁻ v in su3LogCoords '' su3ClassCostBall r,
        ENNReal.ofReal (cov.density v) * f (su3ExpChart v) ∂MeasureTheory.volume := by
  rw [cov.haar_restrict_eq_map,
    lintegral_map hf su3_expChart_measurable]
  simpa [Function.comp] using
    (MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
      (cov.density_measurable.ennreal_ofReal).aemeasurable
      (hf.comp su3_expChart_measurable).aemeasurable)

end ExpChartJacobianAndChangeOfVariables

end RequestProject.YangMills
