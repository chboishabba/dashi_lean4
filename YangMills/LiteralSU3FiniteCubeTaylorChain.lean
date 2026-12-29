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

end RequestProject.YangMills
