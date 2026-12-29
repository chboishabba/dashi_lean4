import Mathlib
import YangMills.FourDimensionalCompactGroupLinks
import YangMills.FourDimensionalCompactGroupHaar
import YangMills.FourDimensionalNativeHaarProductWeld
import YangMills.LiteralSU3CrossingFrobeniusRP
import YangMills.LiteralSU3WilsonCrossingBridge

/-!
# Literal SU(3) Haar-Ball Neighborhood, Four-Link Plaquette Bound, and Finite-Torus Partition Lower Bound

External source attribution:
* K. G. Wilson, "Confinement of Quarks",
  Physical Review D 10 (1974), 2445--2459.
  DOI: 10.1103/PhysRevD.10.2445.
* T. Bałaban, "Large Field Renormalization. I. The Basic Step of the R Operation",
  Communications in Mathematical Physics 122 (1989), 175--202.
  DOI: 10.1007/BF01257412.

DASHI formalization boundary:
1. Defines the explicit open identity neighborhood
   `su3ClassCostBall r := {U : SU3Matrix | su3ClassCost U < r}` (`r > 0`) on
   `SU3Matrix := Matrix.specialUnitaryGroup (Fin 3) ℂ`, proves openness,
   `1 ∈ su3ClassCostBall r`, and strict positivity of its normalized Haar measure
   `compactGroupNativeHaar SU3Matrix (su3ClassCostBall r) > 0`.
2. Proves the exact Frobenius-squared identity `su3FrobeniusSq (U - 1) = 6 * su3ClassCost U`
   and derives the four-link plaquette cost upper bound
   `su3ClassCost (U₁ * U₂ * U₃⁻¹ * U₄⁻¹) ≤ 4 * (su3ClassCost U₁ + su3ClassCost U₂ + su3ClassCost U₃ + su3ClassCost U₄)`,
   yielding `su3ClassCost (fourDimensionalPlaquette links x μ ν) < 16 * r` whenever all four
   links lie in `su3ClassCostBall r`.
3. Computes the exact 4D link and plaquette cardinalities (`4 * L^4` and `6 * L^4`),
   proves the product-Haar measure factorization
   `fourDimensionalNativeLinkHaar SU3Matrix L (su3TorusClassCostBall L r) = (compactGroupNativeHaar SU3Matrix (su3ClassCostBall r)) ^ (4 * L^4) > 0`,
   and proves the extensive finite-torus Wilson partition lower bound
   `(compactGroupNativeHaar SU3Matrix (su3ClassCostBall r)).toReal ^ (4 * L^4) * Real.exp (-(96 * β * (L^4 : ℝ) * r)) ≤ su3WilsonPartition L β`.
4. Volume dependence (`L^4`) is kept explicit; no uniform constant in `L` and no
   quantitative `r^4`/`r^8` Lie-chart Haar-volume lower bound is assumed or claimed.
-/

namespace RequestProject.YangMills

/-- Open `SU(3)` neighborhood around the identity defined by `su3ClassCost U < r`. -/
def su3ClassCostBall (r : ℝ) : Set SU3Matrix :=
  {U : SU3Matrix | su3ClassCost U < r}

theorem su3_class_cost_one : su3ClassCost (1 : SU3Matrix) = 0 := by
  unfold su3ClassCost
  change 1 - ((1 : Matrix (Fin 3) (Fin 3) ℂ).trace).re / 3 = 0
  simp [Matrix.trace]

theorem one_mem_su3_class_cost_ball {r : ℝ} (hr : 0 < r) :
    (1 : SU3Matrix) ∈ su3ClassCostBall r := by
  change su3ClassCost (1 : SU3Matrix) < r
  rw [su3_class_cost_one]
  exact hr

theorem isOpen_su3_class_cost_ball (r : ℝ) :
    IsOpen (su3ClassCostBall r) :=
  isOpen_Iio.preimage su3_class_cost_continuous

theorem su3_one_link_haar_open_pos
    {U : Set SU3Matrix} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < ((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
      MeasureTheory.Measure SU3Matrix) U := by
  unfold compactGroupNativeHaar
  have hHaar : 0 < (MeasureTheory.Measure.haar : MeasureTheory.Measure SU3Matrix) U :=
    hU.measure_pos MeasureTheory.Measure.haar hne
  have hFin : (MeasureTheory.Measure.haar : MeasureTheory.Measure SU3Matrix) Set.univ ≠ ⊤ :=
    MeasureTheory.measure_ne_top MeasureTheory.Measure.haar Set.univ
  have hMass :
      MeasureTheory.FiniteMeasure.mass
        (⟨MeasureTheory.Measure.haar, inferInstance⟩ :
          MeasureTheory.FiniteMeasure SU3Matrix) ≠ 0 := by
    rw [MeasureTheory.FiniteMeasure.mass]
    exact ne_of_gt
      (ENNReal.toNNReal_pos
        (ne_of_gt (isOpen_univ.measure_pos MeasureTheory.Measure.haar Set.univ_nonempty))
        hFin)
  dsimp [MeasureTheory.FiniteMeasure.normalize]
  rw [dif_neg hMass]
  exact ENNReal.mul_pos (by simp [hMass]) (ne_of_gt hHaar)

theorem su3_class_cost_ball_haar_pos {r : ℝ} (hr : 0 < r) :
    0 < ((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
      MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r) :=
  su3_one_link_haar_open_pos (isOpen_su3_class_cost_ball r) ⟨1, one_mem_su3_class_cost_ball hr⟩

theorem su3_class_cost_ball_haar_toReal_pos {r : ℝ} (hr : 0 < r) :
    0 < (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
      MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)).toReal :=
  ENNReal.toReal_pos (ne_of_gt (su3_class_cost_ball_haar_pos hr))
    (MeasureTheory.measure_ne_top _ _)

/-- Real Frobenius norm squared of a `3 × 3` complex matrix. -/
noncomputable def su3FrobeniusSq (M : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ((M i j).re ^ 2 + (M i j).im ^ 2)

private lemma su3_frobenius_sq_nonneg (M : Matrix (Fin 3) (Fin 3) ℂ) :
    0 ≤ su3FrobeniusSq M := by
  unfold su3FrobeniusSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma su3_frobenius_sq_add_le (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq (A + B) ≤ 2 * su3FrobeniusSq A + 2 * su3FrobeniusSq B := by
  unfold su3FrobeniusSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((A i j).re - (B i j).re), sq_nonneg ((A i j).im - (B i j).im)]

private lemma su3_frobenius_sq_conjTranspose (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq (Matrix.conjTranspose M) = su3FrobeniusSq M := by
  unfold su3FrobeniusSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma su3_frobenius_sq_eq_trace (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq M = ((Matrix.conjTranspose M * M).trace).re := by
  unfold su3FrobeniusSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma su3_frobenius_sq_mul_unitary_right
    (M : Matrix (Fin 3) (Fin 3) ℂ) (U : SU3Matrix) :
    su3FrobeniusSq (M * U.1) = su3FrobeniusSq M := by
  rw [su3_frobenius_sq_eq_trace, su3_frobenius_sq_eq_trace]
  have hunit : U.1 * Matrix.conjTranspose U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U.prop.1
  have hconj : Matrix.conjTranspose (M * U.1) = Matrix.conjTranspose U.1 * Matrix.conjTranspose M :=
    Matrix.conjTranspose_mul M U.1
  rw [hconj]
  rw [Matrix.trace_mul_cycle (Matrix.conjTranspose U.1) (Matrix.conjTranspose M) (M * U.1)]
  rw [Matrix.mul_assoc M U.1 (Matrix.conjTranspose U.1), hunit, Matrix.mul_one,
    Matrix.trace_mul_comm M (Matrix.conjTranspose M)]

private lemma su3_frobenius_sq_mul_unitary_left
    (U : SU3Matrix) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq (U.1 * M) = su3FrobeniusSq M := by
  rw [su3_frobenius_sq_eq_trace, su3_frobenius_sq_eq_trace]
  have hunit : Matrix.conjTranspose U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.prop.1
  have hconj : Matrix.conjTranspose (U.1 * M) = Matrix.conjTranspose M * Matrix.conjTranspose U.1 :=
    Matrix.conjTranspose_mul U.1 M
  rw [hconj, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.conjTranspose U.1) U.1 M, hunit, Matrix.one_mul]

/--
Exact Frobenius-squared identity on literal `SU(3)`:
`su3FrobeniusSq (U - 1) = 6 * su3ClassCost U`.
-/
theorem su3_frobenius_sq_sub_one_eq_six_class_cost (U : SU3Matrix) :
    su3FrobeniusSq (U.1 - 1) = 6 * su3ClassCost U := by
  rw [su3_frobenius_sq_eq_trace]
  have hunit : Matrix.conjTranspose U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.prop.1
  have hmul :
      Matrix.conjTranspose (U.1 - 1) * (U.1 - 1) =
        2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) - U.1 - Matrix.conjTranspose U.1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hunit]
    ext i j
    simp [two_smul]
    ring
  rw [hmul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  simp only [Complex.sub_re, Matrix.trace_conjTranspose,
    Complex.star_def, Complex.conj_re]
  norm_num
  unfold su3ClassCost
  ring

private lemma su3_frobenius_sq_inv_sub_one (U : SU3Matrix) :
    su3FrobeniusSq ((U⁻¹).1 - 1) = su3FrobeniusSq (U.1 - 1) := by
  have hinv : (U⁻¹).1 = Matrix.conjTranspose U.1 := rfl
  rw [hinv]
  conv_lhs => rw [← Matrix.conjTranspose_one, ← Matrix.conjTranspose_sub]
  exact su3_frobenius_sq_conjTranspose (U.1 - 1)

private lemma su3_frobenius_sq_mul_sub_one (A B : SU3Matrix) :
    su3FrobeniusSq ((A * B).1 - 1) ≤
      2 * su3FrobeniusSq (A.1 - 1) + 2 * su3FrobeniusSq (B.1 - 1) := by
  have hdecomp : (A * B).1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1) := by
    change A.1 * B.1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1)
    rw [sub_mul, Matrix.one_mul]
    ext i j
    simp
  rw [hdecomp]
  calc su3FrobeniusSq ((A.1 - 1) * B.1 + (B.1 - 1))
      ≤ 2 * su3FrobeniusSq ((A.1 - 1) * B.1) + 2 * su3FrobeniusSq (B.1 - 1) :=
        su3_frobenius_sq_add_le _ _
    _ = 2 * su3FrobeniusSq (A.1 - 1) + 2 * su3FrobeniusSq (B.1 - 1) := by
        rw [su3_frobenius_sq_mul_unitary_right]

/--
Exact four-link `SU(3)` plaquette class-cost bound:
`su3ClassCost (U₁ * U₂ * U₃⁻¹ * U₄⁻¹) ≤ 4 * (su3ClassCost U₁ + su3ClassCost U₂ + su3ClassCost U₃ + su3ClassCost U₄)`.
-/
theorem su3_four_link_class_cost_le
    (U₁ U₂ U₃ U₄ : SU3Matrix) :
    su3ClassCost (U₁ * U₂ * U₃⁻¹ * U₄⁻¹) ≤
      4 * (su3ClassCost U₁ + su3ClassCost U₂ + su3ClassCost U₃ + su3ClassCost U₄) := by
  have hgrp : U₁ * U₂ * U₃⁻¹ * U₄⁻¹ = (U₁ * U₂) * (U₃⁻¹ * U₄⁻¹) := by group
  have h12 := su3_frobenius_sq_mul_sub_one U₁ U₂
  have h34 := su3_frobenius_sq_mul_sub_one U₃⁻¹ U₄⁻¹
  have h1234 := su3_frobenius_sq_mul_sub_one (U₁ * U₂) (U₃⁻¹ * U₄⁻¹)
  rw [← hgrp] at h1234
  rw [su3_frobenius_sq_inv_sub_one U₃, su3_frobenius_sq_inv_sub_one U₄] at h34
  have hcomb :
      su3FrobeniusSq ((U₁ * U₂ * U₃⁻¹ * U₄⁻¹).1 - 1) ≤
        4 * (su3FrobeniusSq (U₁.1 - 1) + su3FrobeniusSq (U₂.1 - 1) +
          su3FrobeniusSq (U₃.1 - 1) + su3FrobeniusSq (U₄.1 - 1)) := by
    linarith
  rw [su3_frobenius_sq_sub_one_eq_six_class_cost,
    su3_frobenius_sq_sub_one_eq_six_class_cost U₁,
    su3_frobenius_sq_sub_one_eq_six_class_cost U₂,
    su3_frobenius_sq_sub_one_eq_six_class_cost U₃,
    su3_frobenius_sq_sub_one_eq_six_class_cost U₄] at hcomb
  linarith

theorem su3_plaquette_class_cost_lt_of_ball
    {L : ℕ}
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    {r : ℝ}
    (h1 : links x μ ∈ su3ClassCostBall r)
    (h2 : links (fourDimensionalShift x μ) ν ∈ su3ClassCostBall r)
    (h3 : links (fourDimensionalShift x ν) μ ∈ su3ClassCostBall r)
    (h4 : links x ν ∈ su3ClassCostBall r) :
    su3ClassCost (fourDimensionalPlaquette links x μ ν) < 16 * r := by
  have hle := su3_four_link_class_cost_le
    (links x μ)
    (links (fourDimensionalShift x μ) ν)
    (links (fourDimensionalShift x ν) μ)
    (links x ν)
  have h1' : su3ClassCost (links x μ) < r := h1
  have h2' : su3ClassCost (links (fourDimensionalShift x μ) ν) < r := h2
  have h3' : su3ClassCost (links (fourDimensionalShift x ν) μ) < r := h3
  have h4' : su3ClassCost (links x ν) < r := h4
  change su3ClassCost (links x μ * links (fourDimensionalShift x μ) ν *
    (links (fourDimensionalShift x ν) μ)⁻¹ * (links x ν)⁻¹) < 16 * r
  linarith

/-- Full-torus product neighborhood where every link lies in `su3ClassCostBall r`. -/
def su3TorusClassCostBall (L : ℕ) (r : ℝ) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => su3ClassCostBall r

theorem su3_torus_site_card (L : ℕ) [NeZero L] :
    Fintype.card (FourDimensionalTorusSite L) = L ^ 4 := by
  simp [FourDimensionalTorusSite, ZMod.card]

theorem su3_four_dimensional_plaquette_set_card (L : ℕ) [NeZero L] :
    (fourDimensionalPlaquetteSet L).card = 6 * L ^ 4 := by
  classical
  have hpair :
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)).card = 6 := by
    decide
  have hprod :
      fourDimensionalPlaquetteSet L =
        (Finset.univ : Finset (FourDimensionalTorusSite L)) ×ˢ
          (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)) := by
    ext p
    simp [fourDimensionalPlaquetteSet, Finset.mem_product]
  rw [hprod, Finset.card_product, Finset.card_univ, su3_torus_site_card L, hpair]
  ring

theorem su3_torus_ball_product_haar_measure
    (L : ℕ) [NeZero L] (r : ℝ) :
    ((fourDimensionalNativeLinkHaar SU3Matrix L :
      MeasureTheory.ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix L))
        (su3TorusClassCostBall L r) =
      (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
        MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)) ^ (4 * L ^ 4) := by
  rw [four_dimensional_native_haar_eq_product_haar_closed SU3Matrix L]
  unfold fourDimensionalProductLinkHaar su3TorusClassCostBall
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_pi]
  rw [MeasureTheory.Measure.pi_pi]
  have hsite :
      ((MeasureTheory.ProbabilityMeasure.pi
        (fun _ : Fin 4 => compactGroupNativeHaar SU3Matrix) :
        MeasureTheory.ProbabilityMeasure (Fin 4 → SU3Matrix)) :
        MeasureTheory.Measure (Fin 4 → SU3Matrix))
          (Set.univ.pi fun _ => su3ClassCostBall r) =
      (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
        MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)) ^ 4 := by
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_pi]
    rw [MeasureTheory.Measure.pi_pi]
    simp [Finset.prod_const]
  simp only [hsite, Finset.prod_const, Finset.card_univ, su3_torus_site_card L, ← pow_mul]

theorem su3_torus_ball_haar_pos
    (L : ℕ) [NeZero L] {r : ℝ} (hr : 0 < r) :
    0 < ((fourDimensionalNativeLinkHaar SU3Matrix L :
      MeasureTheory.ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix L))
        (su3TorusClassCostBall L r) := by
  rw [su3_torus_ball_product_haar_measure]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (su3_class_cost_ball_haar_pos hr)))

/-- Literal unnormalized finite-torus `SU(3)` Wilson partition function `Z_{L,β}`. -/
noncomputable def su3WilsonPartition
    (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∫ links : FourDimensionalGroupLinks SU3Matrix L,
    Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
      ∂((fourDimensionalNativeLinkHaar SU3Matrix L :
        MeasureTheory.ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix L))

/--
Concrete finite-torus `SU(3)` partition lower bound over the product Haar law,
keeping link cardinality (`4 * L^4`), plaquette cardinality (`6 * L^4`),
and volume dependence (`L^4`) explicit for all `L`, `β ≥ 0`, and `r > 0`:
`m(r)^(4 * L^4) * exp(-(96 * β * L^4 * r)) ≤ Z_{L,β}`.
-/
theorem su3_finite_torus_partition_lower_bound
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) :
    (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
      MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)).toReal ^ (4 * L ^ 4) *
      Real.exp (-(96 * β * (L ^ 4 : ℝ) * r)) ≤
      su3WilsonPartition L β := by
  let μ : MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    ((fourDimensionalNativeLinkHaar SU3Matrix L :
      MeasureTheory.ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix L))
  let w : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
  have hwInt : MeasureTheory.Integrable w μ := by
    apply MeasureTheory.Integrable.of_bound
      (su3_four_dimensional_class_action_measurable L β).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun links => by
      dsimp [w]
      rw [abs_of_pos (su3_wilson_weight_bounded L β hβ links).1]
      exact (su3_wilson_weight_bounded L β hβ links).2
  have hBallMeas : MeasurableSet (su3TorusClassCostBall L r) := by
    unfold su3TorusClassCostBall
    exact MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ =>
      (isOpen_su3_class_cost_ball r).measurableSet
  let c : ℝ := Real.exp (-(96 * β * (L ^ 4 : ℝ) * r))
  have hSetIntegral :
      (μ (su3TorusClassCostBall L r)).toReal * c ≤
        ∫ links in su3TorusClassCostBall L r, w links ∂μ := by
    have hconst :
        (μ (su3TorusClassCostBall L r)).toReal * c =
          ∫ _ in su3TorusClassCostBall L r, c ∂μ := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def]
    rw [hconst]
    apply MeasureTheory.setIntegral_mono_on
    · exact MeasureTheory.integrableOn_const (MeasureTheory.measure_ne_top μ _)
    · exact hwInt.integrableOn
    · exact hBallMeas
    · intro links hlinks
      have hact :
          fourDimensionalClassAction L su3ClassCost links β ≤
            96 * β * (L ^ 4 : ℝ) * r := by
        unfold fourDimensionalClassAction
        have hsum :
            (∑ p ∈ fourDimensionalPlaquetteSet L,
              su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) ≤
              (6 * (L ^ 4 : ℝ)) * (16 * r) := by
          calc (∑ p ∈ fourDimensionalPlaquetteSet L,
                  su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))
              ≤ ∑ _p ∈ fourDimensionalPlaquetteSet L, (16 * r) := by
                apply Finset.sum_le_sum
                intro p _
                exact (su3_plaquette_class_cost_lt_of_ball links p.1 p.2.1 p.2.2
                  (hlinks p.1 (Set.mem_univ _) p.2.1 (Set.mem_univ _))
                  (hlinks (fourDimensionalShift p.1 p.2.1) (Set.mem_univ _) p.2.2 (Set.mem_univ _))
                  (hlinks (fourDimensionalShift p.1 p.2.2) (Set.mem_univ _) p.2.1 (Set.mem_univ _))
                  (hlinks p.1 (Set.mem_univ _) p.2.2 (Set.mem_univ _))).le
            _ = ((fourDimensionalPlaquetteSet L).card : ℝ) * (16 * r) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = (6 * (L ^ 4 : ℝ)) * (16 * r) := by
                rw [su3_four_dimensional_plaquette_set_card L]
                push_cast
                ring
        calc β * ∑ p ∈ fourDimensionalPlaquetteSet L,
                su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
            ≤ β * ((6 * (L ^ 4 : ℝ)) * (16 * r)) :=
              mul_le_mul_of_nonneg_left hsum hβ
          _ = 96 * β * (L ^ 4 : ℝ) * r := by ring
      exact Real.exp_le_exp.mpr (neg_le_neg hact)
  have hMono :
      ∫ links in su3TorusClassCostBall L r, w links ∂μ ≤ ∫ links, w links ∂μ :=
    MeasureTheory.setIntegral_le_integral hwInt
      (Filter.Eventually.of_forall fun links => (su3_wilson_weight_bounded L β hβ links).1.le)
  have hMeasEq :
      (μ (su3TorusClassCostBall L r)).toReal =
        (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
          MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)).toReal ^ (4 * L ^ 4) := by
    dsimp [μ]
    rw [su3_torus_ball_product_haar_measure, ENNReal.toReal_pow]
  change _ ≤ ∫ links, w links ∂μ
  rw [← hMeasEq]
  exact hSetIntegral.trans hMono

end RequestProject.YangMills
