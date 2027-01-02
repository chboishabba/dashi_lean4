import Mathlib
import YangMills.LiteralSU3CollarSourceWeld
import YangMills.LiteralSU3CollarChartGoodBad

/-!
# Restricted Gaussian source on the literal Wilson collar fibre

This module closes the measurable target that is actually available on the
Wilson chart: the quadratic action is measurable after restriction to the
chart-good fibre.  It does not promote that restricted statement to a false
global measurability claim for `su3LogCoords`.

The finite action upper bound is explicit.  Its only boundary datum is the
radius of the selected good fibre; the exterior contribution is retained and
bounded by the full finite Wilson action bound.
-/

noncomputable section

namespace RequestProject.YangMills

open MeasureTheory Set
open scoped BigOperators

private theorem su3_frobenius_sq_neg_public
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq (-A) = su3FrobeniusSq A := by
  unfold su3FrobeniusSq
  simp only [Pi.neg_apply, Complex.neg_re, Complex.neg_im]
  ring

private theorem su3_frobenius_sq_add_le_public
    (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq (A + B) ≤
      2 * su3FrobeniusSq A + 2 * su3FrobeniusSq B := by
  unfold su3FrobeniusSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((A i j).re - (B i j).re),
    sq_nonneg ((A i j).im - (B i j).im)]

private theorem su3_frobenius_sq_four_term_upper
    (A B C D : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq (A + B - C - D) ≤
      4 * (su3FrobeniusSq A + su3FrobeniusSq B +
        su3FrobeniusSq C + su3FrobeniusSq D) := by
  have h := su3_frobenius_sq_add_le_public (A + B) (-(C + D))
  have hab := su3_frobenius_sq_add_le_public A B
  have hcd := su3_frobenius_sq_add_le_public C D
  rw [show A + B - C - D = (A + B) + (-(C + D)) by ring,
    su3_frobenius_sq_neg_public] at h
  nlinarith

theorem su3CollarRestAction_le_full_action_bound
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) {β : ℝ} (hβ : 0 ≤ β) :
    su3CollarRestAction L x₀ R links β ≤ 12 * β * (L ^ 4 : ℝ) := by
  classical
  unfold su3CollarRestAction
  have hsub :
      su3CollarRestPlaquetteSet L x₀ R ⊆ fourDimensionalPlaquetteSet L := by
    exact Finset.sdiff_subset
  have hcard :
      (su3CollarRestPlaquetteSet L x₀ R).card ≤
        (fourDimensionalPlaquetteSet L).card :=
    Finset.card_le_card hsub
  have hsum :
      (∑ p ∈ su3CollarRestPlaquetteSet L x₀ R,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) ≤
      2 * ((su3CollarRestPlaquetteSet L x₀ R).card : ℝ) := by
    calc
      (∑ p ∈ su3CollarRestPlaquetteSet L x₀ R,
          su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) ≤
          ∑ _p ∈ su3CollarRestPlaquetteSet L x₀ R, (2 : ℝ) := by
            exact Finset.sum_le_sum fun p _ => (su3_class_cost_bounds _).2
      _ = 2 * ((su3CollarRestPlaquetteSet L x₀ R).card : ℝ) := by
        simp [Finset.sum_const, mul_comm]
  calc
    β * ∑ p ∈ su3CollarRestPlaquetteSet L x₀ R,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) ≤
      β * (2 * ((su3CollarRestPlaquetteSet L x₀ R).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum hβ
    _ ≤ β * (2 * ((fourDimensionalPlaquetteSet L).card : ℝ)) := by
      gcongr
    _ = 12 * β * (L ^ 4 : ℝ) := by
      rw [su3_four_dimensional_plaquette_set_card]
      ring

theorem su3CollarQuadAction_le_on_good_fibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hgood : u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β ≤
      48 * β * (R + 3 : ℝ) ^ 4 * r ^ 2 := by
  classical
  unfold su3CubeQuadAction
  have hsum :
      (∑ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
        su3PlaquetteQuadPotential
          (su3CubeTreeGaugeLinks x₀ (R + 2)
            (su3CollarInsertOnes x₀ R u_in u_col u_ext)) p) ≤
      ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ) * (8 * r ^ 2) := by
    calc
      (∑ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
          su3PlaquetteQuadPotential
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext)) p) ≤
          ∑ _p ∈ su3CubePlaquetteSet L x₀ (R + 2), (8 * r ^ 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨h₁, h₂, h₃, h₄⟩ :=
          literalSU3CubePlaquette_edges_mem hp
        have n₁ := (hgood _ _ h₁).2
        have n₂ := (hgood _ _ h₂).2
        have n₃ := (hgood _ _ h₃).2
        have n₄ := (hgood _ _ h₄).2
        have b₁ := (hgood _ _ h₁).1
        have b₂ := (hgood _ _ h₂).1
        have b₃ := (hgood _ _ h₃).1
        have b₄ := (hgood _ _ h₄).1
        simp [literalSU3ChartLog, Set.indicator_of_mem b₁] at n₁
        simp [literalSU3ChartLog, Set.indicator_of_mem b₂] at n₂
        simp [literalSU3ChartLog, Set.indicator_of_mem b₃] at n₃
        simp [literalSU3ChartLog, Set.indicator_of_mem b₄] at n₄
        have f₁ := su3_frobenius_sq_le_three_mul_op_norm_sq
          (su3HermMatrix (su3LogCoords
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext) p.1 p.2.1)))
        have f₂ := su3_frobenius_sq_le_three_mul_op_norm_sq
          (su3HermMatrix (su3LogCoords
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext)
                (fourDimensionalShift p.1 p.2.1) p.2.2)))
        have f₃ := su3_frobenius_sq_le_three_mul_op_norm_sq
          (su3HermMatrix (su3LogCoords
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext)
                (fourDimensionalShift p.1 p.2.2) p.2.1)))
        have f₄ := su3_frobenius_sq_le_three_mul_op_norm_sq
          (su3HermMatrix (su3LogCoords
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext) p.1 p.2.2)))
        unfold su3PlaquetteQuadPotential su3PlaquetteLogCurvature
        have hcurv := su3_frobenius_sq_four_term_upper
          (su3HermMatrix (su3LogCoords
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext) p.1 p.2.1)))
          (su3HermMatrix (su3LogCoords
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext)
                (fourDimensionalShift p.1 p.2.1) p.2.2)))
          (su3HermMatrix (su3LogCoords
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext)
                (fourDimensionalShift p.1 p.2.2) p.2.1)))
          (su3HermMatrix (su3LogCoords
            (su3CubeTreeGaugeLinks x₀ (R + 2)
              (su3CollarInsertOnes x₀ R u_in u_col u_ext) p.1 p.2.2)))
        nlinarith
      _ = ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ) * (8 * r ^ 2) := by
        simp [Finset.sum_const, mul_comm]
  have hcard :
      ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ) ≤
        6 * (R + 3 : ℝ) ^ 4 := by
    exact_mod_cast su3CubePlaquetteSet_card_le L x₀ (R + 2)
  calc
    β * ∑ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
        su3PlaquetteQuadPotential
          (su3CubeTreeGaugeLinks x₀ (R + 2)
            (su3CollarInsertOnes x₀ R u_in u_col u_ext)) p ≤
      β * (((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ) * (8 * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hβ
    _ ≤ β * (6 * (R + 3 : ℝ) ^ 4 * (8 * r ^ 2)) := by
      gcongr
    _ = 48 * β * (R + 3 : ℝ) ^ 4 * r ^ 2 := by ring

theorem su3CollarGaussianAction_upper_on_good_fibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hgood : u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β +
      su3CollarRestAction L x₀ R
        (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β ≤
      48 * β * (R + 3 : ℝ) ^ 4 * r ^ 2 +
        12 * β * (L ^ 4 : ℝ) := by
  exact add_le_add
    (su3CollarQuadAction_le_on_good_fibre x₀ R hβ hr u_col u_ext u_in hgood)
    (su3CollarRestAction_le_full_action_bound x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) hβ)

/-! ## Restricted Gaussian measurability and denominator floor -/

theorem literalSU3CollarGaussianWeight_aemeasurable_on_good_fibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (r : ℝ) :
    AEMeasurable
      (fun u_in => literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)
      ((su3CollarInternalHaar L x₀ R).restrict
        (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)) := by
  have hquad := literalSU3CollarQuadAction_aemeasurable_on_chart
    x₀ R β u_col u_ext
    (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)
    (measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)
    (fun u_in hu => literalSU3CollarChartGoodFibre_coverage
      x₀ R r u_col u_ext u_in hu)
  unfold literalSU3CollarGaussianWeight
  have hrest : AEMeasurable (fun _ : SU3CollarInternalNonTreeIndex L x₀ R =>
      su3CollarRestAction L x₀ R
        (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β) :=
    measurable_const.aemeasurable
  exact Real.measurable_exp.comp_aemeasurable (hquad.add hrest).neg

theorem literalSU3CollarGaussianWeight_integrable_on_good_fibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (r : ℝ) :
    Integrable
      (fun u_in => literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)
      ((su3CollarInternalHaar L x₀ R).restrict
        (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)) := by
  refine Integrable.of_bound
    (literalSU3CollarGaussianWeight_aemeasurable_on_good_fibre
      x₀ R β u_col u_ext r).aestronglyMeasurable 1 ?_
  filter_upwards [] with u_in
  rw [Real.norm_eq_abs, abs_of_nonneg
    (literalSU3CollarGaussianWeight_nonneg x₀ hβ u_col u_ext u_in)]
  exact literalSU3CollarGaussianWeight_le_one x₀ R hβ u_col u_ext u_in

structure LiteralSU3RestrictedGaussianFloorData
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β r : ℝ) (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  beta_nonneg : 0 ≤ β
  radius_nonneg : 0 ≤ r
  chart_mass_pos : 0 <
    ((su3CollarInternalHaar L x₀ R)
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal
  action_upper_constant : ℝ
  action_upper : ∀ u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext,
    su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β +
      su3CollarRestAction L x₀ R
        (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β ≤
    action_upper_constant

/-!
The concrete constructor for the restricted floor source.  The chart mass is
kept as an argument: it is the only non-algebraic input in this local floor.
The action constant is the explicit finite bound proved above, so this
constructor does not hide a Wilson/Gaussian comparison assumption.
-/
def literalSU3RestrictedGaussianFloorData.of_good_fibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hmass : 0 <
      ((su3CollarInternalHaar L x₀ R)
        (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal) :
    LiteralSU3RestrictedGaussianFloorData x₀ R β r u_col u_ext :=
  { beta_nonneg := hβ
    radius_nonneg := hr
    chart_mass_pos := hmass
    action_upper_constant :=
      48 * β * (R + 3 : ℝ) ^ 4 * r ^ 2 + 12 * β * (L ^ 4 : ℝ)
    action_upper := by
      intro u_in hu
      exact su3CollarGaussianAction_upper_on_good_fibre
        x₀ R hβ hr u_col u_ext u_in hu }

theorem LiteralSU3RestrictedGaussianFloorData.denominator_floor
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β r : ℝ} {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3RestrictedGaussianFloorData x₀ R β r u_col u_ext) :
    0 < Real.exp (-source.action_upper_constant) *
        ((su3CollarInternalHaar L x₀ R)
          (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal ∧
      Real.exp (-source.action_upper_constant) *
          ((su3CollarInternalHaar L x₀ R)
            (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal ≤
        ∫ u_in, literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
          ((su3CollarInternalHaar L x₀ R).restrict
            (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)) := by
  let μ := (su3CollarInternalHaar L x₀ R).restrict
    (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)
  have hconst : Integrable
      (fun _ : SU3CollarInternalNonTreeIndex L x₀ R =>
        Real.exp (-source.action_upper_constant)) μ :=
    integrable_const _
  have hw : Integrable
      (fun u_in => literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in) μ :=
    literalSU3CollarGaussianWeight_integrable_on_good_fibre
      x₀ R source.beta_nonneg u_col u_ext r
  have hle : ∀ᵐ u_in ∂μ,
      Real.exp (-source.action_upper_constant) ≤
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in := by
    filter_upwards [ae_restrict_mem
      (measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)]
      with u_in hu
    exact Real.exp_le_exp.mpr (neg_le_neg
      (source.action_upper u_in hu))
  have hint := integral_mono_ae hconst hw hle
  have hmass : μ Set.univ =
      (su3CollarInternalHaar L x₀ R)
        (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) := by
    simp [μ]
  have hleft :
      (∫ _u_in, Real.exp (-source.action_upper_constant) ∂μ) =
      Real.exp (-source.action_upper_constant) *
        ((su3CollarInternalHaar L x₀ R)
          (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal := by
    rw [integral_const, hmass]
    simp [MeasureTheory.Measure.real_def, smul_eq_mul]
  constructor
  · exact mul_pos (Real.exp_pos _) source.chart_mass_pos
  · rw [← hleft]
    exact hint

/-! ## The normalized numerical gate

The next theorem is the exact scalar bridge needed by the RG consumer.  It
does not choose the Gaussian radius or the Wilson trajectory.  Those choices
must still provide the displayed local floor and error comparison.  Once they
do, the strict contraction follows by ordered-field arithmetic.
-/

theorem literalSU3CollarNormalizedErrorConstant_lt_one_of_local_floor
    (L R : ℕ) {β r M δ ε z : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hz : 0 < z)
    (hfloor : z ≤ literalSU3CollarDenominatorFloor L β)
    (herr : literalSU3CollarWeightErrorConstant R β r ≤ ε)
    (hε : 0 ≤ ε)
    (hgate : 2 * M * δ + 2 * M * ε / z < 1) :
    literalSU3CollarNormalizedErrorConstant L R β r M δ < 1 := by
  have hD : 0 < literalSU3CollarDenominatorFloor L β :=
    literalSU3CollarDenominatorFloor_pos L β
  have hratio :
      literalSU3CollarWeightErrorConstant R β r /
          literalSU3CollarDenominatorFloor L β ≤ ε / z := by
    calc
      literalSU3CollarWeightErrorConstant R β r /
          literalSU3CollarDenominatorFloor L β ≤
          ε / literalSU3CollarDenominatorFloor L β :=
        div_le_div_of_nonneg_right herr hD.le
      _ ≤ ε / z := by
        apply (div_le_div_iff₀ hD hz).2
        exact mul_le_mul_of_nonneg_left hfloor hε
  unfold literalSU3CollarNormalizedErrorConstant
  nlinarith

theorem literalSU3CollarContractionQ_lt_one_of_local_floor
    (L R : ℕ) {β r M δ ε z : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hz : 0 < z)
    (hfloor : z ≤ literalSU3CollarDenominatorFloor L β)
    (herr : literalSU3CollarWeightErrorConstant R β r ≤ ε)
    (hε : 0 ≤ ε)
    (hgate : 2 * M * δ + 2 * M * ε / z < 1) :
    literalSU3CollarContractionQ L R β r M δ < 1 := by
  exact literalSU3Collar_concrete_Q_lt_one L R β r M δ
    (literalSU3CollarNormalizedErrorConstant_lt_one_of_local_floor
      L R hM hδ hβ hr hz hfloor herr hε hgate)

/-! ## Selected-fibre mass and the numerical scalar gate

The chart-good fibre is not a product ball for arbitrary collar data: a bad
boundary link makes the fibre empty.  The source below therefore takes the
selected Wilson collar witness as an explicit subset inclusion.  This is the
same-object condition needed by the physical trajectory and avoids replacing
the gauge-fixed fibre by an unrelated unconstrained product chart.
-/

noncomputable def literalSU3CollarProductChartBall
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (s : ℝ) : Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Set.univ.pi (fun _ => su3ClassCostBall s)

theorem literalSU3CollarProductChartBall_mass_pos
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {s : ℝ} (hs : 0 < s) :
    0 < ((su3CollarInternalHaar L x₀ R)
      (literalSU3CollarProductChartBall x₀ R s)).toReal := by
  classical
  let μ : Measure SU3Matrix :=
    (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)
  have hball : 0 < μ (su3ClassCostBall s) := by
    simpa [μ] using su3_class_cost_ball_haar_pos hs
  have hball_real : 0 < (μ (su3ClassCostBall s)).toReal := by
    simpa [μ] using su3_class_cost_ball_haar_toReal_pos hs
  have hprod_ne_top :
      (∏ _ : SU3CollarInternalNonTreeIndex L x₀ R,
        μ (su3ClassCostBall s)) ≠ ⊤ := by
    exact ENNReal.prod_ne_top (fun _ _ => MeasureTheory.measure_ne_top μ _)
  unfold literalSU3CollarProductChartBall su3CollarInternalHaar
  rw [MeasureTheory.Measure.pi_pi]
  rw [ENNReal.toReal_prod]
  simp only [Finset.prod_const]
  exact pow_pos hball_real (Fintype.card (SU3CollarInternalNonTreeIndex L x₀ R))

theorem literalSU3CollarChartGoodFibre_mass_lower_bound
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {r s : ℝ} (hs : 0 < s)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hselected :
      literalSU3CollarProductChartBall x₀ R s ⊆
        literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    0 < ((su3CollarInternalHaar L x₀ R)
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal := by
  have hball := literalSU3CollarProductChartBall_mass_pos x₀ R hs
  have hmono :
      (su3CollarInternalHaar L x₀ R)
          (literalSU3CollarProductChartBall x₀ R s) ≤
        (su3CollarInternalHaar L x₀ R)
          (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :=
    MeasureTheory.measure_mono hselected
  have hreal := ENNReal.toReal_mono
    (MeasureTheory.measure_ne_top (su3CollarInternalHaar L x₀ R) _) hmono
  exact lt_of_lt_of_le hball hreal

/- A boundary failure is a genuine obstruction, not a missing Haar argument. -/
theorem literalSU3CollarChartGoodFibre_empty_of_bad_boundary
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) (r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hbad : ∃ x μ, IsCubeLink x₀ (R + 2) x μ ∧
      ¬ IsCollarInternalCubeLink x₀ R x μ ∧
      ¬ (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) x μ ∈
            su3ClassCostBall ((1 : ℝ) / 6) ∧
        ‖su3ToOp (su3HermMatrix (literalSU3ChartLog
          (su3CubeTreeGaugeLinks x₀ (R + 2)
            (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) x μ)))‖ ≤ r)) :
    literalSU3CollarChartGoodFibre x₀ R r u_col u_ext = ∅ := by
  ext u_in
  constructor
  · intro hu
    obtain ⟨x, μ, hcube, hnot, hbad'⟩ := hbad
    have hfixed := su3_collar_insertOnes_eq_tree_gauge_fixed
      hRL x₀ u_in u_col u_ext
    have hfixed' := su3_collar_insertOnes_eq_tree_gauge_fixed
      hRL x₀ (fun _ => 1) u_col u_ext
    have hsame := su3CollarInsertOnes_eq_on_nonInternal
      x₀ R u_in (fun _ => 1) u_col u_ext hnot
    have hEq :
        su3CubeTreeGaugeLinks x₀ (R + 2)
            (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ =
          su3CubeTreeGaugeLinks x₀ (R + 2)
            (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) x μ := by
      rw [hfixed, hfixed', hsame]
    apply (hbad' (by
      rw [← hEq]
      exact hu x μ hcube)).elim
  · intro hu
    exact hu.elim

private theorem literalSU3ChartLog_one_eq_zero :
    literalSU3ChartLog (1 : SU3Matrix) = 0 := by
  have hball : (1 : SU3Matrix) ∈ su3ClassCostBall ((1 : ℝ) / 6) := by
    change su3ClassCost (1 : SU3Matrix) < 1 / 6
    rw [su3_class_cost_one]
    norm_num
  have hlog : su3LogCoords (1 : SU3Matrix) = 0 := by
    have h0_chart : su3ExpChart (0 : Fin 8 → ℝ) = 1 := by
      apply Subtype.ext
      apply su3ToOp.injective
      have h0 : Complex.I • su3ToOp (su3HermMatrix (0 : Fin 8 → ℝ)) = 0 := by
        rw [map_zero, map_zero]
        ext x
        simp
      change su3ToOp (su3ToOp.symm
        (NormedSpace.exp (Complex.I • su3ToOp (su3HermMatrix 0)))) =
        su3ToOp (1 : Matrix (Fin 3) (Fin 3) ℂ)
      rw [StarAlgEquiv.apply_symm_apply, h0, NormedSpace.exp_zero, map_one]
    have hnorm0 : ‖su3ToOp (su3HermMatrix (0 : Fin 8 → ℝ))‖ < Real.pi := by
      rw [map_zero, map_zero, norm_zero]
      exact Real.pi_pos
    simpa [h0_chart] using su3_logCoords_su3ExpChart_eq hnorm0
  simp [literalSU3ChartLog, hball, hlog]

/-! The selected collar event is a source-native boundary condition.  It is
strong enough to control every non-internal link, while the product ball
controls the internal links.  No fixed arbitrary exterior fibre is used. -/
theorem goodCollar_productBall_subset_chartFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {β r s : ℝ}
    (hs : 0 < s) (hsle : s ≤ 1 / 6) (hr : 0 ≤ r)
    (hlog : (Real.pi / 2) * Real.sqrt (6 * s) ≤ r)
    (hboundary : su3GaussianScaleRadius (R + 2) β ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hcol : u_col ∈ su3CollarSmallFieldColSet L x₀ R β) :
    literalSU3CollarProductChartBall x₀ R s ⊆
      literalSU3CollarChartGoodFibre x₀ R r u_col u_ext := by
  intro u_in hu_in x μ hcube
  have hfixed := su3_collar_insertOnes_eq_tree_gauge_fixed
    hRL x₀ u_in u_col u_ext
  by_cases hinternal : IsCollarInternalCubeLink x₀ R x μ
  · by_cases htree : IsCubeTreeEdge x₀ (R + 2) x μ
    · have hvalue :
          su3CollarInsertOnes x₀ R u_in u_col u_ext x μ = 1 := by
        dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes]
        simp [htree]
      rw [hfixed]
      rw [hvalue]
      refine ⟨?_, ?_⟩
      · exact by
          change su3ClassCost (1 : SU3Matrix) < 1 / 6
          rw [su3_class_cost_one]
          norm_num
      · rw [literalSU3ChartLog_one_eq_zero]
        simp [hr]
    · let e : SU3CubeNonTreeIndex L x₀ (R + 2) := ⟨(x, μ), htree⟩
      let ei : SU3CollarInternalNonTreeIndex L x₀ R := ⟨e, hinternal⟩
      have hvalue :
          su3CollarInsertOnes x₀ R u_in u_col u_ext x μ = u_in ei := by
        dsimp [ei, e, su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes,
          su3CollarSplitCombine]
        simp [htree, hinternal]
      have hball : u_in ei ∈ su3ClassCostBall s := (Set.mem_pi.mp hu_in) ei
      have hop := (su3_logCoords_op_norm_bounds_of_ball hball).2
      rw [hfixed, hvalue]
      refine ⟨lt_of_lt_of_le hball hsle, ?_⟩
      · rw [show literalSU3ChartLog (u_in ei) = su3LogCoords (u_in ei) by
          simp [literalSU3ChartLog, hball]]
        exact hop.trans hlog
  · have hsame := su3CollarInsertOnes_eq_on_nonInternal
      x₀ R u_in (fun _ => 1) u_col u_ext hinternal
    have hfixed_one := su3_collar_insertOnes_eq_tree_gauge_fixed
      hRL x₀ (fun _ => 1) u_col u_ext
    rw [hfixed, hsame, hfixed_one]
    by_cases htree : IsCubeTreeEdge x₀ (R + 2) x μ
    · simp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, htree,
        literalSU3ChartLog_one_eq_zero, hr]
    · have hcol_idx :
          (⟨⟨(x, μ), htree⟩, hcube, hinternal⟩ :
            SU3CollarBoundaryNonTreeIndex L x₀ R) := by
        exact ⟨⟨(x, μ), htree⟩, hcube, hinternal⟩
      have hpred := (Set.mem_pi.mp hcol) hcol_idx
      dsimp [su3CollarSmallFieldLinkPred] at hpred
      have hball :
          su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext x μ ∈
            su3ClassCostBall ((1 : ℝ) / 6) := by
        dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes,
          su3CollarSplitCombine]
        simp [htree, hcube, hinternal]
        exact hpred.1
      refine ⟨hball, ?_⟩
      have hnorm :
          ‖su3ToOp (su3HermMatrix
            (su3LogCoords (su3CollarInsertOnes x₀ R (fun _ => 1)
              u_col u_ext x μ)))‖ ≤
            su3GaussianScaleRadius (R + 2) β := by
        dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes,
          su3CollarSplitCombine]
        simp [htree, hcube, hinternal]
        exact hpred.2.1
      have hlog_eq :
          literalSU3ChartLog
            (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext x μ) =
          su3LogCoords
            (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext x μ) := by
        simp [literalSU3ChartLog, hball]
      rw [hlog_eq]
      exact hnorm.trans hboundary

theorem goodCollar_productBall_subset_chartFibre_gaussian
    {L : ℕ} [NeZero L] (hEven : Even L)
    (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta (R + 2) δ ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hcol : u_col ∈ su3CollarSmallFieldColSet L x₀ R β) :
    let r := su3GaussianScaleRadius (R + 2) β
    let s := min (1 / 6 : ℝ) ((2 * r / Real.pi) ^ 2 / 6)
    literalSU3CollarProductChartBall x₀ R s ⊆
      literalSU3CollarChartGoodFibre x₀ R r u_col u_ext := by
  let r : ℝ := su3GaussianScaleRadius (R + 2) β
  let s : ℝ := min (1 / 6 : ℝ) ((2 * r / Real.pi) ^ 2 / 6)
  have hr : 0 < r := by
    dsimp [r]
    exact su3_gaussian_scale_radius_pos (R + 2)
      ((su3_gaussian_cube_beta_ge_two (R + 2) δ).trans hβ)
  have hs : 0 < s := by
    dsimp [s]
    apply lt_min (by norm_num)
    positivity
  have hsle : s ≤ 1 / 6 := by dsimp [s]; exact min_le_left _ _
  have hlog : (Real.pi / 2) * Real.sqrt (6 * s) ≤ r := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs2 : s ≤ (2 * r / Real.pi) ^ 2 / 6 := by
      dsimp [s]
      exact min_le_right _ _
    have hnonneg : 0 ≤ 2 * r / Real.pi := by positivity
    have hsroot : Real.sqrt (6 * s) ≤ 2 * r / Real.pi := by
      apply (Real.sqrt_le_iff).2
      constructor
      · positivity
      · nlinarith
    dsimp [r]
    calc
      (Real.pi / 2) * Real.sqrt (6 * s) ≤
          (Real.pi / 2) * (2 * r / Real.pi) :=
        mul_le_mul_of_nonneg_left hsroot (by positivity)
      _ = r := by field_simp [ne_of_gt Real.pi_pos]
  exact goodCollar_productBall_subset_chartFibre x₀ R hRL hs hsle hr.le hlog
    (le_rfl) u_col u_ext hcol

theorem literalSU3CollarChartGoodFibre_gaussian_mass_pos
    {L : ℕ} [NeZero L] (hEven : Even L)
    (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta (R + 2) δ ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hcol : u_col ∈ su3CollarSmallFieldColSet L x₀ R β) :
    0 < ((su3CollarInternalHaar L x₀ R)
      (literalSU3CollarChartGoodFibre x₀ R
        (su3GaussianScaleRadius (R + 2) β) u_col u_ext)).toReal := by
  have hr : 0 < su3GaussianScaleRadius (R + 2) β :=
    su3_gaussian_scale_radius_pos (R + 2)
      ((su3_gaussian_cube_beta_ge_two (R + 2) δ).trans hβ)
  let s : ℝ := min (1 / 6 : ℝ)
    ((2 * su3GaussianScaleRadius (R + 2) β / Real.pi) ^ 2 / 6)
  have hs : 0 < s := by
    dsimp [s]
    apply lt_min (by norm_num)
    positivity
  apply literalSU3CollarChartGoodFibre_mass_lower_bound x₀ R hs u_col u_ext
  simpa [s] using goodCollar_productBall_subset_chartFibre_gaussian
    hEven x₀ R hRL hδ hβ u_col u_ext hcol

theorem literalSU3CollarNormalizedErrorConstant_uniform_lt_one
    (L R : ℕ) {β r M δ ε z : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hz : 0 < z)
    (hfloor : z ≤ literalSU3CollarDenominatorFloor L β)
    (herr : literalSU3CollarWeightErrorConstant R β r ≤ ε)
    (hε : 0 ≤ ε)
    (hδsmall : δ ≤ 1 / (8 * max M 1))
    (hεsmall : ε ≤ z / (8 * max M 1)) :
    literalSU3CollarNormalizedErrorConstant L R β r M δ < 1 := by
  have hB : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hMle : M ≤ max M 1 := le_max_left M 1
  have hδterm : 2 * M * δ ≤ (1 : ℝ) / 4 := by
    have h1 : M * δ ≤ max M 1 * δ :=
      mul_le_mul_of_nonneg_right hMle hδ
    have h2 : max M 1 * δ ≤ max M 1 * (1 / (8 * max M 1)) :=
      mul_le_mul_of_nonneg_left hδsmall hB.le
    have h3 : max M 1 * (1 / (8 * max M 1)) = (1 : ℝ) / 8 := by
      field_simp [ne_of_gt hB]
    nlinarith
  have hquot : ε / z ≤ (1 : ℝ) / (8 * max M 1) := by
    apply (div_le_iff₀ hz).2
    calc
      ε ≤ z / (8 * max M 1) := hεsmall
      _ = ((1 : ℝ) / (8 * max M 1)) * z := by ring
  have hεterm : 2 * M * ε / z ≤ (1 : ℝ) / 4 := by
    have h1 : M * (ε / z) ≤ max M 1 * (ε / z) :=
      mul_le_mul_of_nonneg_right hMle (div_nonneg hε hz.le)
    have h2 : max M 1 * (ε / z) ≤
        max M 1 * (1 / (8 * max M 1)) :=
      mul_le_mul_of_nonneg_left hquot hB.le
    have h3 : max M 1 * (1 / (8 * max M 1)) = (1 : ℝ) / 8 := by
      field_simp [ne_of_gt hB]
    nlinarith
  apply literalSU3CollarNormalizedErrorConstant_lt_one_of_local_floor
    L R hM hδ hβ hr hz hfloor herr hε
  nlinarith

/-! ## An explicit finite Wilson/Gaussian error scale

The radius below is chosen from the already available local denominator
floor.  Thus the cubic Wilson remainder is made small by ordered-field
arithmetic; no arbitrary fixed boundary fibre is identified with a product
chart.  The selected-collar inclusion above supplies that separate
same-object hypothesis. -/

noncomputable def literalSU3CollarErrorRadius
    (R : ℕ) (β M z : ℝ) : ℝ :=
  min 1 (z / (48 * max M 1 * (R + 3 : ℝ) ^ 4 * β *
    su3FourFactorProdConst 1))

theorem literalSU3CollarErrorRadius_pos
    (R : ℕ) {β M z : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) (hz : 0 < z) :
    0 < literalSU3CollarErrorRadius R β M z := by
  unfold literalSU3CollarErrorRadius
  apply lt_min (by norm_num)
  have hC : 0 < su3FourFactorProdConst 1 := by
    unfold su3FourFactorProdConst
    positivity
  positivity

theorem literalSU3CollarWeightErrorConstant_at_errorRadius
    (R : ℕ) {β M z : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) (hz : 0 < z) :
    literalSU3CollarWeightErrorConstant R β
        (literalSU3CollarErrorRadius R β M z) ≤
      z / (8 * max M 1) := by
  let A : ℝ := z / (48 * max M 1 * (R + 3 : ℝ) ^ 4 * β *
    su3FourFactorProdConst 1)
  let r : ℝ := literalSU3CollarErrorRadius R β M z
  have hC : 0 < su3FourFactorProdConst 1 := by
    unfold su3FourFactorProdConst
    positivity
  have hB : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hR : 0 < (R + 3 : ℝ) ^ 4 := by positivity
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hr0 : 0 ≤ r := (literalSU3CollarErrorRadius_pos R hβ hM hz).le
  have hr1 : r ≤ 1 := by
    dsimp [r, literalSU3CollarErrorRadius]
    exact min_le_left _ _
  have hrA : r ≤ A := by
    dsimp [r, literalSU3CollarErrorRadius, A]
    exact min_le_right _ _
  have hr3 : r ^ 3 ≤ A := by
    by_cases hA1 : A ≤ 1
    · have hre : r = A := by
        dsimp [r, literalSU3CollarErrorRadius]
        exact min_eq_right hA1
      rw [hre]
      have h1mA : 0 ≤ 1 - A := sub_nonneg.mpr hA1
      have h1pA : 0 ≤ 1 + A := by linarith
      have hprod : 0 ≤ A * (1 - A) * (1 + A) :=
        mul_nonneg (mul_nonneg hA.le h1mA) h1pA
      nlinarith
    · have h1A : 1 ≤ A := le_of_not_ge hA1
      have hre : r = 1 := by
        dsimp [r, literalSU3CollarErrorRadius]
        exact min_eq_left h1A
      rw [hre]
      exact h1A
  have hCmono : su3FourFactorProdConst r ≤ su3FourFactorProdConst 1 :=
    su3_fourFactorProdConst_mono hr0 hr1
  unfold literalSU3CollarWeightErrorConstant
  have hcoef : 0 ≤ 6 * (R + 3 : ℝ) ^ 4 * β := by positivity
  calc
    6 * (R + 3 : ℝ) ^ 4 * β *
        (su3FourFactorProdConst r * r ^ 3) ≤
      6 * (R + 3 : ℝ) ^ 4 * β *
        (su3FourFactorProdConst 1 * r ^ 3) := by
          gcongr
    _ ≤ 6 * (R + 3 : ℝ) ^ 4 * β *
        (su3FourFactorProdConst 1 * A) := by
          gcongr
    _ = z / (8 * max M 1) := by
      dsimp [A]
      field_simp [ne_of_gt hB, ne_of_gt hR, ne_of_gt hβ, ne_of_gt hC] <;> ring

theorem literalSU3CollarNormalizedErrorConstant_at_errorRadius_lt_one
    (L R : ℕ) {β M δ z : ℝ}
    (hβ : 0 < β) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hz : 0 < z)
    (hfloor : z ≤ literalSU3CollarDenominatorFloor L β)
    (hδsmall : δ ≤ 1 / (8 * max M 1)) :
    literalSU3CollarNormalizedErrorConstant L R β
        (literalSU3CollarErrorRadius R β M z) M δ < 1 := by
  have hr : 0 ≤ literalSU3CollarErrorRadius R β M z :=
    (literalSU3CollarErrorRadius_pos R hβ hM hz).le
  have herr : literalSU3CollarWeightErrorConstant R β
      (literalSU3CollarErrorRadius R β M z) ≤
      z / (8 * max M 1) :=
    literalSU3CollarWeightErrorConstant_at_errorRadius R hβ hM hz
  apply literalSU3CollarNormalizedErrorConstant_uniform_lt_one
    L R hM hδ hβ.le hr hz hfloor herr
  · positivity
  · exact hδsmall
  · exact le_rfl

end RequestProject.YangMills
