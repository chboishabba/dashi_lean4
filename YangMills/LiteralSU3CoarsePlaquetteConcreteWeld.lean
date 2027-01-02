import Mathlib
import YangMills.LiteralSU3CoarsePlaquetteCollarIntegral
import YangMills.LiteralSU3CollarFixedFibreBounds
import YangMills.LiteralSU3CoarsePlaquetteCollarExtraction

/-!
# Concrete coarse plaquette and fixed-fibre extraction weld

The coarse observable is the ordered eight-link boundary product of a fixed
2-by-2 plaquette in the `(0,1)` plane.  The normalized source remains an
explicit input: this file supplies the carrier map and the typed adapter, and
does not identify a neutral-exterior chart with an arbitrary exterior fibre.
-/

noncomputable section

namespace RequestProject.YangMills

open MeasureTheory Set
open scoped BigOperators

abbrev LiteralSU3CollarCoarseFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :=
  SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix

def literalSU3CollarCoarsePlaquetteHolonomy
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : LiteralSU3CollarCoarseFibre x₀ R) : SU3Matrix :=
  let U := su3CollarInsertOnes x₀ R u_in u_col u_ext
  let xμ := fourDimensionalShift x₀ 0
  let xν := fourDimensionalShift x₀ 1
  let x2μ := fourDimensionalShift xμ 0
  let x2ν := fourDimensionalShift xν 1
  let xμν := fourDimensionalShift xμ 1
  let xμ2ν := fourDimensionalShift xμν 1
  let x2μν := fourDimensionalShift x2μ 1
  U x₀ 0 * U xμ 0 * U x2μ 1 * U x2μν 1 *
    (U xμ2ν 0)⁻¹ * (U x2ν 0)⁻¹ * (U xν 1)⁻¹ * (U x₀ 1)⁻¹

theorem measurable_literalSU3CollarCoarsePlaquetteHolonomy
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in =>
      literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext u_in) := by
  let U := fun u_in => su3CollarInsertOnes x₀ R u_in u_col u_ext
  have hU : Measurable U :=
    measurable_literalSU3CollarInsertOnes_internal x₀ R u_col u_ext
  have hlink : ∀ (x : FourDimensionalTorusSite L) (μ : Fin 4),
      Measurable (fun u_in => U u_in x μ) := by
    intro x μ
    exact (measurable_pi_apply μ).comp ((measurable_pi_apply x).comp hU)
  dsimp [literalSU3CollarCoarsePlaquetteHolonomy]
  exact (((((((hlink x₀ 0).mul (hlink (fourDimensionalShift x₀ 0) 0)).mul
      (hlink (fourDimensionalShift (fourDimensionalShift x₀ 0) 0) 1)).mul
      (hlink (fourDimensionalShift
        (fourDimensionalShift (fourDimensionalShift x₀ 0) 0) 1) 1)).mul
      (hlink (fourDimensionalShift (fourDimensionalShift
        (fourDimensionalShift x₀ 0) 1) 1) 0).inv).mul
      (hlink (fourDimensionalShift (fourDimensionalShift x₀ 1) 1) 0).inv).mul
      (hlink (fourDimensionalShift x₀ 1) 1).inv).mul (hlink x₀ 1).inv)

theorem literalSU3CollarCoarsePlaquetteHolonomy_observable_abs_le_two
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : LiteralSU3CollarCoarseFibre x₀ R) :
    |literalSU3CoarsePlaquetteObservable
        (literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext u_in)| ≤ 2 :=
  literalSU3CoarsePlaquetteObservable_abs_le_two _

/-! A selected exterior fibre and the neutral-exterior fibre have the same
tree-gauge chart coordinates on the enlarged cube.  This is the missing
same-object bridge needed to reuse the already proved local Wilson/Gaussian
weight estimate on the actual fixed fibre. -/
theorem literalSU3CollarChartGoodFibre_subset_literalSU3CollarGoodFiber
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {r : ℝ}
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hu : u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    u_in ∈ literalSU3CollarGoodFiber x₀ R r u_col := by
  intro x μ hcube
  have hfixed := su3_collar_insertOnes_eq_tree_gauge_fixed
    hRL x₀ u_in u_col u_ext
  have hfixed' := su3_collar_insertOnes_eq_tree_gauge_fixed
    hRL x₀ u_in u_col (fun _ => 1)
  have hraw := su3CollarInsertOnes_eq_on_cube_public
    x₀ R u_in u_col u_ext (fun _ => 1) hcube
  have hEq :
      su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ =
        su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) x μ := by
    rw [hfixed, hfixed']
    exact hraw
  have h := hu x μ hcube
  have hball :
      su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) x μ ∈
        su3ClassCostBall ((1 : ℝ) / 6) := by
    rw [← hEq]
    exact h.1
  have hlog : literalSU3ChartLog
      (su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ) =
      su3LogCoords
        (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ) := by
    simp [literalSU3ChartLog, Set.indicator_of_mem h.1]
  have hnorm :
      ‖su3ToOp (su3HermMatrix (su3LogCoords
        (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) x μ)))‖ ≤ r := by
    rw [← hEq]
    simpa [hlog] using h.2
  exact ⟨hball, hnorm⟩

theorem literalSU3CollarChartGoodFibre_indicator_weight_error
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :
    |(literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in -
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in| ≤
      literalSU3CollarWeightErrorConstant R β r := by
  by_cases hu : u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  · have hneutral := literalSU3CollarChartGoodFibre_subset_literalSU3CollarGoodFiber
      x₀ R hRL u_col u_ext u_in hu
    simpa [Set.indicator_of_mem hu] using
      literalSU3Collar_good_fiber_pointwise_error hRL x₀ hβ hr u_col u_ext u_in hneutral
  · simp [Set.indicator_of_notMem hu]

theorem literalSU3CollarFullWilsonGoodFibreFloor_of_internal_floor
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r zW : ℝ} (hβ : 0 ≤ β) (hzW : 0 < zW)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hfloor : zW ≤ ∫ u_in,
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (fun u => Real.exp (-(su3CollarInAction L x₀ R
          (su3CollarInsertOnes x₀ R u u_col u_ext) β))) u_in ∂
        (su3CollarInternalHaar L x₀ R)) :
    let c := Real.exp (-(su3CollarRestAction L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
    0 < c * zW ∧ c * zW ≤ ∫ u_in,
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R) := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let c := Real.exp (-(su3CollarRestAction L x₀ R
    (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u => Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u u_col u_ext) β))
  have hc : 0 < c := by
    dsimp [c]
    exact Real.exp_pos _
  have hfac : ∀ u, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u = c * w u := by
    intro u
    unfold literalSU3CollarWilsonWeight
    rw [su3_collar_action_split L x₀ R]
    rw [su3_collar_restAction_indep_in L x₀ R u (fun _ => 1) u_col u_ext β]
    simp only [neg_add, Real.exp_add]
    rfl
  have hmul :
      (∫ u, G.indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂μ) =
        c * (∫ u, G.indicator w u ∂μ) := by
    calc
      (∫ u, G.indicator
          (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂μ) =
          ∫ u, c * (G.indicator w u) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with u
            by_cases hu : u ∈ G
            · simp [Set.indicator_of_mem hu, hfac u]
            · simp [Set.indicator_of_notMem hu]
      _ = c * (∫ u, G.indicator w u ∂μ) := by
        rw [MeasureTheory.integral_const_mul]
  have hfloor' : zW ≤ ∫ u, G.indicator w u ∂μ := by
    simpa [μ, G, w] using hfloor
  dsimp [c]
  refine ⟨hc.mul_pos hzW, ?_⟩
  rw [hmul]
  exact mul_le_mul_of_nonneg_left hfloor' hc.le

theorem literalSU3CollarFullGaussianGoodFibreFloor_of_restricted_floor
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β r : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3RestrictedGaussianFloorData
      x₀ R β r u_col u_ext) :
    let μ := su3CollarInternalHaar L x₀ R
    let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
    0 < Real.exp (-source.action_upper_constant) * (μ G).toReal ∧
      Real.exp (-source.action_upper_constant) * (μ G).toReal ≤
        ∫ u_in, G.indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂μ := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  have hfloor := source.denominator_floor
  have hG : MeasurableSet G := by
    exact measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  have htrans :
      (∫ u_in, literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
        (μ.restrict G)) =
      ∫ u_in, G.indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂μ := by
    rw [MeasureTheory.integral_indicator hG]
  refine ⟨?_, ?_⟩
  · simpa [μ, G] using hfloor.1
  · rw [← htrans]
    simpa [μ, G] using hfloor.2

/-! The Bochner layer is now a reusable constructor.  It derives the two
observable-weight integrals and the Gaussian normalized-numerator bound from
measurability and boundedness; only the branch estimates themselves remain
physical inputs. -/
def literalSU3CollarNormalizedSource_of_bocher_branch_data
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (hFmeas : Measurable F)
    {r M δ ε : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hF : ∀ u_in, |F u_in| ≤ M)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (hZq : 0 < ∫ u_in,
      literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
        (su3CollarInternalHaar L x₀ R))
    (Wbad Wgood Qbad Qgood : ℝ)
    (hWdecomp :
      (∫ u_in, F u_in * literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) =
        Wbad + Wgood)
    (hQdecomp :
      (∫ u_in, F u_in * literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) =
        Qbad + Qgood)
    (hWbad : |Wbad| ≤ M * δ) (hQbad : |Qbad| ≤ M * δ)
    (hGood : |Wgood - Qgood| ≤ ε) :
    LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext := by
  let μ := su3CollarInternalHaar L x₀ R
  have hW : Integrable
      (fun u_in => literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in) μ :=
    literalSU3CollarWilsonWeight_integrable x₀ R hβ u_col u_ext
  have hQ : Integrable
      (fun u_in => literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in) μ :=
    literalSU3CollarGaussianWeight_integrable x₀ R hβ u_col u_ext
      gaussianMeasurability
  have hFw : Integrable
      (fun u_in => F u_in * literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext u_in) μ := by
    refine Integrable.of_bound
      ((hFmeas.mul (measurable_literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext)).aestronglyMeasurable) M ?_
    filter_upwards [] with u_in
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u_in u_col u_ext)).1]
    exact mul_le_mul (hF u_in)
      (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u_in u_col u_ext)).2
      (by positivity) hM
  have hFq : Integrable
      (fun u_in => F u_in * literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in) μ := by
    refine Integrable.of_bound
      ((hFmeas.mul gaussianMeasurability.measurable).aestronglyMeasurable) M ?_
    filter_upwards [] with u_in
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (literalSU3CollarGaussianWeight_nonneg x₀ R hβ u_col u_ext u_in)]
    exact mul_le_mul (hF u_in)
      (literalSU3CollarGaussianWeight_le_one x₀ R hβ u_col u_ext u_in)
      (by positivity) hM
  have hNq : |(
      (∫ u_in, F u_in * literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in ∂μ) /
      (∫ u_in, literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in ∂μ))| ≤ M := by
    have hpoint : ∀ u_in, |F u_in *
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in| ≤
        M * literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in := by
      intro u_in
      rw [abs_mul, abs_of_nonneg
        (literalSU3CollarGaussianWeight_nonneg x₀ R hβ u_col u_ext u_in)]
      exact mul_le_mul (hF u_in) le_rfl (by positivity) hM
    have habs : |∫ u_in, F u_in * literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in ∂μ| ≤
        M * ∫ u_in, literalSU3CollarGaussianWeight
          x₀ R β u_col u_ext u_in ∂μ := by
      calc
        |∫ u_in, F u_in * literalSU3CollarGaussianWeight
            x₀ R β u_col u_ext u_in ∂μ| ≤
            ∫ u_in, |F u_in * literalSU3CollarGaussianWeight
              x₀ R β u_col u_ext u_in| ∂μ :=
          abs_integral_le_integral_abs _
        _ ≤ ∫ u_in, M * literalSU3CollarGaussianWeight
            x₀ R β u_col u_ext u_in ∂μ :=
          integral_mono hFq.norm (hQ.const_mul M)
            (Filter.Eventually.of_forall hpoint)
        _ = M * ∫ u_in, literalSU3CollarGaussianWeight
            x₀ R β u_col u_ext u_in ∂μ := by
          rw [integral_const_mul]
    rw [abs_div, abs_of_pos hZq]
    exact (div_le_iff₀ hZq).2 (by simpa [mul_comm] using habs)
  refine {
    F := F, r := r, M := M, δ := δ, ε := ε,
    hβ := hβ, hM := hM, hδ := hδ, hε := hε, hF := hF,
    gaussianMeasurability := gaussianMeasurability,
    hFw := by simpa [μ] using hFw,
    hFq := by simpa [μ] using hFq,
    hZq := by simpa [μ] using hZq,
    hNq := by simpa [μ] using hNq,
    Wbad := Wbad, Wgood := Wgood, Qbad := Qbad, Qgood := Qgood,
    hWdecomp := by simpa [μ] using hWdecomp,
    hQdecomp := by simpa [μ] using hQdecomp,
    hWbad := hWbad, hQbad := hQbad, hGood := hGood }

def literalSU3CoarsePlaquetteCollarIntegralData_of_normalized
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext)
    (hobservable : ∀ u_in,
      source.F u_in = literalSU3CoarsePlaquetteObservable
        (literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext u_in)) :
    LiteralSU3CoarsePlaquetteCollarIntegralData x₀ R β u_col u_ext :=
  { W_coarse := literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext
    normalized := source
    observable_eq := hobservable }

def literalSU3CoarsePlaquetteCollarExtractionSource_of_normalized
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) (c_ext : ℝ) :
    LiteralSU3CoarsePlaquetteCollarExtractionSource x₀ R β u_col u_ext :=
  { comparison := source
    Cproj := |c_ext|
    Cproj_nonneg := abs_nonneg _
    extraction := LinearMap.mulLeft ℝ c_ext
    extraction_bound := by
      intro x
      simp [abs_mul] }

theorem literalSU3CoarsePlaquetteCollarExtractionSource_of_normalized_remainder_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) (c_ext : ℝ) :
    |(literalSU3CoarsePlaquetteCollarExtractionSource_of_normalized
        source c_ext).remainder| ≤
      2 * |c_ext| * source.errorConstant := by
  exact (literalSU3CoarsePlaquetteCollarExtractionSource_of_normalized
    source c_ext).remainder_bound

/-! The already-proved cube coverage theorem has a useful exported
contrapositive on the actual assembled collar field.  This is a Wilson/action
gap, not yet a quadratic-action gap: the latter needs a separate comparison
between class cost and the logarithmic plaquette curvature. -/

theorem literalSU3CollarChartGoodFibre_not_mem_imp_bad_plaquette
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {r : ℝ} (hr : 0 < r)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hnot : u_in ∉ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    ∃ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
      su3CollarCubeEpsilon R r ≤
        su3ClassCost (fourDimensionalPlaquette
          (su3CollarInsertOnes x₀ R u_in u_col u_ext)
          p.1 p.2.1 p.2.2) := by
  by_contra hnone
  push_neg at hnone
  exact hnot (su3CollarChartGoodFibre_of_all_cube_plaquettes_small
    x₀ R hRL hr u_in u_col u_ext hnone)

/-! ## Chart-truncated Gaussian reference

The literal Gaussian density is positive on the whole compact fibre.  The
following reference therefore keeps the chart restriction explicit instead
of silently identifying it with the full Gaussian density used by
`LiteralSU3CollarNormalizedSource`. -/

noncomputable def literalSU3CollarChartTruncatedGaussianWeight
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (r : ℝ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) : ℝ :=
  (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
    (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in

theorem measurable_literalSU3CollarChartTruncatedGaussianWeight
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) (β r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in =>
      literalSU3CollarChartTruncatedGaussianWeight
        x₀ R β u_col u_ext r u_in) := by
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let chartWeight := fun u_in => Real.exp (-(
    literalSU3ChartCubeQuadAction x₀ (R + 2)
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) β +
    su3CollarRestAction L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
  have hG : MeasurableSet G := by
    exact measurableSet_literalSU3CollarChartGoodFibre
      x₀ R r u_col u_ext
  have hchart : Measurable (fun u_in =>
      literalSU3ChartCubeQuadAction x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β) :=
    measurable_literalSU3CollarChartCubeQuadAction
      x₀ R β u_col u_ext
  have hchartWeight : Measurable chartWeight := by
    dsimp [chartWeight]
    exact Real.measurable_exp.comp (hchart.add measurable_const).neg
  have heq : (fun u_in =>
      literalSU3CollarChartTruncatedGaussianWeight
        x₀ R β u_col u_ext r u_in) = G.indicator chartWeight := by
    funext u_in
    by_cases hu : u_in ∈ G
    · have hcoverage := literalSU3CollarChartGoodFibre_coverage
        x₀ R r u_col u_ext u_in hu
      have haction := literalSU3ChartCubeQuadAction_eq_of_coverage
        x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β hcoverage
      simp only [literalSU3CollarChartTruncatedGaussianWeight,
        Set.indicator_of_mem hu, G]
      unfold literalSU3CollarGaussianWeight
      dsimp [chartWeight]
      rw [haction]
    · simp [literalSU3CollarChartTruncatedGaussianWeight,
        Set.indicator_of_notMem hu, G, chartWeight]
  rw [heq]
  exact hchartWeight.indicator hG

theorem literalSU3CollarChartTruncatedGaussianWeight_bad_indicator_eq_zero
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    ((literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)ᶜ).indicator
        (literalSU3CollarChartTruncatedGaussianWeight x₀ R β u_col u_ext r) =
      0 := by
  funext u_in
  by_cases hu : u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  · simp [Set.indicator_of_notMem hu, literalSU3CollarChartTruncatedGaussianWeight]
  · simp [Set.indicator_of_mem hu, literalSU3CollarChartTruncatedGaussianWeight]

theorem literalSU3CollarChartTruncatedGaussianWeight_good_indicator_eq
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarChartTruncatedGaussianWeight x₀ R β u_col u_ext r) =
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) := by
  funext u_in
  by_cases hu : u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  · simp [Set.indicator_of_mem hu, literalSU3CollarChartTruncatedGaussianWeight]
  · simp [Set.indicator_of_notMem hu, literalSU3CollarChartTruncatedGaussianWeight]

theorem literalSU3CollarChartTruncatedGaussianWeight_bad_integral_eq_zero
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    ∫ u_in, ((literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)ᶜ).indicator
        (literalSU3CollarChartTruncatedGaussianWeight x₀ R β u_col u_ext r) u_in ∂
      (su3CollarInternalHaar L x₀ R) = 0 := by
  rw [literalSU3CollarChartTruncatedGaussianWeight_bad_indicator_eq_zero]
  simp

/-! The normalization correction used when the Wilson denominator is over the
whole fibre but the truncated reference denominator is over the good fibre. -/

theorem abs_good_full_div_sub_good_div_le
    {a zGood zBad M δ : ℝ}
    (hGood : 0 < zGood) (hBad : 0 ≤ zBad) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hNum : |a| ≤ M * zGood)
    (hBadMass : zBad ≤ δ * (zGood + zBad)) :
    |a / (zGood + zBad) - a / zGood| ≤ M * δ := by
  have hFull : 0 < zGood + zBad := lt_of_lt_of_le hGood (le_add_of_nonneg_right hBad)
  have hfrac : zBad / (zGood + zBad) ≤ δ := by
    exact (div_le_iff₀ hFull).2 hBadMass
  rw [div_sub_div, abs_div, abs_mul, abs_of_pos hGood]
  have hden : 0 ≤ zGood + zBad := hFull.le
  have hmain : |a| * zBad / ((zGood + zBad) * zGood) ≤ M * δ := by
    calc
      |a| * zBad / ((zGood + zBad) * zGood) =
          (|a| / zGood) * (zBad / (zGood + zBad)) := by
            field_simp [ne_of_gt hGood, ne_of_gt hFull]
            ring
      _ ≤ M * (zBad / (zGood + zBad)) := by
        exact mul_le_mul_of_nonneg_right
          (div_le_iff₀ hGood |>.2 hNum) (div_nonneg hBad hFull.le)
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hfrac hM
  simpa [abs_sub_comm, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc,
    abs_of_nonneg hden] using hmain

theorem truncated_reference_ratio_bound_of_branch_data
    {M δ ε : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {zGood zBad a b q : ℝ}
    (hGood : 0 < zGood) (hBad : 0 ≤ zBad)
    (hBadMass : zBad ≤ δ * (zGood + zBad))
    (hNum : |a| ≤ M * zGood)
    (hBadNumerator : |b / (zGood + zBad)| ≤ M * δ)
    (hGoodRatio : |a / zGood - q| ≤ ε) :
    |b / (zGood + zBad) + a / (zGood + zBad) - q| ≤
      3 * M * δ + ε := by
  have hnorm := abs_good_full_div_sub_good_div_le
    hGood hBad hM hδ hNum hBadMass
  calc
    |b / (zGood + zBad) + a / (zGood + zBad) - q| =
        |b / (zGood + zBad) +
          (a / (zGood + zBad) - a / zGood) +
          (a / zGood - q)| := by ring_nf
    _ ≤ |b / (zGood + zBad)| +
        |a / (zGood + zBad) - a / zGood| + |a / zGood - q| := by
      calc
        _ ≤ |b / (zGood + zBad) +
            (a / (zGood + zBad) - a / zGood)| +
              |a / zGood - q| := abs_add _ _
        _ ≤ (|b / (zGood + zBad)| +
            |a / (zGood + zBad) - a / zGood|) +
              |a / zGood - q| := by
          gcongr
    _ ≤ M * δ + M * δ + ε := by
      gcongr
    _ = 2 * M * δ + ε := by ring
    _ ≤ 3 * M * δ + ε := by nlinarith

/-! A q-parameterized version of the coarse integral carrier.  The original
`LiteralSU3CoarsePlaquetteCollarIntegralData` remains the specialization for
the full quadratic Gaussian. -/

structure LiteralSU3CoarsePlaquetteCollarIntegralRefData
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (q : LiteralSU3CollarFibre x₀ R → ℝ) where
  W_coarse : LiteralSU3CollarFibre x₀ R → SU3Matrix
  normalized : LiteralSU3NormalizedWilsonFibreEstimate
    (su3CollarInternalHaar L x₀ R)
  q_eq : ∀ u_in, normalized.q u_in = q u_in
  observable_eq : ∀ u_in,
    normalized.F u_in = literalSU3CoarsePlaquetteObservable
      (W_coarse u_in)

noncomputable def LiteralSU3CoarsePlaquetteCollarIntegralRefData.wilsonExpectation
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralRefData
      x₀ R β u_col u_ext q) : ℝ :=
  (∫ u_in, source.normalized.F u_in * source.normalized.w u_in ∂
    (su3CollarInternalHaar L x₀ R)) /
  (∫ u_in, source.normalized.w u_in ∂(su3CollarInternalHaar L x₀ R))

noncomputable def LiteralSU3CoarsePlaquetteCollarIntegralRefData.refExpectation
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralRefData
      x₀ R β u_col u_ext q) : ℝ :=
  (∫ u_in, source.normalized.F u_in * source.normalized.q u_in ∂
    (su3CollarInternalHaar L x₀ R)) /
  (∫ u_in, source.normalized.q u_in ∂(su3CollarInternalHaar L x₀ R))

theorem LiteralSU3CoarsePlaquetteCollarIntegralRefData.expectation_difference_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralRefData
      x₀ R β u_col u_ext q) :
    |source.wilsonExpectation - source.refExpectation| ≤
      2 * source.normalized.M * source.normalized.δ +
        source.normalized.ε := by
  have h := source.normalized.ratio_bound (su3CollarInternalHaar L x₀ R)
  simpa [LiteralSU3CoarsePlaquetteCollarIntegralRefData.wilsonExpectation,
    LiteralSU3CoarsePlaquetteCollarIntegralRefData.refExpectation] using h

/-! The branch-normalization fields used by a truncated reference.  The first
term is the full-fibre bad Wilson contribution, the second is the correction
from the full Wilson denominator to the good-fibre denominator, and the third
is the already-controlled good-fibre ratio error. -/

theorem truncated_reference_good_branch_error_bound
    {M δ ε : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {wGood wFull qGood : ℝ}
    (hNorm : |wFull - wGood| ≤ M * δ)
    (hGood : |wGood - qGood| ≤ ε) :
    |wFull - qGood| ≤ 3 * M * δ + ε := by
  calc
    |wFull - qGood| ≤ |wFull - wGood| + |wGood - qGood| :=
      abs_sub_le _ _
    _ ≤ M * δ + ε := add_le_add hNorm hGood
    _ ≤ 3 * M * δ + ε := by nlinarith

theorem truncated_reference_bad_normalized_numerator_bound
    {M δ zBad zFull n : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hz : 0 < zFull)
    (hnum : |n| ≤ M * zBad)
    (hbad : zBad ≤ δ * zFull) :
    |n / zFull| ≤ M * δ := by
  rw [abs_div]
  have h := div_le_iff₀ hz
  apply h.mpr
  calc
    |n| ≤ M * zBad := hnum
    _ ≤ M * (δ * zFull) :=
      mul_le_mul_of_nonneg_left hbad hM
    _ = (M * δ) * zFull := by ring

theorem truncated_reference_corrected_good_branch_error_bound
    {M δ ε wFull wGood qGood : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hnorm : |wFull - wGood| ≤ M * δ)
    (hgood : |wGood - qGood| ≤ ε) :
    |wFull - qGood| ≤ M * δ + ε := by
  exact (abs_sub_le _ _).trans (add_le_add hnorm hgood)

/-! Generic assembly of the actual branch integrals.  The hypotheses are
literal integral equalities and inequalities, so this adapter does not hide a
normalization or replace a fibre by a different carrier. -/

theorem literalSU3NormalizedWilsonFibreEstimate_of_truncated_integral_data
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (F w q : X → ℝ) (G : Set X)
    {M δ ε zFull : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hF : ∀ x, |F x| ≤ M)
    (hG : MeasurableSet G)
    (hFw : Integrable (fun x => F x * w x) μ)
    (hFq : Integrable (fun x => F x * q x) μ)
    (hw : Integrable w μ) (hq : Integrable q μ)
    (hzFull : 0 < zFull)
    (hfloor : zFull ≤ ∫ x, w x ∂μ)
    (hden : zFull = ∫ x, w x ∂μ)
    (hqpos : 0 < ∫ x, q x ∂μ)
    (hNq : |(∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤ M)
    (hbadMass :
      ∫ x, Gᶜ.indicator w x ∂μ ≤
        δ * ∫ x, w x ∂μ)
    (hbadNumerator :
      |∫ x, Gᶜ.indicator (fun y => F y * w y) x ∂μ| ≤
        M * ∫ x, Gᶜ.indicator w x ∂μ)
    (hGoodNumerator :
      |∫ x, G.indicator (fun y => F y * w y) x ∂μ| ≤
        M * ∫ x, G.indicator w x ∂μ)
    (hGoodDenom : 0 < ∫ x, G.indicator w x ∂μ)
    (hGoodRatio :
      |(∫ x, G.indicator (fun y => F y * w y) x ∂μ) /
          (∫ x, G.indicator w x ∂μ) -
        (∫ x, G.indicator (fun y => F y * q y) x ∂μ) /
          (∫ x, G.indicator q x ∂μ)| ≤ ε)
    (hQbad :
      ∫ x, Gᶜ.indicator q x ∂μ = 0)
    (hQbadF :
      ∫ x, Gᶜ.indicator (fun y => F y * q y) x ∂μ = 0) :
    LiteralSU3NormalizedWilsonFibreEstimate μ := by
  let Wbad : ℝ :=
    (∫ x, Gᶜ.indicator (fun y => F y * w y) x ∂μ) /
      (∫ x, w x ∂μ)
  let Wgood : ℝ :=
    (∫ x, G.indicator (fun y => F y * w y) x ∂μ) /
      (∫ x, w x ∂μ)
  let Qbad : ℝ := 0
  let Qgood : ℝ :=
    (∫ x, G.indicator (fun y => F y * q y) x ∂μ) /
      (∫ x, G.indicator q x ∂μ)
  have hWsplit := literalSU3_integral_add_compl_indicator μ hG hFw
  have hWsplitW := literalSU3_integral_add_compl_indicator μ hG hw
  have hQsplitF := literalSU3_integral_add_compl_indicator μ hG hFq
  have hQsplit := literalSU3_integral_add_compl_indicator μ hG hq
  have hWdecomp :
      (∫ x, F x * w x ∂μ) / (∫ x, w x ∂μ) = Wbad + Wgood := by
    dsimp [Wbad, Wgood]
    rw [← hWsplit]
    ring
  have hQdecomp :
      (∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ) = Qbad + Qgood := by
    dsimp [Qbad, Qgood]
    rw [← hQsplitF, ← hQsplit]
    rw [hQbad, hQbadF]
    ring
  have hWbad : |Wbad| ≤ M * δ := by
    dsimp [Wbad]
    apply truncated_reference_bad_normalized_numerator_bound
      hM hδ hzFull hbadNumerator
    calc
      ∫ x, Gᶜ.indicator w x ∂μ ≤ δ * ∫ x, w x ∂μ := hbadMass
      _ = δ * zFull := by rw [hden]
  have hNorm :
      |(∫ x, G.indicator (fun y => F y * w y) x ∂μ) /
          (∫ x, w x ∂μ) -
        (∫ x, G.indicator (fun y => F y * w y) x ∂μ) /
          (∫ x, G.indicator w x ∂μ)| ≤ M * δ := by
    have hbadMass' :
        ∫ x, Gᶜ.indicator w x ∂μ ≤
          δ * (∫ x, G.indicator w x ∂μ +
            ∫ x, Gᶜ.indicator w x ∂μ) := by
      rw [← hWsplitW]
      exact hbadMass
    have h0 := abs_good_full_div_sub_good_div_le
      (a := ∫ x, G.indicator (fun y => F y * w y) x ∂μ)
      (zGood := ∫ x, G.indicator w x ∂μ)
      (zBad := ∫ x, Gᶜ.indicator w x ∂μ)
      hGoodDenom (by positivity) hM hδ hGoodNumerator hbadMass'
    rw [← hWsplitW] at h0
    exact h0
  have hGood :
      |Wgood - Qgood| ≤ M * δ + ε := by
    dsimp [Wgood, Qgood]
    exact truncated_reference_corrected_good_branch_error_bound
      hM hδ hε hNorm hGoodRatio
  refine {
    F := F, w := w, q := q, good := G, M := M, δ := δ,
    ε := M * δ + ε, hM := hM, hδ := hδ,
    hε := add_nonneg (mul_nonneg hM hδ) hε,
    z := zFull, hz := hzFull, hfloor := hfloor,
    hFw := hFw, hFq := hFq, hw := hw, hq := hq,
    hZw := by rw [hden]; exact lt_of_lt_of_le hzFull hfloor,
    hZq := hqpos, hF := hF, hNq := hNq,
    Wbad := Wbad, Wgood := Wgood, Qbad := Qbad, Qgood := Qgood,
    hWdecomp := hWdecomp, hQdecomp := hQdecomp,
    hWbad := hWbad, hQbad := by simp [Qbad], hGood := hGood }

/-! q-parameterized extraction.  This is the same typed linear extraction as
the full-Gaussian specialization, but its comparison is supplied by the
reference carrier above. -/

structure LiteralSU3CoarsePlaquetteCollarExtractionRefSource
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (q : LiteralSU3CollarFibre x₀ R → ℝ) where
  comparison : LiteralSU3CoarsePlaquetteCollarIntegralRefData
    x₀ R β u_col u_ext q
  Cproj : ℝ
  Cproj_nonneg : 0 ≤ Cproj
  extraction : ℝ →ₗ[ℝ] ℝ
  extraction_bound : ∀ x, |extraction x| ≤ Cproj * |x|

noncomputable def LiteralSU3CoarsePlaquetteCollarExtractionRefSource.remainder
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionRefSource
      x₀ R β u_col u_ext q) : ℝ :=
  source.extraction
    (source.comparison.wilsonExpectation - source.comparison.refExpectation)

theorem LiteralSU3CoarsePlaquetteCollarExtractionRefSource.remainder_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionRefSource
      x₀ R β u_col u_ext q) :
    |source.remainder| ≤
      2 * source.Cproj *
        (source.comparison.normalized.M *
          source.comparison.normalized.δ * 3 +
          source.comparison.normalized.ε) := by
  have hdiff := source.comparison.expectation_difference_bound
  calc
    |source.remainder| ≤ source.Cproj *
        |source.comparison.wilsonExpectation -
          source.comparison.refExpectation| :=
      source.extraction_bound _
    _ ≤ source.Cproj *
        (2 * source.comparison.normalized.M *
          source.comparison.normalized.δ +
          source.comparison.normalized.ε) :=
      mul_le_mul_of_nonneg_left hdiff source.Cproj_nonneg
    _ ≤ 2 * source.Cproj *
        (source.comparison.normalized.M *
          source.comparison.normalized.δ * 3 +
          source.comparison.normalized.ε) := by
      have hMδ : 0 ≤ source.comparison.normalized.M *
          source.comparison.normalized.δ :=
        mul_nonneg source.comparison.normalized.hM
          source.comparison.normalized.hδ
      nlinarith

def literalSU3CoarsePlaquetteCollarExtractionRefSource.of_comparison
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (comparison : LiteralSU3CoarsePlaquetteCollarIntegralRefData
      x₀ R β u_col u_ext q) (c_ext : ℝ) :
    LiteralSU3CoarsePlaquetteCollarExtractionRefSource
      x₀ R β u_col u_ext q :=
  { comparison := comparison
    Cproj := |c_ext|
    Cproj_nonneg := abs_nonneg _
    extraction := LinearMap.mulLeft ℝ c_ext
    extraction_bound := by intro x; simp [abs_mul] }

/-! ## Concrete chart witnesses and the existing RG-step consumer

The generic estimate above is deliberately parameterised by literal branch
integrals.  The following lemmas supply the two routine witnesses that are
often lost when the reference is changed to the chart-truncated Gaussian:
the bounded observable numerator on either branch, and the good-branch ratio
after rewriting the truncated reference back to the full Gaussian on `G`.
No global logarithm or unqualified exterior fibre is introduced here.
-/

theorem literalSU3_indicator_numerator_abs_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F w : X → ℝ} {s : Set X} {M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ x, |F x| ≤ M)
    (hw : Integrable w μ)
    (hFw : Integrable (fun x => s.indicator (fun y => F y * w y) x) μ)
    (hs : MeasurableSet s) (hw_nonneg : ∀ x, 0 ≤ w x) :
    |∫ x, s.indicator (fun y => F y * w y) x ∂μ| ≤
      M * ∫ x, s.indicator w x ∂μ := by
  have hsw : Integrable (s.indicator w) μ := hw.indicator hs
  have hpoint : ∀ x, |s.indicator (fun y => F y * w y) x| ≤
      M * s.indicator w x := by
    intro x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, abs_mul]
      exact mul_le_mul (hF x) (abs_of_nonneg (hw_nonneg x))
        (abs_nonneg _) hM
    · simp [Set.indicator_of_notMem hx]
  calc
    |∫ x, s.indicator (fun y => F y * w y) x ∂μ| ≤
        ∫ x, |s.indicator (fun y => F y * w y) x| ∂μ :=
      abs_integral_le_integral_abs _
    _ ≤ ∫ x, M * s.indicator w x ∂μ :=
      integral_mono hFw.norm (hsw.const_mul M)
        (Filter.Eventually.of_forall hpoint)
    _ = M * ∫ x, s.indicator w x ∂μ := by
      rw [integral_const_mul]

theorem literalSU3ChartTruncatedGaussian_good_branch_ratio_of_fixed_fibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r M zW zG err : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hM : 0 ≤ M) (hzW : 0 < zW) (hzG : 0 < zG) (herr : 0 ≤ err)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hF : ∀ u_in, |F u_in| ≤ M)
    (hpoint : ∀ u_in,
      |(literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
          (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in -
       (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in| ≤ err)
    (hFw : Integrable
      ((literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (fun u_in => F u_in *
          literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in))
      (su3CollarInternalHaar L x₀ R))
    (hFq : Integrable
      ((literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (fun u_in => F u_in *
          literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in))
      (su3CollarInternalHaar L x₀ R))
    (hw : Integrable
      ((literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext))
      (su3CollarInternalHaar L x₀ R))
    (hq : Integrable
      ((literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext))
      (su3CollarInternalHaar L x₀ R))
    (hfloorW : zW ≤ ∫ u_in,
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R))
    (hfloorG : zG ≤ ∫ u_in,
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R))
    (hNq : |(∫ u_in, F u_in *
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R))| ≤ M) :
    |(∫ u_in, F u_in *
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R)) -
     (∫ u_in, F u_in *
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarChartTruncatedGaussianWeight
          x₀ R β u_col u_ext r) u_in ∂
        (su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarChartTruncatedGaussianWeight
          x₀ R β u_col u_ext r) u_in ∂
        (su3CollarInternalHaar L x₀ R))| ≤ 2 * M * (err / zW) := by
  have h := literalSU3CollarGoodBranchNormalizedErrorBound
    x₀ R hβ hr hM hzW hzG herr F u_col u_ext hF hpoint
    hFw hFq hw hq hfloorW hfloorG hNq
  have hqeq := literalSU3CollarChartTruncatedGaussianWeight_good_indicator_eq
    x₀ R β r u_col u_ext
  rw [hqeq, hqeq]
  exact h

/-! This is the concrete constructor for the chart-truncated reference.  Its
inputs are the literal full-fibre bad mass and the literal good-fibre ratio;
the two observable numerator bounds are derived from the bounded coarse
observable rather than postulated as unrelated scalars. -/

theorem literalSU3NormalizedWilsonFibreEstimate_of_chart_truncated_branch_data
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r M δW ε zW : ℝ}
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hδW : 0 ≤ δW) (hε : 0 ≤ ε) (hzW : 0 < zW)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hF : ∀ u_in, |F u_in| ≤ M)
    (hFw : Integrable (fun u => F u *
      literalSU3CollarWilsonWeight x₀ R β u_col u_ext u)
      (su3CollarInternalHaar L x₀ R))
    (hFq : Integrable (fun u => F u *
      literalSU3CollarChartTruncatedGaussianWeight x₀ R β u_col u_ext r u)
      (su3CollarInternalHaar L x₀ R))
    (hw : Integrable (literalSU3CollarWilsonWeight x₀ R β u_col u_ext)
      (su3CollarInternalHaar L x₀ R))
    (hq : Integrable
      (literalSU3CollarChartTruncatedGaussianWeight x₀ R β u_col u_ext r)
      (su3CollarInternalHaar L x₀ R))
    (hFmeas : Measurable F)
    (hbadMass : ∫ u, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)ᶜ.indicator
      (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂
      (su3CollarInternalHaar L x₀ R) ≤ δW *
      ∫ u, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u ∂
      (su3CollarInternalHaar L x₀ R))
    (hGoodNumerator : |∫ u, (literalSU3CollarGoodFibre x₀ R r u_col u_ext).indicator
      (fun y => F y * literalSU3CollarWilsonWeight x₀ R β u_col u_ext y) u ∂
      (su3CollarInternalHaar L x₀ R)| ≤ M *
      ∫ u, (literalSU3CollarGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂
      (su3CollarInternalHaar L x₀ R))
    (hGoodDenom : 0 < ∫ u, (literalSU3CollarGoodFibre x₀ R r u_col u_ext).indicator
      (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂
      (su3CollarInternalHaar L x₀ R))
    (hGoodRatio : |(∫ u, (literalSU3CollarGoodFibre x₀ R r u_col u_ext).indicator
      (fun y => F y * literalSU3CollarWilsonWeight x₀ R β u_col u_ext y) u ∂
      (su3CollarInternalHaar L x₀ R)) /
      (∫ u, (literalSU3CollarGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂
        (su3CollarInternalHaar L x₀ R)) -
      (∫ u, (literalSU3CollarGoodFibre x₀ R r u_col u_ext).indicator
        (fun y => F y * literalSU3CollarChartTruncatedGaussianWeight
          x₀ R β u_col u_ext r y) u ∂
        (su3CollarInternalHaar L x₀ R)) /
      (∫ u, (literalSU3CollarGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarChartTruncatedGaussianWeight
          x₀ R β u_col u_ext r) u ∂
        (su3CollarInternalHaar L x₀ R))| ≤ ε)
    (hNq : |(∫ u, F u *
      literalSU3CollarChartTruncatedGaussianWeight
        x₀ R β u_col u_ext r u ∂(su3CollarInternalHaar L x₀ R)) /
      (∫ u, literalSU3CollarChartTruncatedGaussianWeight
        x₀ R β u_col u_ext r u ∂(su3CollarInternalHaar L x₀ R))| ≤ M)
    (hqpos : 0 < ∫ u,
      literalSU3CollarChartTruncatedGaussianWeight
        x₀ R β u_col u_ext r u ∂(su3CollarInternalHaar L x₀ R)) :
    LiteralSU3NormalizedWilsonFibreEstimate
      (su3CollarInternalHaar L x₀ R) := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let w := literalSU3CollarWilsonWeight x₀ R β u_col u_ext
  let q := literalSU3CollarChartTruncatedGaussianWeight x₀ R β u_col u_ext r
  have hG : MeasurableSet G := measurableSet_literalSU3CollarChartGoodFibre
    x₀ R r u_col u_ext
  have hWpos : 0 < ∫ u, w u ∂μ := by
    exact lt_of_lt_of_le (literalSU3CollarDenominatorFloor_pos L β)
      (literalSU3Collar_local_denominator_floor x₀ R hβ u_col u_ext)
  have hqbad : ∫ u, Gᶜ.indicator q u ∂μ = 0 := by
    simpa [μ, G, q] using
      literalSU3CollarChartTruncatedGaussianWeight_bad_integral_eq_zero
        x₀ R β r u_col u_ext
  have hqbadF : ∫ u, Gᶜ.indicator (fun y => F y * q y) u ∂μ = 0 := by
    have hfun : Gᶜ.indicator (fun y => F y * q y) = 0 := by
      funext u
      by_cases hu : u ∈ G
      · simp [Set.indicator_of_notMem hu]
      · simp [Set.indicator_of_mem (show u ∈ Gᶜ from hu),
          literalSU3CollarChartTruncatedGaussianWeight,
          Set.indicator_of_notMem hu]
    rw [hfun]
    simp
  have hbadNum : |∫ u, Gᶜ.indicator (fun y => F y * w y) u ∂μ| ≤
      M * ∫ u, Gᶜ.indicator w u ∂μ := by
    exact literalSU3_indicator_numerator_abs_le μ hM hF hw
      (hFw.indicator hG.compl) hG.compl
      (by intro u; dsimp [w]; exact (Real.exp_pos _).le)
  exact literalSU3NormalizedWilsonFibreEstimate_of_truncated_integral_data
    μ F w q G hM hδW hε hF hG hFw hFq hw hq hWpos le_rfl rfl hqpos
    hNq hbadMass hbadNum hGoodNumerator hGoodDenom hGoodRatio hqbad hqbadF

/-! The selected-fibre constructor below supplies the branch witnesses from
the literal collar theorems.  Its only geometric input is the positive mass
of the selected chart fibre; the Wilson bad mass, both restricted floors, the
pointwise chart error, and the bounded branch numerators are all derived on
the same internal Haar fibre. -/

theorem literalSU3NormalizedWilsonFibreEstimate_of_selected_chart_collar
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hmass : 0 <
      ((su3CollarInternalHaar L x₀ R)
        (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext) :
    LiteralSU3NormalizedWilsonFibreEstimate
      (su3CollarInternalHaar L x₀ R) := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u_in => literalSU3CoarsePlaquetteObservable
      (literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext u_in)
  let w := literalSU3CollarWilsonWeight x₀ R β u_col u_ext
  let q := literalSU3CollarChartTruncatedGaussianWeight
    x₀ R β u_col u_ext r
  have hG : MeasurableSet G := by
    exact measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  have hFmeas : Measurable F := by
    simpa [F, literalSU3CoarsePlaquetteObservable] using
      (su3_class_cost_continuous.measurable.comp
        (measurable_literalSU3CollarCoarsePlaquetteHolonomy
          x₀ R u_col u_ext))
  have hF : ∀ u_in, |F u_in| ≤ (2 : ℝ) := by
    intro u_in
    exact literalSU3CollarCoarsePlaquetteHolonomy_observable_abs_le
      x₀ R u_col u_ext u_in
  have hM : (0 : ℝ) ≤ 2 := by norm_num
  have hw : Integrable w μ := by
    simpa [w, μ] using
      literalSU3CollarWilsonWeight_integrable x₀ R hβ u_col u_ext
  have hFw : Integrable (fun u => F u * w u) μ := by
    refine Integrable.of_bound
      ((hFmeas.mul (measurable_literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext)).aestronglyMeasurable) 2 ?_
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos
      (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u u_col u_ext)).1]
    exact mul_le_mul (hF u)
      (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u u_col u_ext)).2
      (by positivity) hM
  have hqFull : Integrable
      (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) μ := by
    exact literalSU3CollarGaussianWeight_integrable x₀ R hβ u_col u_ext
      gaussianMeasurability
  have hFqFull : Integrable
      (fun u => F u * literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u) μ := by
    refine Integrable.of_bound
      ((hFmeas.mul gaussianMeasurability.measurable).aestronglyMeasurable) 2 ?_
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (literalSU3CollarGaussianWeight_nonneg x₀ R hβ u_col u_ext u)]
    exact mul_le_mul (hF u)
      (literalSU3CollarGaussianWeight_le_one x₀ R hβ u_col u_ext u)
      (by positivity) hM
  have hq : Integrable q μ := by
    have h := hqFull.indicator hG
    convert h using 1
    funext u
    by_cases hu : u ∈ G
    · simp [q, Set.indicator_of_mem hu]
    · simp [q, Set.indicator_of_notMem hu]
  have hFq : Integrable (fun u => F u * q u) μ := by
    have h := hFqFull.indicator hG
    convert h using 1
    funext u
    by_cases hu : u ∈ G
    · simp [q, Set.indicator_of_mem hu]
    · simp [q, Set.indicator_of_notMem hu]
  let floorW := literalSU3CollarWilsonGoodFibreDenominatorFloor
    x₀ R hβ u_col u_ext hmass
  have hfloorWint :
      Real.exp (-(2 * β * ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ))) *
        (μ G).toReal ≤ ∫ u, Real.exp (-(su3CollarInAction L x₀ R
          (su3CollarInsertOnes x₀ R u u_col u_ext) β)) ∂μ := by
    simpa [floorW, μ, G] using floorW.2.2
  have hzWint : 0 < Real.exp (-(2 * β *
      ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ))) * (μ G).toReal := by
    have hμ : 0 < (μ G).toReal := by simpa [μ, G] using hmass
    exact mul_pos (Real.exp_pos _) hμ
  let zWint := Real.exp (-(2 * β *
      ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ))) * (μ G).toReal
  let floorG := literalSU3RestrictedGaussianFloorData.of_good_fibre
    x₀ R hβ hr u_col u_ext hmass
  have hGfloor := literalSU3CollarFullGaussianGoodFibreFloor_of_restricted_floor
    floorG
  have hzG : 0 < Real.exp (-floorG.action_upper_constant) * (μ G).toReal := by
    simpa [μ, G] using hGfloor.1
  have hfloorG : Real.exp (-floorG.action_upper_constant) * (μ G).toReal ≤
      ∫ u, G.indicator (literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext) u ∂μ := by
    simpa [μ, G] using hGfloor.2
  have hgap : ∀ u,
      u ∉ G → β * su3CollarCubeEpsilon R r ≤
        su3CollarInAction L x₀ R
          (su3CollarInsertOnes x₀ R u u_col u_ext) β := by
    intro u hu
    exact su3CollarInAction_ge_of_not_mem_chartGoodFibre
      x₀ R hRL hβ hr u u_col u_ext hu
  let δW := Real.exp (- (β * su3CollarCubeEpsilon R r)) / zWint
  have hδW : 0 ≤ δW := by
    dsimp [δW]
    positivity
  have hbadMass : ∫ u, Gᶜ.indicator w u ∂μ ≤
      δW * ∫ u, w u ∂μ := by
    simpa [δW, w, μ, G, zWint] using
      (literalSU3CollarFullWeightFixedFibreBadBound
        x₀ R hβ (by positivity) hzWint u_col u_ext hgap hfloorWint)
  have hGoodDenom : 0 < ∫ u, G.indicator w u ∂μ := by
    have h := literalSU3CollarFullWilsonGoodFibreFloor_of_internal_floor
      x₀ R hβ hzWint u_col u_ext hfloorWint
    exact lt_of_lt_of_le h.1 (by simpa [w, μ, G] using h.2)
  let zWgood := Real.exp (-(su3CollarRestAction L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β)) * zWint
  have hzWgood : 0 < zWgood := by
    dsimp [zWgood]
    exact mul_pos (Real.exp_pos _) hzWint
  have hGoodWFloor : zWgood ≤ ∫ u, G.indicator w u ∂μ := by
    have h := literalSU3CollarFullWilsonGoodFibreFloor_of_internal_floor
      x₀ R hβ hzWint u_col u_ext hfloorWint
    simpa [zWgood, w, μ, G] using h.2
  have hpoint : ∀ u,
      |G.indicator w u - G.indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u| ≤
        literalSU3CollarWeightErrorConstant R β r := by
    intro u
    simpa [w, μ, G] using
      literalSU3CollarChartGoodFibre_indicator_weight_error
        x₀ R hRL hβ hr u_col u_ext u
  have hFwG : Integrable (G.indicator (fun u => F u * w u)) μ :=
    hFw.indicator hG
  have hFqG : Integrable (G.indicator
      (fun u => F u * literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u)) μ := hFqFull.indicator hG
  have hwG : Integrable (G.indicator w) μ := hw.indicator hG
  have hqG : Integrable (G.indicator
      (literalSU3CollarGaussianWeight x₀ R β u_col u_ext)) μ :=
    hqFull.indicator hG
  have hNqG : |(∫ u, F u * G.indicator
      (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u ∂μ) /
      (∫ u, G.indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u ∂μ)| ≤ 2 := by
    have hn := literalSU3_indicator_numerator_abs_le μ hM hF hqFull hFqG hG
      (by intro u; exact literalSU3CollarGaussianWeight_nonneg
        x₀ R hβ u_col u_ext u)
    have hz : 0 < ∫ u, G.indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u ∂μ :=
      lt_of_lt_of_le hzG hfloorG
    have hn' : |∫ u, F u * G.indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u ∂μ| ≤
        2 * ∫ u, G.indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u ∂μ := by
      convert hn using 1
      apply integral_congr_ae
      filter_upwards [] with u
      by_cases hu : u ∈ G
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    rw [abs_div, abs_of_pos hz]
    exact (div_le_iff₀ hz).2 (by simpa [mul_comm] using hn')
  let ε : ℝ := 2 * 2 *
    (literalSU3CollarWeightErrorConstant R β r / zWgood)
  have hε : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have hGoodRatio : |(∫ u, G.indicator (fun y => F y * w y) u ∂μ) /
      (∫ u, G.indicator w u ∂μ) -
      (∫ u, G.indicator (fun y => F y * q y) u ∂μ) /
      (∫ u, G.indicator q u ∂μ)| ≤
      ε := by
    have h := literalSU3ChartTruncatedGaussian_good_branch_ratio_of_fixed_fibre
      x₀ R hβ hr hM hzWgood hzG
      (by positivity) F u_col u_ext hF hpoint hFwG hFqG hwG hqG
      hGoodWFloor hfloorG hNqG
    simpa [ε, w, q, μ, G,
      literalSU3CollarChartTruncatedGaussianWeight] using h
  have hqpos : 0 < ∫ u, q u ∂μ := by
    change 0 < ∫ u, G.indicator
      (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u ∂μ
    exact lt_of_lt_of_le hzG hfloorG
  have hNq : |(∫ u, F u * q u ∂μ) /
      (∫ u, q u ∂μ)| ≤ 2 := by
    change |(∫ u, F u * G.indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u ∂μ) /
      (∫ u, G.indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u ∂μ)| ≤ 2
    exact hNqG
  exact literalSU3NormalizedWilsonFibreEstimate_of_chart_truncated_branch_data
    (ε := ε) x₀ R hβ hr hM hδW hε
    (literalSU3CollarDenominatorFloor_pos L β)
    F u_col u_ext hF hFw hFq hw hq hFmeas hbadMass
    (by exact literalSU3_indicator_numerator_abs_le μ hM hF hw
      (hFw.indicator hG.compl) hG.compl
      (by intro u; exact (Real.exp_pos _).le))
    hGoodDenom hGoodRatio hNq hqpos

theorem literalSU3CoarsePlaquetteCollarExtractionRefSource_of_selected_chart_collar
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hmass : 0 <
      ((su3CollarInternalHaar L x₀ R)
        (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (c_ext : ℝ) :
    LiteralSU3CoarsePlaquetteCollarExtractionRefSource x₀ R β u_col u_ext
      (fun u_in => literalSU3CollarChartTruncatedGaussianWeight
        x₀ R β u_col u_ext r u_in) := by
  let normalized :=
    literalSU3NormalizedWilsonFibreEstimate_of_selected_chart_collar
      x₀ R hRL hβ hr u_col u_ext hmass gaussianMeasurability
  exact literalSU3CoarsePlaquetteCollarExtractionRefSource_of_estimate
    normalized (literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext)
    (by intro u_in; rfl) (by intro u_in; rfl) c_ext

theorem literalSU3CoarsePlaquetteCollarExtractionRefSource_of_even_small_field_collar
    {L : ℕ} [NeZero L] (hEven : Even L)
    (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta (R + 2) δ ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hcol : u_col ∈ su3CollarSmallFieldColSet L x₀ R β)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (c_ext : ℝ) :
    LiteralSU3CoarsePlaquetteCollarExtractionRefSource x₀ R β u_col u_ext
      (fun u_in => literalSU3CollarChartTruncatedGaussianWeight
        x₀ R β u_col u_ext (su3GaussianScaleRadius (R + 2) β) u_in) := by
  let r := su3GaussianScaleRadius (R + 2) β
  have hr : 0 < r := by
    dsimp [r]
    exact su3_gaussian_scale_radius_pos (R + 2)
      ((su3_gaussian_cube_beta_ge_two (R + 2) δ).trans hβ)
  have hmass : 0 <
      ((su3CollarInternalHaar L x₀ R)
        (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal := by
    dsimp [r]
    exact literalSU3CollarChartGoodFibre_gaussian_mass_pos
      hEven x₀ R hRL hδ hβ hcol u_col u_ext
  exact literalSU3CoarsePlaquetteCollarExtractionRefSource_of_selected_chart_collar
    x₀ R hRL hβ hr u_col u_ext hmass gaussianMeasurability c_ext

/-! ## Measurability and the honest UV-prefix carrier

The raw quadratic action is globally measurable only when its quadratic-action
measurability source is supplied; the repository proves the corresponding
chart-restricted a.e. statement, but does not identify raw `su3LogCoords` with
a globally measurable map.  This adapter therefore consumes the actual
quadratic-action witness without weakening it to a chart identity.
-/

def literalSU3GaussianWeightMeasurabilitySource_of_quadraticAction_concrete
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hquad : Measurable (fun u_in =>
      su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)) :
    LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext :=
  LiteralSU3GaussianWeightMeasurabilitySource.ofQuadraticAction
    x₀ R β u_col u_ext hquad

def literalSU3GaussianWeightMeasurabilitySource_of_quadraticAction_trajectory
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (beta : ℕ → ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hquad : ∀ m, Measurable (fun u_in =>
      su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) (beta m))) :
    ∀ m, LiteralSU3GaussianWeightMeasurabilitySource
      x₀ R (beta m) u_col u_ext := by
  intro m
  exact literalSU3GaussianWeightMeasurabilitySource_of_quadraticAction_concrete
    x₀ R (beta m) u_col u_ext (hquad m)

structure LiteralSU3UVNormalizedCollarExtractionPrefix
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  beta : ℕ → ℝ
  mStar : ℕ
  betaStar qStar C : ℝ
  betaStar_pos : 0 < betaStar
  qStar_nonneg : 0 ≤ qStar
  qStar_lt_one : qStar < 1
  C_nonneg : 0 ≤ C
  beta_ge_star : ∀ (m : ℕ) (hm : m ≤ mStar), betaStar ≤ beta m
  q : ℕ → ℝ
  q_bound : ∀ (m : ℕ) (hm : m ≤ mStar), q m ≤ qStar
  extraction : ∀ (m : ℕ) (hm : m ≤ mStar),
    LiteralSU3CoarsePlaquetteCollarExtractionRefSource
      x₀ R (beta m) u_col u_ext
        (fun u_in => literalSU3CollarChartTruncatedGaussianWeight
          x₀ R (beta m) u_col u_ext
            (su3GaussianScaleRadius (R + 2) (beta m)) u_in)
  increment_bound : ∀ (m : ℕ) (hm : m ≤ mStar),
    |((extraction m hm).toStepDatum).increment| ≤ C * q m

theorem LiteralSU3UVNormalizedCollarExtractionPrefix.increment_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3UVNormalizedCollarExtractionPrefix
      x₀ R u_col u_ext) {m : ℕ} (hm : m ≤ source.mStar) :
    |((source.extraction m hm).toStepDatum).increment| ≤ source.C * source.q m := by
  exact source.increment_bound m

def literalSU3UVNormalizedCollarExtractionPrefix_of_weld_source
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3WeakCouplingUVWeldSource) (mStar : ℕ)
    (hbudget : source.betaStar ≤
      source.beta0 - 2 * source.b₀ * (mStar : ℝ))
    (extraction : ∀ m, m ≤ mStar,
      LiteralSU3CoarsePlaquetteCollarExtractionRefSource
        x₀ R (source.beta m) u_col u_ext
          (fun u_in => literalSU3CollarChartTruncatedGaussianWeight
            x₀ R (source.beta m) u_col u_ext
              (su3GaussianScaleRadius (R + 2) (source.beta m)) u_in))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (m : ℕ) (hm : m ≤ mStar),
      |((extraction m hm).toStepDatum).increment| ≤ C * source.q m) :
    LiteralSU3UVNormalizedCollarExtractionPrefix x₀ R u_col u_ext := by
  have huv := uv_multiscale_of_weakCouplingExtraction source mStar hbudget
  refine {
    beta := source.beta
    mStar := mStar
    betaStar := source.betaStar
    qStar := source.qStar
    C := C
    betaStar_pos := source.betaStar_pos
    qStar_nonneg := source.qStar_nonneg
    qStar_lt_one := source.qStar_lt_one
    C_nonneg := hC
    beta_ge_star := fun m hm => (huv m hm).1
    q := source.q
    q_bound := fun m hm => (huv m hm).2.2
    extraction := extraction
    increment_bound := ?_ }
  intro m hm
  exact hbound m hm

def literalSU3UVChartExtractionFamily_of_even_small_field_collar
    {L : ℕ} [NeZero L] (hEven : Even L)
    {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    (hRL : R + 3 ≤ L) {δ : ℝ} (hδ : 0 < δ)
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3WeakCouplingUVWeldSource) (mStar : ℕ)
    (hbeta : ∀ (m : ℕ) (_ : m ≤ mStar),
      su3GaussianCubeBeta (R + 2) δ ≤ source.beta m)
    (hcol : ∀ (m : ℕ) (_ : m ≤ mStar),
      u_col ∈ su3CollarSmallFieldColSet L x₀ R (source.beta m))
    (gaussian : ∀ (m : ℕ) (_ : m ≤ mStar),
      LiteralSU3GaussianWeightMeasurabilitySource
        x₀ R (source.beta m) u_col u_ext)
    (c_ext : ℝ) :
    ∀ (m : ℕ) (_ : m ≤ mStar),
      LiteralSU3CoarsePlaquetteCollarExtractionRefSource
        x₀ R (source.beta m) u_col u_ext
          (fun u_in => literalSU3CollarChartTruncatedGaussianWeight
            x₀ R (source.beta m) u_col u_ext
              (su3GaussianScaleRadius (R + 2) (source.beta m)) u_in) := by
  intro m hm
  exact literalSU3CoarsePlaquetteCollarExtractionRefSource_of_even_small_field_collar
    hEven x₀ R hRL hδ (hbeta m hm) u_col u_ext (hcol m hm)
      (gaussian m hm) c_ext

/-! A constructor that makes the chart-specific carrier explicit.  The
normalised estimate is the only place where the branch integrals live; the
coarse holonomy and the reference-weight equality are then recorded in the
typed extraction carrier rather than copied into unrelated scalar fields. -/

def literalSU3CoarsePlaquetteCollarIntegralRefData_of_estimate
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (normalized : LiteralSU3NormalizedWilsonFibreEstimate
      (su3CollarInternalHaar L x₀ R))
    (W_coarse : LiteralSU3CollarFibre x₀ R → SU3Matrix)
    (hq : ∀ u_in, normalized.q u_in = q u_in)
    (hF : ∀ u_in, normalized.F u_in =
      literalSU3CoarsePlaquetteObservable (W_coarse u_in)) :
    LiteralSU3CoarsePlaquetteCollarIntegralRefData
      x₀ R β u_col u_ext q :=
  { W_coarse := W_coarse
    normalized := normalized
    q_eq := hq
    observable_eq := hF }

def literalSU3CoarsePlaquetteCollarExtractionRefSource_of_estimate
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (normalized : LiteralSU3NormalizedWilsonFibreEstimate
      (su3CollarInternalHaar L x₀ R))
    (W_coarse : LiteralSU3CollarFibre x₀ R → SU3Matrix)
    (hq : ∀ u_in, normalized.q u_in = q u_in)
    (hF : ∀ u_in, normalized.F u_in =
      literalSU3CoarsePlaquetteObservable (W_coarse u_in))
    (c_ext : ℝ) :
    LiteralSU3CoarsePlaquetteCollarExtractionRefSource
      x₀ R β u_col u_ext q :=
  LiteralSU3CoarsePlaquetteCollarExtractionRefSource.of_comparison
    (literalSU3CoarsePlaquetteCollarIntegralRefData_of_estimate
      normalized W_coarse hq hF) c_ext

/-! This is the actual existing RG-step carrier.  It consumes the same branch
values as the reference extraction and therefore provides the honest bridge to
`LiteralSU3SameTrajectoryRGIncrement`; no absent `oneStepRGNormEstimate` name
is invented here. -/

def LiteralSU3CoarsePlaquetteCollarExtractionRefSource.toStepDatum
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionRefSource
      x₀ R β u_col u_ext q) : LiteralSU3CollarStepDatum :=
  let n := source.comparison.normalized
  { M := n.M
    δ := n.δ
    ε := n.ε
    hM := n.hM
    hδ := n.hδ
    hε := n.hε
    Wbad := n.Wbad
    Qbad := n.Qbad
    Wgood := n.Wgood
    Qgood := n.Qgood
    hWbad := n.hWbad
    hQbad := n.hQbad
    hGood := n.hGood }

theorem LiteralSU3CoarsePlaquetteCollarExtractionRefSource.toStepDatum_increment_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionRefSource
      x₀ R β u_col u_ext q) :
    |source.toStepDatum.increment| ≤ source.toStepDatum.bound := by
  exact literalSU3CollarStepDatum_increment_bound source.toStepDatum

theorem LiteralSU3CoarsePlaquetteCollarExtractionRefSource.toStepDatum_increment_bound_of_error_scale
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    {q : LiteralSU3CollarFibre x₀ R → ℝ}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionRefSource
      x₀ R β u_col u_ext q)
    (scale : LiteralSU3WeakCouplingErrorScaleSource)
    (hβ : scale.betaStar ≤ β)
    (hscale : 2 * source.comparison.normalized.M *
        source.comparison.normalized.δ +
        source.comparison.normalized.ε ≤ scale.normalizedError β) :
    |source.toStepDatum.increment| ≤ scale.Cerror / β := by
  have hstep := source.toStepDatum_increment_bound
  change |source.toStepDatum.increment| ≤
    2 * source.comparison.normalized.M *
        source.comparison.normalized.δ +
      source.comparison.normalized.ε at hstep
  exact hstep.trans ((scale.normalizedError_bound hβ))


/-! ## The finite tree-gauge coercivity seam

The collar carrier has a concrete finite index type for internal non-tree
links, but it does not identify that type with `Fin 136`, nor does it expose a
public fundamental-cycle decomposition.  The following definitions keep that
geometry on the literal carrier.  The witness record is the exact finite
geometric input needed by the Gaussian bad-branch estimate; the consumer below
is axiom-free and reduces the gap to the cycle-to-plaquette and quadratic-form
fields of the witness.
-/

noncomputable def literalSU3CollarTreeGaugeCoordinateNorm
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (e : SU3CollarInternalNonTreeIndex L x₀ R) : ℝ :=
  ‖su3ToOp (su3HermMatrix (su3LogCoords
    (su3CubeTreeGaugeLinks x₀ (R + 2)
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) e.1.1 e.1.2)))‖

noncomputable def literalSU3CollarTreeGaugePlaquetteCost
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) : ℝ :=
  su3ClassCost (fourDimensionalPlaquette
    (su3CollarInsertOnes x₀ R u_in u_col u_ext) p.1 p.2.1 p.2.2)

structure LiteralSU3CollarTreeGaugeQuadraticGapData
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  Ktree : ℝ
  cquad : ℝ
  Ktree_pos : 0 < Ktree
  cquad_pos : 0 < cquad
  radius_nonneg : 0 ≤ r
  outside_coordinate :
    ∀ u_in, u_in ∉ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext,
      ∃ e, r ≤ literalSU3CollarTreeGaugeCoordinateNorm
        x₀ R u_col u_ext u_in e
  cycle_to_plaquette :
    ∀ u_in e, ∃ p ∈ su3CollarInPlaquetteSet L x₀ R,
      literalSU3CollarTreeGaugeCoordinateNorm
          x₀ R u_col u_ext u_in e ≤
        Ktree * literalSU3CollarTreeGaugePlaquetteCost
          x₀ R u_col u_ext u_in p
  plaquette_quadratic_lower :
    ∀ u_in p, p ∈ su3CollarInPlaquetteSet L x₀ R,
      cquad * (literalSU3CollarTreeGaugePlaquetteCost
        x₀ R u_col u_ext u_in p) ^ 2 ≤
        su3CubeQuadAction L x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) β

theorem nonTreeLink_norm_le_sum_plaquette_dist
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ}
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (data : LiteralSU3CollarTreeGaugeQuadraticGapData
      x₀ R β r u_col u_ext)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (e : SU3CollarInternalNonTreeIndex L x₀ R) :
    ∃ p ∈ su3CollarInPlaquetteSet L x₀ R,
      literalSU3CollarTreeGaugeCoordinateNorm
          x₀ R u_col u_ext u_in e ≤
        data.Ktree * literalSU3CollarTreeGaugePlaquetteCost
          x₀ R u_col u_ext u_in p := by
  exact data.cycle_to_plaquette u_in e

theorem su3CollarQuadAction_ge_of_not_mem_chartGoodFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ}
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (data : LiteralSU3CollarTreeGaugeQuadraticGapData
      x₀ R β r u_col u_ext)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hnot : u_in ∉ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    data.cquad * (r / data.Ktree) ^ 2 ≤
      su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β := by
  rcases data.outside_coordinate u_in hnot with ⟨e, he⟩
  rcases nonTreeLink_norm_le_sum_plaquette_dist
    x₀ R u_col u_ext data u_in e with ⟨p, hp, hcycle⟩
  let d := literalSU3CollarTreeGaugePlaquetteCost
    x₀ R u_col u_ext u_in p
  have hd : 0 ≤ d := (su3_class_cost_bounds _).1
  have hK : 0 ≤ data.Ktree := data.Ktree_pos.le
  have hr : 0 ≤ r := data.radius_nonneg
  have hKd : 0 ≤ data.Ktree * d := mul_nonneg hK hd
  have hrd : r ≤ data.Ktree * d := le_trans he (by simpa [d] using hcycle)
  have hprod : 0 ≤ (data.Ktree * d - r) * (data.Ktree * d + r) :=
    mul_nonneg (sub_nonneg.mpr hrd) (add_nonneg hKd hr)
  have hsquare : r ^ 2 / data.Ktree ^ 2 ≤ d ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos data.Ktree_pos)).2
    nlinarith [hprod]
  have hscaled : data.cquad * (r / data.Ktree) ^ 2 ≤ data.cquad * d ^ 2 := by
    rw [div_pow]
    exact mul_le_mul_of_nonneg_left hsquare data.cquad_pos.le
  have hquad := data.plaquette_quadratic_lower u_in p hp
  simpa [d] using hscaled.trans hquad

theorem literalSU3CollarGaussianFixedFibreBadBound_of_cycle_data
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r z : ℝ} (hβ : 0 ≤ β) (hz : 0 < z)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (data : LiteralSU3CollarTreeGaugeQuadraticGapData
      x₀ R β r u_col u_ext)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (hfloor : z ≤ ∫ u_in,
      literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
        (su3CollarInternalHaar L x₀ R)) :
    ∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)ᶜ.indicator
      (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
      (su3CollarInternalHaar L x₀ R) ≤
      Real.exp (-(data.cquad * (r / data.Ktree) ^ 2)) / z * ∫ u_in,
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
          (su3CollarInternalHaar L x₀ R) := by
  apply literalSU3CollarFullGaussianFixedFibreBadBound_of_gap
    x₀ R hβ (mul_nonneg data.cquad_pos.le (sq_nonneg _)) hz
    u_col u_ext gaussianMeasurability
  · intro u_in hnot
    have hquad := su3CollarQuadAction_ge_of_not_mem_chartGoodFibre
      x₀ R u_col u_ext data u_in hnot
    exact hquad.trans (le_add_of_nonneg_right
      (su3CollarRestAction_nonneg L x₀ R
        (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) hβ))
  · exact hfloor

/-! ## Branch bookkeeping on the actual normalized fibre

The following two results are deliberately separated from the physical tail
estimate.  They prove the exact `G ∪ Gᶜ` bookkeeping and give a completely
honest (though deliberately non-small) normalized source from boundedness
alone.  A useful Gaussian bad-branch estimate is also stated with its actual
quadratic gap as an explicit hypothesis; the finite chart lemmas above do not
prove such a gap outside the chart.
-/

theorem literalSU3_integral_add_compl_indicator
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {G : Set X} (hG : MeasurableSet G) {f : X → ℝ}
    (hf : Integrable f μ) :
    ∫ x, f x ∂μ =
      ∫ x, G.indicator f x ∂μ + ∫ x, Gᶜ.indicator f x ∂μ := by
  have hfun : f = G.indicator f + Gᶜ.indicator f := by
    funext x
    by_cases hx : x ∈ G
    · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hx]
    · have hxc : x ∈ Gᶜ := hx
      simp [Set.indicator_of_notMem hx, Set.indicator_of_mem hxc]
  calc
    ∫ x, f x ∂μ = ∫ x, (G.indicator f + Gᶜ.indicator f) x ∂μ := by
      rw [hfun]
    _ = ∫ x, G.indicator f x ∂μ + ∫ x, Gᶜ.indicator f x ∂μ :=
      integral_add (hf.indicator hG) (hf.indicator hG.compl)

theorem literalSU3CollarFullGaussianFixedFibreBadBound_of_gap
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r ε z : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hz : 0 < z)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (hgap : ∀ u_in,
      u_in ∉ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext →
      ε ≤ su3CubeQuadAction L x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) β +
        su3CollarRestAction L x₀ R
          (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β)
    (hfloor : z ≤ ∫ u_in,
      literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
        (su3CollarInternalHaar L x₀ R)) :
    ∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)ᶜ.indicator
      (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
      (su3CollarInternalHaar L x₀ R) ≤
      Real.exp (-ε) / z * ∫ u_in,
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
          (su3CollarInternalHaar L x₀ R) := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let q : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    literalSU3CollarGaussianWeight x₀ R β u_col u_ext
  have hq : Integrable q μ := literalSU3CollarGaussianWeight_integrable
    x₀ R hβ u_col u_ext gaussianMeasurability
  have hbad : Integrable (Gᶜ.indicator q) μ := hq.indicator
    (measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).compl
  have hpoint : ∀ u, Gᶜ.indicator q u ≤ Real.exp (-ε) := by
    intro u
    by_cases hu : u ∈ G
    · simp [Set.indicator_of_notMem hu]
    · simp only [Set.indicator_of_mem (show u ∈ Gᶜ from hu), q]
      unfold literalSU3CollarGaussianWeight
      exact Real.exp_le_exp.mpr (neg_le_neg (hgap u hu))
  have hbad' : (∫ u, Gᶜ.indicator q u ∂μ) ≤ Real.exp (-ε) := by
    calc
      _ ≤ ∫ _u, Real.exp (-ε) ∂μ :=
        integral_mono hbad (integrable_const _) hpoint
      _ = Real.exp (-ε) := by simp [μ, MeasureTheory.probReal_univ]
  have hratio : Real.exp (-ε) ≤ Real.exp (-ε) / z * (∫ u, q u ∂μ) := by
    apply (le_div_iff₀ hz).2
    calc
      Real.exp (-ε) * z ≤ Real.exp (-ε) * (∫ u, q u ∂μ) :=
        mul_le_mul_of_nonneg_left hfloor (Real.exp_nonneg _)
      _ = Real.exp (-ε) / z * (∫ u, q u ∂μ) * z := by
        field_simp [ne_of_gt hz]
  simpa [μ, G, q] using hbad'.trans hratio

theorem literalSU3CollarNormalizedSource_of_trivial_branch_data
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (hFmeas : Measurable F) (r : ℝ) (hβ : 0 ≤ β) (hM : 0 ≤  M)
    (hF : ∀ u_in, |F u_in| ≤ M)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (hZq : 0 < ∫ u_in,
      literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
        (su3CollarInternalHaar L x₀ R)) :
    LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    literalSU3CollarWilsonWeight x₀ R β u_col u_ext
  let q : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    literalSU3CollarGaussianWeight x₀ R β u_col u_ext
  have hG : MeasurableSet G :=
    measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  have hw : Integrable w μ := literalSU3CollarWilsonWeight_integrable
    x₀ R hβ u_col u_ext
  have hq : Integrable q μ := literalSU3CollarGaussianWeight_integrable
    x₀ R hβ u_col u_ext gaussianMeasurability
  have hFw : Integrable (fun u => F u * w u) μ := by
    refine Integrable.of_bound
      ((hFmeas.mul (measurable_literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext)).aestronglyMeasurable) M ?_
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u u_col u_ext)).1]
    exact mul_le_mul (hF u)
      (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u u_col u_ext)).2
      (by positivity) hM
  have hFq : Integrable (fun u => F u * q u) μ := by
    refine Integrable.of_bound
      ((hFmeas.mul gaussianMeasurability.measurable).aestronglyMeasurable) M ?_
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (literalSU3CollarGaussianWeight_nonneg x₀ R hβ u_col u_ext u)]
    exact mul_le_mul (hF u)
      (literalSU3CollarGaussianWeight_le_one x₀ R hβ u_col u_ext u)
      (by positivity) hM
  have hdenW : 0 < ∫ u, w u ∂μ := by
    have hfloor := literalSU3Collar_local_denominator_floor x₀ R hβ u_col u_ext
    exact lt_of_lt_of_le (literalSU3CollarDenominatorFloor_pos L β) hfloor
  have hdenQ : 0 < ∫ u, q u ∂μ := by simpa [μ, q] using hZq
  have hbranch_bound : ∀ (s : Set _), MeasurableSet s →
      |(∫ u, s.indicator (fun u => F u * w u) ∂μ) / (∫ u, w u ∂μ)| ≤ M := by
    intro s hs
    have hsw : Integrable (s.indicator w) μ := hw.indicator hs
    have hsFw : Integrable (fun u => F u * s.indicator w u) μ := by
      have h := hFw.indicator hs
      convert h using 1
      funext u
      by_cases hu : u ∈ s
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    have hpoint : ∀ u, |F u * s.indicator w u| ≤ M * s.indicator w u := by
      intro u
      by_cases hu : u ∈ s
      · simp [Set.indicator_of_mem hu, abs_mul]
        exact mul_le_mul (hF u) le_rfl (by positivity) hM
      · simp [Set.indicator_of_notMem hu]
    have hnum : |∫ u, F u * s.indicator w u ∂μ| ≤
        M * ∫ u, s.indicator w u ∂μ := by
      calc
        _ ≤ ∫ u, |F u * s.indicator w u| ∂μ := abs_integral_le_integral_abs _
        _ ≤ ∫ u, M * s.indicator w u ∂μ :=
          integral_mono hsFw.norm (hsw.const_mul M)
            (Filter.Eventually.of_forall hpoint)
        _ = M * ∫ u, s.indicator w u ∂μ := by rw [integral_const_mul]
    have hmass : ∫ u, s.indicator w u ∂μ ≤ ∫ u, w u ∂μ := by
      apply integral_mono hsw hw
      filter_upwards [] with u
      by_cases hu : u ∈ s
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu, show 0 ≤ w u by
          dsimp [w]; exact (Real.exp_pos _).le]
    rw [abs_div, abs_of_pos hdenW]
    apply (div_le_iff₀ hdenW).2
    exact hnum.trans (mul_le_mul_of_nonneg_left hmass hM)
  let Wbad : ℝ :=
    (∫ u, Gᶜ.indicator (fun u => F u * w u) ∂μ) / (∫ u, w u ∂μ)
  let Wgood : ℝ :=
    (∫ u, G.indicator (fun u => F u * w u) ∂μ) / (∫ u, w u ∂μ)
  let Qbad : ℝ :=
    (∫ u, Gᶜ.indicator (fun u => F u * q u) ∂μ) / (∫ u, q u ∂μ)
  let Qgood : ℝ :=
    (∫ u, G.indicator (fun u => F u * q u) ∂μ) / (∫ u, q u ∂μ)
  have hsplitW := literalSU3_integral_add_compl_indicator μ hG hFw
  have hsplitQ := literalSU3_integral_add_compl_indicator μ hG hFq
  have hWdecomp : (∫ u, F u * w u ∂μ) / (∫ u, w u ∂μ) = Wbad + Wgood := by
    dsimp [Wbad, Wgood]
    rw [← hsplitW]
    ring
  have hQdecomp : (∫ u, F u * q u ∂μ) / (∫ u, q u ∂μ) = Qbad + Qgood := by
    have hsplit := literalSU3_integral_add_compl_indicator μ hG hFq
    dsimp [Qbad, Qgood]
    rw [← hsplit]
    ring
  have hQbranch_bound : ∀ (s : Set _), MeasurableSet s →
      |(∫ u, s.indicator (fun u => F u * q u) ∂μ) / (∫ u, q u ∂μ)| ≤ M := by
    intro s hs
    have hsq : Integrable (s.indicator q) μ := hq.indicator hs
    have hsFq : Integrable (fun u => F u * s.indicator q u) μ := by
      have h := hFq.indicator hs
      convert h using 1
      funext u
      by_cases hu : u ∈ s
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    have hpoint : ∀ u, |F u * s.indicator q u| ≤ M * s.indicator q u := by
      intro u
      by_cases hu : u ∈ s
      · simp [Set.indicator_of_mem hu, abs_mul]
        exact mul_le_mul (hF u) le_rfl (by positivity) hM
      · simp [Set.indicator_of_notMem hu]
    have hnum : |∫ u, F u * s.indicator q u ∂μ| ≤
        M * ∫ u, s.indicator q u ∂μ := by
      calc
        _ ≤ ∫ u, |F u * s.indicator q u| ∂μ := abs_integral_le_integral_abs _
        _ ≤ ∫ u, M * s.indicator q u ∂μ :=
          integral_mono hsFq.norm (hsq.const_mul M)
            (Filter.Eventually.of_forall hpoint)
        _ = M * ∫ u, s.indicator q u ∂μ := by rw [integral_const_mul]
    have hmass : ∫ u, s.indicator q u ∂μ ≤ ∫ u, q u ∂μ := by
      apply integral_mono hsq hq
      filter_upwards [] with u
      by_cases hu : u ∈ s
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu, show 0 ≤ q u by
          dsimp [q]; exact (Real.exp_pos _).le]
    rw [abs_div, abs_of_pos hdenQ]
    apply (div_le_iff₀ hdenQ).2
    exact hnum.trans (mul_le_mul_of_nonneg_left hmass hM)
  have hWbad : |Wbad| ≤ M * (1 : ℝ) := by
    simpa [Wbad] using hbranch_bound Gᶜ hG.compl
  have hQbad : |Qbad| ≤ M * (1 : ℝ) := by
    simpa [Qbad] using hQbranch_bound Gᶜ hG.compl
  have hWgood : |Wgood| ≤ M := by simpa [Wgood] using hbranch_bound G hG
  have hQgood : |Qgood| ≤ M := by simpa [Qgood] using hQbranch_bound G hG
  have hGood : |Wgood - Qgood| ≤ 2 * M := by
    calc
      |Wgood - Qgood| ≤ |Wgood| + |Qgood| := abs_sub_le _ _
      _ ≤ M + M := add_le_add hWgood hQgood
      _ = 2 * M := by ring
  exact literalSU3CollarNormalizedSource_of_bocher_branch_data
    F hFmeas hβ hM (by norm_num) (by linarith) hF gaussianMeasurability hZq
    Wbad Wgood Qbad Qgood hWdecomp hQdecomp hWbad hQbad hGood

/-! The sharp reparameterisation is independent of how the two branch bounds
were obtained.  In particular it consumes the literal Wilson/Gaussian bad
mass estimates and the good-branch ratio estimate without weakening them to
the boundedness-only `δ = 1, ε = 2M` fallback above. -/
theorem literalSU3CollarNormalizedSource_sharp_of_branch_data
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (hFmeas : Measurable F) {r M δW δG err zW : ℝ}
    (hβ : 0 ≤ β) (hM : 0 ≤ M) (hδW : 0 ≤ δW) (hδG : 0 ≤ δG)
    (hzW : 0 < zW) (herr : 0 ≤ err)
    (hF : ∀ u_in, |F u_in| ≤ M)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (hZq : 0 < ∫ u_in,
      literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
        (su3CollarInternalHaar L x₀ R))
    (Wbad Wgood Qbad Qgood : ℝ)
    (hWdecomp :
      (∫ u_in, F u_in * literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) =
        Wbad + Wgood)
    (hQdecomp :
      (∫ u_in, F u_in * literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) =
        Qbad + Qgood)
    (hWbad : |Wbad| ≤ M * δW) (hQbad : |Qbad| ≤ M * δG)
    (hGood : |Wgood - Qgood| ≤ 2 * M * (err / zW)) :
    LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext := by
  let δ : ℝ := max δW δG
  let ε : ℝ := 2 * M * (err / zW)
  have hδ : 0 ≤ δ := le_trans hδW (le_max_left _ _)
  have hε : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have hWbad' : |Wbad| ≤ M * δ := by
    exact hWbad.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hM)
  have hQbad' : |Qbad| ≤ M * δ := by
    exact hQbad.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hM)
  exact literalSU3CollarNormalizedSource_of_bocher_branch_data
    F hFmeas hβ hM hδ hε hF gaussianMeasurability hZq
    Wbad Wgood Qbad Qgood hWdecomp hQdecomp hWbad' hQbad' hGood

theorem literalSU3CoarsePlaquetteCollarIntegralData_of_trivial_branch_data
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (r : ℝ) (hβ : 0 ≤ β)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (hZq : 0 < ∫ u_in,
      literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ∂
        (su3CollarInternalHaar L x₀ R)) :
    LiteralSU3CoarsePlaquetteCollarIntegralData x₀ R β u_col u_ext := by
  let F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u_in => literalSU3CoarsePlaquetteObservable
      (literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext u_in)
  have hFmeas : Measurable F := by
    simpa [F, literalSU3CoarsePlaquetteObservable] using
      (su3_class_cost_continuous.measurable.comp
        (measurable_literalSU3CollarCoarsePlaquetteHolonomy
          x₀ R u_col u_ext))
  have hF : ∀ u_in, |F u_in| ≤ (2 : ℝ) := by
    intro u_in
    exact literalSU3CollarCoarsePlaquetteHolonomy_observable_abs_le_two
      x₀ R u_col u_ext u_in
  have normalized := literalSU3CollarNormalizedSource_of_trivial_branch_data
    F hFmeas r hβ (by norm_num) hF gaussianMeasurability hZq
  exact literalSU3CoarsePlaquetteCollarIntegralData_of_normalized
    normalized (by intro u_in; rfl)

end RequestProject.YangMills
