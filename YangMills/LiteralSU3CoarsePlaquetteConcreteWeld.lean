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
      literalSU3Collar_good_fiber_pointwise_error x₀ hβ hr u_col u_ext u_in hneutral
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

end RequestProject.YangMills
