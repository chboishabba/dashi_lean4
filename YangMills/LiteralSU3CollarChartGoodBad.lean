import Mathlib
import YangMills.LiteralSU3NormalizedWilsonCollarWeld
import YangMills.LiteralSU3NormalizedRatioPointwise
import YangMills.LiteralSU3WilsonTrajectoryFibre

/-!
# Chart-restricted quadratic action and literal good/bad branches

The logarithm is used only through its measurable indicator on the SU(3) chart
ball. The quadratic representative is therefore measurable on the full
carrier, while the unrestricted quadratic action is recovered only under an
explicit four-link coverage witness.

The branch lemmas keep the literal Wilson and Gaussian weights on the same
internal collar fibre. They expose the pointwise good-fibre estimate and the
normalized good-branch ratio estimate. They do not manufacture the missing
uniform bad-mass or one-step smallness constants.
-/

noncomputable section

namespace RequestProject.YangMills

open MeasureTheory Set
open scoped BigOperators

noncomputable def literalSU3ChartLog (U : SU3Matrix) : Fin 8 → ℝ :=
  letI := Classical.propDecidable
  (Set.indicator (su3ClassCostBall ((1 : ℝ) / 6)) su3LogCoords) U

theorem measurable_literalSU3ChartLog :
    Measurable literalSU3ChartLog := by
  dsimp [literalSU3ChartLog]
  simpa using su3_logCoords_indicator_measurable_public

noncomputable def literalSU3ChartPlaquetteLogCurvature
    {L : ℕ} (U : FourDimensionalGroupLinks SU3Matrix L)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  su3HermMatrix (literalSU3ChartLog (U p.1 p.2.1)) +
    su3HermMatrix
      (literalSU3ChartLog
        (U (fourDimensionalShift p.1 p.2.1) p.2.2)) -
    su3HermMatrix
      (literalSU3ChartLog
        (U (fourDimensionalShift p.1 p.2.2) p.2.1)) -
    su3HermMatrix (literalSU3ChartLog (U p.1 p.2.2))

noncomputable def literalSU3ChartPlaquetteQuadPotential
    {L : ℕ} (U : FourDimensionalGroupLinks SU3Matrix L)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) : ℝ :=
  (1 / 6 : ℝ) *
    su3FrobeniusSq (literalSU3ChartPlaquetteLogCurvature U p)

noncomputable def literalSU3ChartCubeQuadAction
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) : ℝ :=
  β * ∑ p ∈ su3CubePlaquetteSet L x₀ R,
    literalSU3ChartPlaquetteQuadPotential
      (su3CubeTreeGaugeLinks x₀ R links) p

theorem measurable_literalSU3ChartCubeQuadAction
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) :
    Measurable (fun links =>
      literalSU3ChartCubeQuadAction x₀ R links β) := by
  classical
  have hlog : Measurable literalSU3ChartLog :=
    measurable_literalSU3ChartLog
  have htree :
      Measurable (su3CubeTreeGaugeLinks x₀ R :
        FourDimensionalGroupLinks SU3Matrix L →
        FourDimensionalGroupLinks SU3Matrix L) :=
    su3_cube_tree_gauge_transform_measurable L x₀ R
  unfold literalSU3ChartCubeQuadAction
    literalSU3ChartPlaquetteQuadPotential
    literalSU3ChartPlaquetteLogCurvature
  measurability

def LiteralSU3CubeChartCoverage
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) : Prop :=
  ∀ p ∈ su3CubePlaquetteSet L x₀ R,
    su3CubeTreeGaugeLinks x₀ R links p.1 p.2.1 ∈
        su3ClassCostBall ((1 : ℝ) / 6) ∧
    su3CubeTreeGaugeLinks x₀ R links
        (fourDimensionalShift p.1 p.2.1) p.2.2 ∈
        su3ClassCostBall ((1 : ℝ) / 6) ∧
    su3CubeTreeGaugeLinks x₀ R links
        (fourDimensionalShift p.1 p.2.2) p.2.1 ∈
        su3ClassCostBall ((1 : ℝ) / 6) ∧
    su3CubeTreeGaugeLinks x₀ R links p.1 p.2.2 ∈
        su3ClassCostBall ((1 : ℝ) / 6)

theorem literalSU3ChartCubeQuadAction_eq_of_coverage
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ)
    (hcoverage : LiteralSU3CubeChartCoverage x₀ R links) :
    literalSU3ChartCubeQuadAction x₀ R links β =
      su3CubeQuadAction L x₀ R links β := by
  classical
  unfold literalSU3ChartCubeQuadAction su3CubeQuadAction
    literalSU3ChartPlaquetteQuadPotential
    literalSU3ChartPlaquetteLogCurvature
    su3PlaquetteQuadPotential su3PlaquetteLogCurvature
  apply congrArg (fun z : ℝ => β * z)
  apply Finset.sum_congr rfl
  intro p hp
  have h := hcoverage p hp
  simp [literalSU3ChartLog, Set.indicator_of_mem h.1,
    Set.indicator_of_mem h.2.1, Set.indicator_of_mem h.2.2.1,
    Set.indicator_of_mem h.2.2.2]

theorem measurable_literalSU3CollarInsertOnes_internal
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in =>
      su3CollarInsertOnes x₀ R u_in u_col u_ext) := by
  classical
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes,
    su3CollarSplitCombine]
  by_cases ht : IsCubeTreeEdge x₀ (R + 2) x μ
  · simp [ht]
  · simp only [dif_neg ht]
    by_cases h_in : IsCollarInternalCubeLink x₀ R x μ
    · simp only [dif_pos h_in]
      exact measurable_pi_apply ⟨⟨(x, μ), ht⟩, h_in⟩
    · simp only [dif_neg h_in]
      by_cases h_cube : IsCubeLink x₀ (R + 2) x μ
      · simp only [dif_pos h_cube]
        exact measurable_const
      · simp only [dif_neg h_cube]
        exact measurable_const

theorem measurable_literalSU3CollarChartCubeQuadAction
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in =>
      literalSU3ChartCubeQuadAction x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β) :=
  (measurable_literalSU3ChartCubeQuadAction
    L x₀ (R + 2) β).comp
    (measurable_literalSU3CollarInsertOnes_internal x₀ R u_col u_ext)

theorem literalSU3CollarQuadAction_aemeasurable_on_chart
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (chart : Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix))
    (hchart : MeasurableSet chart)
    (hcoverage : ∀ u_in ∈ chart,
      LiteralSU3CubeChartCoverage x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext)) :
    AEMeasurable
      (fun u_in =>
        su3CubeQuadAction L x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)
      ((su3CollarInternalHaar L x₀ R).restrict chart) := by
  have hchart_meas :
      AEMeasurable
        (fun u_in =>
          literalSU3ChartCubeQuadAction x₀ (R + 2)
            (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)
        ((su3CollarInternalHaar L x₀ R).restrict chart) :=
    (measurable_literalSU3CollarChartCubeQuadAction
      x₀ R β u_col u_ext).aemeasurable
  refine hchart_meas.congr ?_
  filter_upwards [ae_restrict_mem hchart] with u_in hu
  exact literalSU3ChartCubeQuadAction_eq_of_coverage
    x₀ (R + 2)
    (su3CollarInsertOnes x₀ R u_in u_col u_ext) β
    (hcoverage u_in hu)

/-- The literal good-fibre pointwise error, now exposed as a branch theorem. -/
theorem literalSU3CollarGoodFiber_pointwise_error
    {L R : ℕ} [NeZero L] (hRL : R + 3 ≤ L) (x₀ : FourDimensionalTorusSite L)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hgood : u_in ∈ literalSU3CollarGoodFiber x₀ R r u_col) :
    |literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in -
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in| ≤
      literalSU3CollarWeightErrorConstant R β r :=
  literalSU3Collar_good_fiber_pointwise_error hRL x₀ hβ hr u_col u_ext u_in hgood

theorem literalSU3CollarGoodFiber_indicator_error
    {L R : ℕ} [NeZero L] (hRL : R + 3 ≤ L) (x₀ : FourDimensionalTorusSite L)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :
    |(literalSU3CollarGoodFiber x₀ R r u_col).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in -
      (literalSU3CollarGoodFiber x₀ R r u_col).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in| ≤
      literalSU3CollarWeightErrorConstant R β r := by
  classical
  by_cases hgood : u_in ∈ literalSU3CollarGoodFiber x₀ R r u_col
  · simp only [Set.indicator_of_mem hgood]
    exact literalSU3CollarGoodFiber_pointwise_error
      hRL x₀ hβ hr u_col u_ext u_in hgood
  · simp only [Set.indicator_of_notMem hgood, sub_zero, abs_zero]
    exact (abs_nonneg _).trans (by
      unfold literalSU3CollarWeightErrorConstant
      positivity)

theorem literalSU3CollarGoodBranch_ratio_bound
    {L R : ℕ} [NeZero L] (hRL : R + 3 ≤ L) (x₀ : FourDimensionalTorusSite L)
    {β r M : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hF : ∀ u_in, |F u_in| ≤ M)
    (hFw : Integrable (fun u_in =>
      F u_in *
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in)
      (su3CollarInternalHaar L x₀ R))
    (hFq : Integrable (fun u_in =>
      F u_in *
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in)
      (su3CollarInternalHaar L x₀ R))
    (hw : Integrable
      ((literalSU3CollarGoodFiber x₀ R r u_col).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext))
      (su3CollarInternalHaar L x₀ R))
    (hq : Integrable
      ((literalSU3CollarGoodFiber x₀ R r u_col).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext))
      (su3CollarInternalHaar L x₀ R))
    (hZw : 0 <
      ∫ u_in,
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in
        ∂(su3CollarInternalHaar L x₀ R))
    (hZq : 0 <
      ∫ u_in,
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in
        ∂(su3CollarInternalHaar L x₀ R))
    (hNq :
      |(∫ u_in, F u_in *
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext ) u_in
        ∂(su3CollarInternalHaar L x₀ R)) /
       (∫ u_in,
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in
        ∂(su3CollarInternalHaar L x₀ R))| ≤ M) :
    |(∫ u_in, F u_in *
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarWilsonWeight x₀ R β u_col u_ext ) u_in
        ∂(su3CollarInternalHaar L x₀ R)) /
       (∫ u_in,
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in
        ∂(su3CollarInternalHaar L x₀ R)) -
     (∫ u_in, F u_in *
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in
        ∂(su3CollarInternalHaar L x₀ R)) /
       (∫ u_in,
        (literalSU3CollarGoodFiber x₀ R r u_col).indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in
        ∂(su3CollarInternalHaar L x₀ R))| ≤
      (M * literalSU3CollarWeightErrorConstant R β r) /
          (∫ u_in,
            (literalSU3CollarGoodFiber x₀ R r u_col).indicator
              (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in
            ∂(su3CollarInternalHaar L x₀ R)) +
        M * (literalSU3CollarWeightErrorConstant R β r /
          (∫ u_in,
            (literalSU3CollarGoodFiber x₀ R r u_col).indicator
              (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in
            ∂(su3CollarInternalHaar L x₀ R))) := by
  apply normalized_integral_ratio_of_pointwise_error_source
    (su3CollarInternalHaar L x₀ R) F
    ((literalSU3CollarGoodFiber x₀ R r u_col).indicator
      (literalSU3CollarWilsonWeight x₀ R β u_col u_ext))
    ((literalSU3CollarGoodFiber x₀ R r u_col).indicator
      (literalSU3CollarGaussianWeight x₀ R β u_col u_ext))
    hM hF
    (literalSU3CollarGoodFiber_indicator_error hRL x₀ hβ hr u_col u_ext)
    hFw hFq hw hq hZw hZq hNq

end RequestProject.YangMills
