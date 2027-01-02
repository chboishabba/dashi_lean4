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
