import Mathlib
import YangMills.LiteralSU3NormalizedWilsonFullChain
import YangMills.LiteralSU3CollarGibbsFubini
import YangMills.OSVacuumContinuousExcitation

/-!
# Literal SU(3) next-phase welds

This file pays the algebraic and measure-theoretic part of the next phase on
the same literal Wilson carrier.  It does not replace the physical source
estimates by terminal propositions.  In particular, the local chart mass,
the uniform one-step smallness inequality, the running-coupling remainder,
the Wilson moment source, Mosco recovery, and the renormalized cumulant are
typed inputs to the corresponding consumers below.

The useful point is that every consumer now has the exact same object in its
statement: the Wilson fibre, the collar event, the beta trajectory, the E1
moment source, the OS Hilbert space, and the renormalized observable cannot be
silently changed between phases.
-/

noncomputable section

namespace RequestProject.YangMills

open Filter MeasureTheory Set
open scoped BigOperators

/-! ## 1. Chart-local denominator floor -/

structure LiteralSU3ChartLocalDenominatorSource
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] where
  chart : Set X
  chart_measurable : MeasurableSet chart
  w : X → ℝ
  w_measurable : Measurable w
  w_integrable : Integrable w μ
  w_nonneg : ∀ x, 0 ≤ w x
  z : ℝ
  z_nonneg : 0 ≤ z
  z_pos : 0 < z
  pointwise_floor : ∀ x ∈ chart, z ≤ w x
  chart_mass_pos : 0 < (μ chart).toReal

theorem LiteralSU3ChartLocalDenominatorSource.chart_floor
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (source : LiteralSU3ChartLocalDenominatorSource μ) :
    0 < source.z * (μ source.chart).toReal ∧
      source.z * (μ source.chart).toReal ≤ ∫ x, source.w x ∂μ := by
  have hconst_int : Integrable
      (source.chart.indicator (fun _ : X => source.z)) μ := by
    exact (integrable_const source.z).indicator source.chart_measurable
  have hw_ind : Integrable (source.chart.indicator source.w) μ := by
    exact source.w_integrable.indicator source.chart_measurable
  have hle : ∀ᵐ x ∂μ,
      source.chart.indicator (fun _ : X => source.z) x ≤
        source.chart.indicator source.w x := by
    filter_upwards [] with x
    by_cases hx : x ∈ source.chart
    · simp only [Set.indicator_of_mem hx]
      exact source.pointwise_floor x hx
    · simp only [Set.indicator_of_notMem hx]
      exact source.w_nonneg x
  have hint := integral_mono_ae hconst_int hw_ind hle
  have hleft :
      (∫ x, source.chart.indicator (fun _ : X => source.z) x ∂μ) =
        source.z * (μ source.chart).toReal := by
    have hind : source.chart.indicator (fun _ : X => source.z) =
        fun x => source.z * source.chart.indicator (fun _ : X => (1 : ℝ)) x := by
      funext x
      by_cases hx : x ∈ source.chart <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    rw [hind, integral_const_mul,
      MeasureTheory.integral_indicator_one source.chart_measurable,
      MeasureTheory.Measure.real_def]
    rfl
  constructor
  · exact mul_pos source.z_pos source.chart_mass_pos
  · rw [← hleft]
    exact hint

/-! The existing finite Wilson floor is a concrete instance of the same
source-facing denominator shape.  The stronger chart-floor input above is the
one consumed by the normalized comparison. -/

theorem literalSU3CollarChartLocalDenominatorFloor
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    0 < literalSU3CollarDenominatorFloor L β ∧
      literalSU3CollarDenominatorFloor L β ≤
        ∫ u_in, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
          ∂(su3CollarInternalHaar L x₀ R) := by
  exact ⟨literalSU3CollarDenominatorFloor_pos L β,
    literalSU3Collar_local_denominator_floor x₀ R hβ u_col u_ext⟩

theorem literalSU3ChartProductMass_pos
    {I : Type*} [Fintype I] {r : ℝ} (hr : 0 < r) :
    0 < (Measure.pi (fun _ : I =>
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix)))
      (Set.univ.pi (fun _ : I => su3ClassCostBall r)) := by
  rw [MeasureTheory.Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ]
  exact pow_pos (su3_class_cost_ball_haar_pos hr) _

theorem literalSU3ChartProductMass_lower_bound
    {I : Type*} [Fintype I] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ (1 : ℝ) / 6) :
    (su3HaarBallLowerCoeff * r ^ 4) ^ Fintype.card I ≤
      ((Measure.pi (fun _ : I =>
        ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
          Measure SU3Matrix)))
        (Set.univ.pi (fun _ : I => su3ClassCostBall r))).toReal := by
  have hball := su3_class_cost_ball_quantitative_lower_bound hr0 hr1
  have hmeasure :
      (Measure.pi (fun _ : I =>
        ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
          Measure SU3Matrix)))
          (Set.univ.pi (fun _ : I => su3ClassCostBall r)) =
        (((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
          Measure SU3Matrix) (su3ClassCostBall r)) ^ Fintype.card I := by
    rw [MeasureTheory.Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ]
  rw [hmeasure, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ (by positivity) hball _

def literalSU3CollarChartFloorSource
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (hr1 : r ≤ (1 : ℝ) / 6)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    LiteralSU3ChartLocalDenominatorSource
      (su3CollarInternalHaar L x₀ R) := by
  let chart : Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
    Set.univ.pi (fun _ => su3ClassCostBall r)
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    literalSU3CollarWilsonWeight x₀ R β u_col u_ext
  let z : ℝ := literalSU3CollarDenominatorFloor L β
  have hchart : MeasurableSet chart := by
    dsimp [chart]
    exact MeasurableSet.univ_pi fun _ =>
      (isOpen_su3_class_cost_ball r).measurableSet
  have hmass : 0 < ((su3CollarInternalHaar L x₀ R) chart).toReal := by
    have hpos : 0 < (su3CollarInternalHaar L x₀ R) chart := by
      dsimp [su3CollarInternalHaar, chart]
      exact literalSU3ChartProductMass_pos hr
    exact ENNReal.toReal_pos (ne_of_gt hpos)
      (MeasureTheory.measure_ne_top _ _)
  refine
    { chart := chart
      chart_measurable := hchart
      w := w
      w_measurable := by
        exact measurable_literalSU3CollarWilsonWeight x₀ R β u_col u_ext
      w_integrable := by
        exact literalSU3CollarWilsonWeight_integrable x₀ R hβ u_col u_ext
      w_nonneg := by
        intro u_in
        exact (su3_wilson_weight_bounded L β hβ
          (su3CollarInsertOnes x₀ R u_in u_col u_ext)).1.le
      z := z
      z_nonneg := (literalSU3CollarDenominatorFloor_pos L β).le
      z_pos := literalSU3CollarDenominatorFloor_pos L β
      pointwise_floor := by
        intro u_in _
        dsimp [z, w, literalSU3CollarWilsonWeight]
        have hact := (four_dimensional_class_action_bounds L su3ClassCost
          su3_class_cost_bounds
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) β hβ).2
        have hact' : fourDimensionalClassAction L su3ClassCost
            (su3CollarInsertOnes x₀ R u_in u_col u_ext) β ≤
            12 * β * (L ^ 4 : ℝ) := by
          simpa [su3_four_dimensional_plaquette_set_card, mul_assoc,
            mul_comm, mul_left_comm] using hact
        exact Real.exp_le_exp.mpr (neg_le_neg hact')
      chart_mass_pos := hmass }

theorem literalSU3CollarChartLocalFloor_concrete
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (hr1 : r ≤ (1 : ℝ) / 6)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    0 < literalSU3CollarDenominatorFloor L β *
        ((su3CollarInternalHaar L x₀ R)
          (Set.univ.pi (fun _ : SU3CollarInternalNonTreeIndex L x₀ R =>
            su3ClassCostBall r))).toReal ∧
      literalSU3CollarDenominatorFloor L β *
          ((su3CollarInternalHaar L x₀ R)
            (Set.univ.pi (fun _ : SU3CollarInternalNonTreeIndex L x₀ R =>
              su3ClassCostBall r))).toReal ≤
        ∫ u_in, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
          ∂(su3CollarInternalHaar L x₀ R) := by
  simpa [literalSU3CollarChartFloorSource, literalSU3ChartLocalDenominatorSource]
    using (LiteralSU3ChartLocalDenominatorSource.chart_floor
      (su3CollarInternalHaar L x₀ R)
      (literalSU3CollarChartFloorSource x₀ R hβ hr hr1 u_col u_ext))

/-! ## 2. Gaussian-weight measurability and integrability -/

theorem literalSU3GaussianWeightMeasurable_of_quadraticAction
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hquad : Measurable (fun u_in =>
      su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)) :
    Measurable (fun u_in =>
      literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in) := by
  unfold literalSU3CollarGaussianWeight
  exact Real.measurable_exp.comp hquad.neg

def LiteralSU3GaussianWeightMeasurabilitySource.ofQuadraticAction
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hquad : Measurable (fun u_in =>
      su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)) :
    LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext :=
  { measurable := literalSU3GaussianWeightMeasurable_of_quadraticAction
      x₀ R β u_col u_ext hquad }

/-! ## 3. Weighted good-collar Fubini transport -/

theorem literalSU3CollarWeightedGoodMass_fubini
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {β : ℝ} (hβ : 0 ≤ β)
    (E : Set (FourDimensionalGroupLinks SU3Matrix L))
    (hE : MeasurableSet E) :
    (∫ links, E.indicator (fun _ => (1 : ℝ))
        (su3CubeTreeGaugeLinks x₀ (R + 2) links)
        ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L))) =
      (1 / su3WilsonPartition L β) *
        ∫ q : (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
            (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix),
          (∫ u_in,
            E.indicator (fun _ => (1 : ℝ))
              (su3CollarInsertOnes x₀ R u_in q.1 q.2) *
            Real.exp (-(fourDimensionalClassAction L su3ClassCost
              (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))
            ∂(su3CollarInternalHaar L x₀ R))
          ∂((su3CollarBoundaryHaar L x₀ R).prod
            (su3CollarExternalHaar L x₀ R)) := by
  let G : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    E.indicator (fun _ => (1 : ℝ))
  have hG_meas : Measurable G := hE.indicator measurable_const
  have hG_bnd : ∀ links, |G links| ≤ (1 : ℝ) := by
    intro links
    by_cases hlinks : links ∈ E
    · simp [G, hlinks]
    · simp [G, hlinks]
  have h := su3_collar_gibbs_fubini_identity L hRL x₀ hβ G hG_meas hG_bnd
  simpa [G] using h

theorem literalSU3CollarWeightedBadMass_le
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {β δ : ℝ} (hβ : 0 ≤ β)
    (E : Set (FourDimensionalGroupLinks SU3Matrix L))
    (hE : MeasurableSet E)
    (hprob : 1 - δ ≤
      ((((su3FiniteWilsonProbability L β hβ :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real E))) :
    ((((su3FiniteWilsonProbability L β hβ :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)).real Eᶜ) ≤ δ := by
  have htotal :
      ((((su3FiniteWilsonProbability L β hβ :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real Set.univ) = 1 := by
    simp
  have hcomp := measureReal_compl hE
  rw [htotal] at hcomp
  linarith

theorem literalSU3CollarSmallFieldWeightedGoodMass_fubini
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {β : ℝ} (hβ : 0 ≤ β)
    (hE : MeasurableSet (su3CollarSmallFieldEvent L x₀ R β)) :
    (∫ links, (su3CollarSmallFieldEvent L x₀ R β).indicator (fun _ => (1 : ℝ))
        (su3CubeTreeGaugeLinks x₀ (R + 2) links)
        ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L))) =
      (1 / su3WilsonPartition L β) *
        ∫ q : (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
            (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix),
          (∫ u_in,
            (su3CollarSmallFieldEvent L x₀ R β).indicator (fun _ => (1 : ℝ))
              (su3CollarInsertOnes x₀ R u_in q.1 q.2) *
            Real.exp (-(fourDimensionalClassAction L su3ClassCost
              (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))
            ∂(su3CollarInternalHaar L x₀ R))
          ∂((su3CollarBoundaryHaar L x₀ R).prod
            (su3CollarExternalHaar L x₀ R)) := by
  exact literalSU3CollarWeightedGoodMass_fubini L hRL x₀ hβ
    (su3CollarSmallFieldEvent L x₀ R β) hE

/-! The good event has no hidden dependence on the internal fibre.  This is
the exact same-object indicator identity needed before applying the weighted
Fubini transport to a normalized collar conditional. -/
theorem literalSU3CollarSmallFieldIndicator_eq_colSet
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (x₀ : FourDimensionalTorusSite L) (β : ℝ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    (su3CollarSmallFieldEvent L x₀ R β).indicator (fun _ => (1 : ℝ))
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) =
      (su3CollarSmallFieldColSet L x₀ R β).indicator (fun _ => (1 : ℝ)) u_col := by
  by_cases h : su3CollarInsertOnes x₀ R u_in u_col u_ext ∈
      su3CollarSmallFieldEvent L x₀ R β
  · rw [Set.indicator_of_mem h]
    rw [Set.indicator_of_mem ((su3CollarSmallFieldEvent_eq_preimage
      L hRL x₀ β u_in u_col u_ext).mp h)]
  · rw [Set.indicator_of_notMem h]
    have hcol : u_col ∉ su3CollarSmallFieldColSet L x₀ R β := by
      intro hcol
      exact h ((su3CollarSmallFieldEvent_eq_preimage
        L hRL x₀ β u_in u_col u_ext).mpr hcol)
    rw [Set.indicator_of_notMem hcol]

/-! Direct transport from the literal even-torus small-field probability to
the weighted bad-mass estimate. -/
theorem literalSU3CollarWeightedBadMass_from_literal_probability
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (hEven : Even L) (x₀ : FourDimensionalTorusSite L)
    {β δ : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta (R + 2) δ ≤ β)
    (hE : MeasurableSet (su3CollarSmallFieldEvent L x₀ R β)) :
    (((su3FiniteWilsonProbability L β
        (by linarith [su3_gaussian_cube_beta_ge_one (R + 2) δ]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)).real
        (su3CollarSmallFieldEvent L x₀ R β)ᶜ) ≤ δ := by
  apply literalSU3CollarWeightedBadMass_le L hRL x₀
    (by linarith [su3_gaussian_cube_beta_ge_one (R + 2) δ])
    (su3CollarSmallFieldEvent L x₀ R β) hE
  exact su3_even_L_collar_small_field_prob L hEven hRL x₀ hδ hβ

/-! ## 4. Concrete one-step smallness -/

theorem literalSU3CollarOneStepQ_lt_one
    (L R : ℕ) (β r M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hQ : literalSU3CollarNormalizedErrorConstant L R β r M δ < 1) :
    literalSU3CollarContractionQ L R β r M δ < 1 := by
  exact (literalSU3Collar_concrete_C_and_Q L R β r M δ
    hM hδ hβ hr hQ).2

theorem literalSU3CollarOneStepQ_nonneg
    (L R : ℕ) (β r M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    0 ≤ literalSU3CollarContractionQ L R β r M δ := by
  exact literalSU3Collar_concrete_Q_nonneg L R β r M δ hM hδ hβ hr

structure LiteralSU3UniformOneStepSource where
  C q : ℝ
  C_nonneg : 0 ≤ C
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  increment : ℕ → ℝ
  bound : ∀ m, |increment m| ≤ C * q ^ m

def LiteralSU3UniformOneStepSource.toMajorant
    (source : LiteralSU3UniformOneStepSource) :
    LiteralSU3UniformCollarMajorant :=
  { increment := source.increment
    C := source.C
    q := source.q
    C_nonneg := source.C_nonneg
    q_nonneg := source.q_nonneg
    q_lt_one := source.q_lt_one
    bound := source.bound }

/-! ## 5. Running beta and crossover -/

structure LiteralSU3RunningBetaSource where
  beta : ℕ → ℝ
  b₀ : ℝ
  remainder : ℕ → ℝ
  beta_step : ∀ m, beta (m + 1) = beta m - b₀ + remainder m
  remainder_bound : ∀ m, |remainder m| ≤ 1 / (m + 1 : ℝ) ^ 2
  beta_nonneg : ∀ m, 0 ≤ beta m

theorem LiteralSU3RunningBetaSource.beta_iterate
    (source : LiteralSU3RunningBetaSource) (n : ℕ) :
    source.beta n = source.beta 0 - (n : ℝ) * source.b₀ +
      ∑ m in Finset.range n, source.remainder m := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [source.beta_step n, ih]
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      ring

structure LiteralSU3InfraredCrossoverSource where
  trajectory : LiteralSU3UniformOneStepSource
  crossover : ℕ
  tailC tailQ : ℝ
  tailC_nonneg : 0 ≤ tailC
  tailQ_nonneg : 0 ≤ tailQ
  tailQ_lt_one : tailQ < 1
  tail_bound : ∀ m, crossover ≤ m →
    |trajectory.increment m| ≤ tailC * tailQ ^ (m - crossover)

theorem LiteralSU3InfraredCrossoverSource.tail_summable
    (source : LiteralSU3InfraredCrossoverSource) :
    Summable (fun m => |source.trajectory.increment (m + source.crossover)|) := by
  have hbound : ∀ m, |source.trajectory.increment (m + source.crossover)| ≤
      source.tailC * source.tailQ ^ m := by
    intro m
    simpa [Nat.add_sub_cancel_left] using
      source.tail_bound (m + source.crossover) (by omega)
  exact sameTrajectory_summable_abs_of_geometric_majorant _
    source.tailQ_nonneg source.tailQ_lt_one source.tailC_nonneg hbound

/-! ## 6. E1 OS0--OS5 source -/

structure LiteralSU3WilsonE1OS0OS5Source
    (Ω Test : Type*) [MeasurableSpace Ω] where
  base : LiteralSU3ContinuumOSSource Ω Test
  os0_analyticity : Prop
  os1_euclidean_covariance : Prop
  os3_permutation_symmetry : Prop
  os4_clustering : Prop
  os5_growth : Prop

theorem LiteralSU3WilsonE1OS0OS5Source.same_probability_and_os2
    {Ω Test : Type*} [MeasurableSpace Ω]
    (source : LiteralSU3WilsonE1OS0OS5Source Ω Test) :
    IsProbabilityMeasure source.base.continuumMeasure ∧
      RealCountableObservableNormMomentSource.ProjectiveCylinderOSPositive
        source.base.moments source.base.reflection.cylinderReflectedProduct := by
  exact ⟨source.base.isProbability, source.base.os2⟩

theorem LiteralSU3WilsonE1OS0OS5Source.os0_to_os5
    {Ω Test : Type*} [MeasurableSpace Ω]
    (source : LiteralSU3WilsonE1OS0OS5Source Ω Test) :
    source.os0_analyticity ∧ source.os1_euclidean_covariance ∧
      source.os3_permutation_symmetry ∧ source.os4_clustering ∧ source.os5_growth :=
  ⟨source.os0_analyticity, source.os1_euclidean_covariance,
    source.os3_permutation_symmetry, source.os4_clustering, source.os5_growth⟩

/-! ## 7. Same-E1 Hilbert/Mosco/gap source -/

structure LiteralSU3SameE1MoscoGapWeld
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  semigroup : OSVacuumStronglyContinuousSemigroup H
  sameE1Hilbert : Prop
  moscoRecovery : Prop
  vacuumProjectionContinuity : Prop
  gap : ℝ
  gap_pos : 0 < gap
  vacuumOrthogonalDecay : ∀ (t : ℝ≥0)
    (x : vacuumOrthogonalSubmodule semigroup.vacuum),
      ‖semigroup.excitationTransfer t x‖ ≤
        Real.exp (-gap * t) * ‖(x : H)‖

theorem LiteralSU3SameE1MoscoGapWeld.positive_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3SameE1MoscoGapWeld H) : 0 < source.gap :=
  source.gap_pos

/-! ## 8. Same-E1 renormalized four-point lower bound -/

structure LiteralSU3SameE1RenormalizedFourPointSource where
  cumulant4 : ℕ → ℝ
  continuumCumulant4 : ℝ
  κ₄ : ℝ
  κ₄_pos : 0 < κ₄
  finite_lower : ∀ᶠ n in atTop, κ₄ ≤ |cumulant4 n|
  sameE1_limit : Tendsto cumulant4 atTop (𝓝 continuumCumulant4)

theorem LiteralSU3SameE1RenormalizedFourPointSource.continuum_lower
    (source : LiteralSU3SameE1RenormalizedFourPointSource) :
    source.κ₄ ≤ |source.continuumCumulant4| := by
  exact le_of_tendsto source.sameE1_limit.abs source.finite_lower

theorem LiteralSU3SameE1RenormalizedFourPointSource.nonGaussian
    (source : LiteralSU3SameE1RenormalizedFourPointSource) :
    0 < source.κ₄ ∧ source.κ₄ ≤ |source.continuumCumulant4| :=
  ⟨source.κ₄_pos, source.continuum_lower⟩

/-! A single same-object bundle for the next consumer. -/

structure LiteralSU3NextPhaseSource
    (Ω Test H : Type*)
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  e1 : LiteralSU3WilsonE1OS0OS5Source Ω Test
  d2 : LiteralSU3SameE1MoscoGapWeld H
  n1 : LiteralSU3SameE1RenormalizedFourPointSource

def literalSU3NextPhaseClayPromotion : Bool := false

theorem literalSU3NextPhaseClayPromotion_false :
    literalSU3NextPhaseClayPromotion = false := rfl

end RequestProject.YangMills
