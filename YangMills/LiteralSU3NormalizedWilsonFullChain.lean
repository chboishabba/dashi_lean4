import Mathlib
import YangMills.LiteralSU3NormalizedWilsonCollarWeld
import YangMills.LiteralSU3SameTrajectoryRGIncrement
import YangMills.ProjectiveCylinderPhysicalReflectionWeld
import YangMills.CountableObservableNormMomentContinuum
import YangMills.OSVacuumContinuousExcitation
import YangMills.OSCenteredSpectralNoPollution

/-!
# Literal SU(3) normalized Wilson: source-native full-chain weld

This file is the shared-middle owner for the normalized collar route.  It does
not manufacture the physical smallness estimate.  Instead it makes every
quantity in that estimate a typed field of the *same* Wilson fibre and then
derives the ratio, trajectory, E1, D2, and N1 consumers from those fields.

The distinction matters: the denominator floor and the measurable Gaussian
weight are proved on the literal finite fibre; the pointwise good-collar
comparison and the uniform trajectory majorant remain explicit source fields.
No alternate measure, cutoff family, or terminal Clay proposition is selected.
-/

noncomputable section

namespace RequestProject.YangMills

open Filter MeasureTheory
open scoped BigOperators

/-! ## Concrete finite-fibre denominator and Gaussian facts -/

theorem literalSU3CollarWilsonWeight_integrable
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Integrable
      (fun u_in => literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in)
      (su3CollarInternalHaar L x₀ R) := by
  refine Integrable.of_bound
    (measurable_literalSU3CollarWilsonWeight x₀ R β u_col u_ext).aestronglyMeasurable
    1 ?_
  filter_upwards [] with u_in
  rw [Real.norm_eq_abs, abs_of_pos]
  · exact (su3_wilson_weight_bounded L β hβ _).2
  · exact (su3_wilson_weight_bounded L β hβ _).1

theorem literalSU3CollarGaussianWeight_nonneg
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :
    0 ≤ literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in := by
  unfold literalSU3CollarGaussianWeight
  exact (Real.exp_pos _).le

theorem literalSU3CollarGaussianWeight_le_one
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :
    literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in ≤ 1 := by
  unfold literalSU3CollarGaussianWeight
  rw [Real.exp_le_one_iff]
  have hq : 0 ≤ su3CubeQuadAction L x₀ (R + 2)
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) β :=
    su3CubeQuadAction_nonneg L x₀ (R + 2)
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) hβ
  have hr : 0 ≤ su3CollarRestAction L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β :=
    su3CollarRestAction_nonneg L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) hβ
  linarith

/-!
`su3LogCoords` is intentionally only known to be measurable on the chart
ball in the current source.  The next theorem therefore takes the exact
global Gaussian-weight measurability witness as a source field, and derives
integrability constructively from the literal nonnegative bounded weight.
-/
structure LiteralSU3GaussianWeightMeasurabilitySource
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  measurable : Measurable
    (fun u_in => literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)

theorem literalSU3CollarGaussianWeight_integrable
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (source : LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext) :
    Integrable
      (fun u_in => literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)
      (su3CollarInternalHaar L x₀ R) := by
  refine Integrable.of_bound source.measurable.aestronglyMeasurable 1 ?_
  filter_upwards [] with u_in
  rw [Real.norm_eq_abs, abs_of_nonneg
    (literalSU3CollarGaussianWeight_nonneg x₀ R hβ u_col u_ext u_in)]
  exact literalSU3CollarGaussianWeight_le_one x₀ R hβ u_col u_ext u_in

theorem literalSU3Collar_local_denominator_floor
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    literalSU3CollarDenominatorFloor L β ≤
      ∫ u_in, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
        ∂(su3CollarInternalHaar L x₀ R) :=
  literalSU3CollarWilsonWeight_denominator_floor x₀ R hβ u_col u_ext

/-!
The following record is the concrete same-object instantiation point.  Its
only non-algebraic fields are the Gaussian chart measurability witness and the
two normalized branch decompositions.  The Wilson denominator floor itself is
not a field: it is supplied by the literal finite-fibre theorem above.
-/
structure LiteralSU3CollarNormalizedSource
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ
  r M δ ε : ℝ
  hβ : 0 ≤ β
  hM : 0 ≤ M
  hδ : 0 ≤ δ
  hε : 0 ≤ ε
  hF : ∀ u_in, |F u_in| ≤ M
  gaussianMeasurability :
    LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext
  hFw : Integrable
    (fun u_in => F u_in * literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in)
    (su3CollarInternalHaar L x₀ R)
  hFq : Integrable
    (fun u_in => F u_in * literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)
    (su3CollarInternalHaar L x₀ R)
  hZq : 0 < ∫ u_in,
    literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
    ∂(su3CollarInternalHaar L x₀ R)
  hNq : |(
    ∫ u_in, F u_in * literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
      ∂(su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
        ∂(su3CollarInternalHaar L x₀ R))| ≤ M
  Wbad Wgood Qbad Qgood : ℝ
  hWdecomp :
    (∫ u_in, F u_in * literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
      ∂(su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
        ∂(su3CollarInternalHaar L x₀ R)) = Wbad + Wgood
  hQdecomp :
    (∫ u_in, F u_in * literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
      ∂(su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
        ∂(su3CollarInternalHaar L x₀ R)) = Qbad + Qgood
  hWbad : |Wbad| ≤ M * δ
  hQbad : |Qbad| ≤ M * δ
  hGood : |Wgood - Qgood| ≤ ε

def LiteralSU3CollarNormalizedSource.toFibreEstimate
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext) :
    LiteralSU3NormalizedWilsonFibreEstimate
      (su3CollarInternalHaar L x₀ R) := by
  let μ := su3CollarInternalHaar L x₀ R
  let w := literalSU3CollarWilsonWeight x₀ R β u_col u_ext
  let q := literalSU3CollarGaussianWeight x₀ R β u_col u_ext
  let z := literalSU3CollarDenominatorFloor L β
  have hz : 0 < z := literalSU3CollarDenominatorFloor_pos L β
  have hfloor : z ≤ ∫ u_in, w u_in ∂μ := by
    exact literalSU3Collar_local_denominator_floor x₀ R
      source.hβ u_col u_ext
  have hZw : 0 < ∫ u_in, w u_in ∂μ := lt_of_lt_of_le hz hfloor
  have hqmeas := source.gaussianMeasurability.measurable
  have hqint : Integrable q μ := by
    exact literalSU3CollarGaussianWeight_integrable x₀ R
      source.hβ u_col u_ext source.gaussianMeasurability
  have hwint : Integrable w μ := by
    exact literalSU3CollarWilsonWeight_integrable x₀ R
      source.hβ u_col u_ext
  refine
    { F := source.F
      w := w
      q := q
      good := literalSU3CollarGoodFiber x₀ R source.r u_col
      M := source.M
      δ := source.δ
      ε := source.ε
      hβ := source.hβ
      hM := source.hM
      hδ := source.hδ
      hε := source.hε
      hz := hz
      hfloor := hfloor
      hFw := source.hFw
      hFq := source.hFq
      hw := hwint
      hq := hqint
      hZw := hZw
      hZq := source.hZq
      hF := source.hF
      hNq := source.hNq
      Wbad := source.Wbad
      Wgood := source.Wgood
      Qbad := source.Qbad
      Qgood := source.Qgood
      hWdecomp := source.hWdecomp
      hQdecomp := source.hQdecomp
      hWbad := source.hWbad
      hQbad := source.hQbad
      hGood := source.hGood }

theorem literalSU3CollarNormalizedSource.ratio_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext) :
    |(∫ u_in, source.F u_in * literalSU3CollarWilsonWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in, literalSU3CollarWilsonWeight
          x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) -
      (∫ u_in, source.F u_in * literalSU3CollarGaussianWeight
        x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in, literalSU3CollarGaussianWeight
          x₀ R β u_col u_ext u_in ∂(su3CollarInternalHaar L x₀ R))| ≤
      2 * source.M * source.δ + source.ε := by
  exact (source.toFibreEstimate).ratio_bound (su3CollarInternalHaar L x₀ R)

/-! ## Weighted good/bad transport and normalized ratio -/

structure LiteralSU3NormalizedWilsonFibreEstimate
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] where
  F w q : X → ℝ
  good : Set X
  M δ ε z : ℝ
  hM : 0 ≤ M
  hδ : 0 ≤ δ
  hε : 0 ≤ ε
  hz : 0 < z
  hfloor : z ≤ ∫ x, w x ∂μ
  hFw : Integrable (fun x => F x * w x) μ
  hFq : Integrable (fun x => F x * q x) μ
  hw : Integrable w μ
  hq : Integrable q μ
  hZw : 0 < ∫ x, w x ∂μ
  hZq : 0 < ∫ x, q x ∂μ
  hF : ∀ x, |F x| ≤ M
  hNq : |(∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤ M
  Wbad Wgood Qbad Qgood : ℝ
  hWdecomp :
    (∫ x, F x * w x ∂μ) / (∫ x, w x ∂μ) = Wbad + Wgood
  hQdecomp :
    (∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ) = Qbad + Qgood
  hWbad : |Wbad| ≤ M * δ
  hQbad : |Qbad| ≤ M * δ
  hGood : |Wgood - Qgood| ≤ ε

theorem LiteralSU3NormalizedWilsonFibreEstimate.ratio_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (source : LiteralSU3NormalizedWilsonFibreEstimate μ) :
    |(∫ x, source.F x * source.w x ∂μ) / (∫ x, source.w x ∂μ) -
        (∫ x, source.F x * source.q x ∂μ) / (∫ x, source.q x ∂μ)| ≤
      2 * source.M * source.δ + source.ε := by
  rw [source.hWdecomp, source.hQdecomp]
  exact collar_averaged_comparison_of_good_bad
    source.Wbad source.Qbad source.Wgood source.Qgood
    source.M source.δ source.ε
    (collar_bad_branch_two_measure_bound
      source.Wbad source.Qbad source.M source.δ
      source.hM source.hδ source.hWbad source.hQbad)
    source.hGood source.hM source.hδ source.hε

theorem LiteralSU3NormalizedWilsonFibreEstimate.ratio_bound_using_floor
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (source : LiteralSU3NormalizedWilsonFibreEstimate μ) :
    |(∫ x, source.F x * source.w x ∂μ) / (∫ x, source.w x ∂μ) -
        (∫ x, source.F x * source.q x ∂μ) / (∫ x, source.q x ∂μ)| ≤
      2 * source.M * source.δ + source.ε := by
  exact LiteralSU3NormalizedWilsonFibreEstimate.ratio_bound μ source

/-! ## Uniform concrete `C`, `q`, and the same trajectory -/

structure LiteralSU3UniformCollarMajorant where
  increment : ℕ → ℝ
  C q : ℝ
  C_nonneg : 0 ≤ C
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  bound : ∀ m, |increment m| ≤ C * q ^ m

def LiteralSU3UniformCollarMajorant.toRG
    (source : LiteralSU3UniformCollarMajorant)
    (collar : ℕ → LiteralSU3CollarStepDatum)
    (hEq : ∀ m, source.increment m = (collar m).increment) :
    LiteralSU3SameTrajectoryRGIncrement :=
  literalSU3SameTrajectoryRGIncrement_of_geometric
    source.increment collar hEq source.q_nonneg source.q_lt_one
    source.C_nonneg source.bound

theorem LiteralSU3UniformCollarMajorant.tsum_bound
    (source : LiteralSU3UniformCollarMajorant) :
    (∑' m, |source.increment m|) ≤ source.C / (1 - source.q) :=
  sameTrajectory_abs_tsum_le_geometric source.increment
    source.q_nonneg source.q_lt_one source.C_nonneg source.bound

structure LiteralSU3InfraredCrossoverMajorant where
  base : LiteralSU3UniformCollarMajorant
  crossover : ℕ
  tailC tailQ : ℝ
  tailC_nonneg : 0 ≤ tailC
  tailQ_nonneg : 0 ≤ tailQ
  tailQ_lt_one : tailQ < 1
  tail_bound : ∀ m, crossover ≤ m →
    |base.increment m| ≤ tailC * tailQ ^ (m - crossover)

theorem LiteralSU3InfraredCrossoverMajorant.tail_summable
    (source : LiteralSU3InfraredCrossoverMajorant) :
    Summable (fun m => |source.base.increment (m + source.crossover)|) := by
  have hbound : ∀ m, |source.base.increment (m + source.crossover)| ≤
      source.tailC * source.tailQ ^ m := by
    intro m
    simpa [Nat.add_sub_cancel_left] using
      source.tail_bound (m + source.crossover) (by omega)
  exact sameTrajectory_summable_abs_of_geometric_majorant _
    source.tailQ_nonneg source.tailQ_lt_one source.tailC_nonneg hbound

/-! ## E1, D2, and N1 on the same trajectory -/

structure LiteralSU3FullChainSource where
  trajectory : LiteralSU3UniformCollarMajorant
  collar : ℕ → LiteralSU3CollarStepDatum
  trajectory_eq : ∀ m, trajectory.increment m = (collar m).increment
  continuumValue : ℝ
  continuum_same_object :
    continuumValue = sameTrajectoryContinuumValue
      (trajectory.toRG collar trajectory_eq)
  transferDecay : ℕ → ℝ
  gap : ℝ
  gap_pos : 0 < gap
  transfer_decay_bound : ∀ n, |transferDecay n| ≤ Real.exp (-gap * n)
  cumulant : ℝ
  κ₄ : ℝ
  κ₄_pos : 0 < κ₄
  cumulant_lower : κ₄ ≤ |cumulant|

def LiteralSU3FullChainSource.e1
    (source : LiteralSU3FullChainSource) : LiteralSU3SameTrajectoryE1Source :=
  { rg := source.trajectory.toRG source.collar source.trajectory_eq
    continuumValue := source.continuumValue
    sameObject := source.continuum_same_object }

def LiteralSU3FullChainSource.d2
    (source : LiteralSU3FullChainSource) : LiteralSU3SameTrajectoryD2Source :=
  { rg := source.trajectory.toRG source.collar source.trajectory_eq
    continuumValue := source.continuumValue
    transferDecay := source.transferDecay
    gap := source.gap
    gap_pos := source.gap_pos
    decay_bound := source.transfer_decay_bound
    sameE1 := source.continuum_same_object }

def LiteralSU3FullChainSource.n1
    (source : LiteralSU3FullChainSource) : LiteralSU3SameTrajectoryN1Source :=
  { rg := source.trajectory.toRG source.collar source.trajectory_eq
    continuumValue := source.continuumValue
    cumulant := source.cumulant
    κ₄ := source.κ₄
    κ₄_pos := source.κ₄_pos
    cumulant_lower := source.cumulant_lower
    sameE1 := source.continuum_same_object }

theorem literalSU3FullChain_e1_converges
    (source : LiteralSU3FullChainSource) :
    Tendsto
      (sameTrajectoryPartialValue
        (source.trajectory.toRG source.collar source.trajectory_eq))
      atTop (𝓝 source.continuumValue) :=
  literalSU3SameTrajectoryE1 source.e1

theorem literalSU3FullChain_same_object
    (source : LiteralSU3FullChainSource) :
    source.e1.rg = source.d2.rg ∧ source.e1.rg = source.n1.rg := by
  rfl

theorem literalSU3FullChain_d2_gap_source
    (source : LiteralSU3FullChainSource) :
    0 < source.d2.gap ∧
      (∀ n, |source.d2.transferDecay n| ≤ Real.exp (-source.d2.gap * n)) := by
  exact ⟨source.d2.gap_pos, source.d2.decay_bound⟩

theorem literalSU3FullChain_n1_nonGaussian
    (source : LiteralSU3FullChainSource) :
    0 < source.n1.κ₄ ∧ source.n1.κ₄ ≤ |source.n1.cumulant| := by
  exact ⟨source.n1.κ₄_pos, source.n1.cumulant_lower⟩

/-! ## Actual E1 measure/projective/OS2 consumer on the same source -/

structure LiteralSU3ContinuumOSSource
    (Ω Test : Type*) [MeasurableSpace Ω] where
  moments : RealCountableObservableNormMomentSource Ω
  reflection : PhysicalCylinderReflectionWeld Ω Test
  sameMomentSource : reflection.source = moments

noncomputable def LiteralSU3ContinuumOSSource.continuumMeasure
    {Ω Test : Type*} [MeasurableSpace Ω]
    (source : LiteralSU3ContinuumOSSource Ω Test) :
    Measure (ℕ → ℝ) :=
  source.moments.globalMeasure

theorem LiteralSU3ContinuumOSSource.isProbability
    {Ω Test : Type*} [MeasurableSpace Ω]
    (source : LiteralSU3ContinuumOSSource Ω Test) :
    IsProbabilityMeasure source.continuumMeasure := by
  infer_instance

theorem LiteralSU3ContinuumOSSource.marginal_tight
    {Ω Test : Type*} [MeasurableSpace Ω]
    (source : LiteralSU3ContinuumOSSource Ω Test) (m : ℕ) :
    IsTightMeasureSet
      {ν : Measure (Fin m → ℝ) |
        ∃ p ∈ Set.range (source.moments.family.marginal m),
          ((p : ProbabilityMeasure (Fin m → ℝ)) : Measure (Fin m → ℝ)) = ν} :=
  source.moments.marginal_tight m

theorem LiteralSU3ContinuumOSSource.projective_prefix
    {Ω Test : Type*} [MeasurableSpace Ω]
    (source : LiteralSU3ContinuumOSSource Ω Test) (n : ℕ) :
    source.continuumMeasure.map (frestrictLe n) =
      (realFinSuccLawToIic n
        (source.moments.diagonal.limit (n + 1)) :
        Measure ((i : Finset.Iic n) → ℝ)) := by
  exact source.moments.globalMeasure_prefix n

theorem LiteralSU3ContinuumOSSource.os2
    {Ω Test : Type*} [MeasurableSpace Ω]
    (source : LiteralSU3ContinuumOSSource Ω Test) :
    RealCountableObservableNormMomentSource.ProjectiveCylinderOSPositive
      source.moments
      source.reflection.cylinderReflectedProduct := by
  rw [← source.sameMomentSource]
  exact source.reflection.physical_cylinder_os_positive

/-!
The preceding four theorems are the constructive E1 portion already available
from the literal moment source: one probability law, tight finite prefixes,
projective recovery, and OS2 on the same reflected cylinder.  OS0/OS1/OS3/OS4/
OS5 and the physical Wilson moment source remain fields rather than being
silently inferred from the scalar RG trajectory.
-/

structure LiteralSU3SameE1MoscoGapSource where
  continuumValue : ℝ
  sameTrajectoryValue : ℝ
  sameTrajectory : continuumValue = sameTrajectoryValue
  moscoRecovery : Prop
  vacuumProjectionContinuity : Prop
  positiveVacuumOrthogonalGap : Prop

theorem literalSU3SameE1MoscoGapSource_same_value
    (source : LiteralSU3SameE1MoscoGapSource) :
    source.continuumValue = source.sameTrajectoryValue :=
  source.sameTrajectory

structure LiteralSU3SameE1RenormalizedUrsellSource where
  observable : ℝ
  cumulant4 : ℝ
  κ₄ : ℝ
  κ₄_pos : 0 < κ₄
  surviving_lower_bound : κ₄ ≤ |cumulant4|

theorem literalSU3SameE1RenormalizedUrsellSource_nonGaussian
    (source : LiteralSU3SameE1RenormalizedUrsellSource) :
    0 < source.κ₄ ∧ source.κ₄ ≤ |source.cumulant4| :=
  ⟨source.κ₄_pos, source.surviving_lower_bound⟩

/-!
The finite normalized weld is now one object.  The remaining physical work is
visible in the constructor fields above: a source must provide the literal
pointwise collar estimate, a uniform trajectory majorant, a same-E1 transfer
decay, and a same-E1 renormalized cumulant.  Nothing downstream can silently
replace one of those objects.
-/

def literalSU3FullChainClayPromotion : Bool := false

theorem literalSU3FullChainClayPromotion_false :
    literalSU3FullChainClayPromotion = false := rfl

end RequestProject.YangMills
