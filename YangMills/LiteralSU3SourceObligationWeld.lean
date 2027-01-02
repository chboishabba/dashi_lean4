import Mathlib
import YangMills.LiteralSU3FullFourteenChain
import YangMills.LiteralSU3NextPhaseWeld

/-!
# Literal SU3 source-obligation weld

This module is a same-object adapter for the source-native obligations. It
does not manufacture the Wilson comparison, infrared crossover, changing-cutoff
limit, Mosco recovery, or renormalized observable. Instead it consumes the
repository's existing typed source records and exposes the exact propositions
required by the older conditional certificate.

In particular, the E1, D2, and N1 fields below all come from one
LiteralSU3NextPhaseSource; no carrier is silently substituted between them.
-/

noncomputable section

namespace RequestProject.YangMills

open Filter MeasureTheory Set

/-- All remaining physical inputs, carried on the existing same-object types. -/
structure LiteralSU3ExactSourceBundle
    (Ω Test H : Type*)
    [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  coarse : LiteralSU3CoarsePlaquetteComparisonData
  infrared : LiteralSU3InfraredCrossoverSource
  e1 : LiteralSU3WilsonE1OS0OS5Source Ω Test
  d2 : LiteralSU3SameE1MoscoGapWeld H
  n1 : LiteralSU3SameE1RenormalizedFourPointSource

/-- The coarse comparison is converted to the existing extraction source
without changing its Wilson observable or its normalized expectations. -/
def LiteralSU3ExactSourceBundle.coarseExtraction
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    LiteralSU3CoarsePlaquetteExtractionSource :=
  literalSU3CoarsePlaquetteExtractionSource_of_comparison source.coarse

/-- The infrared fields exported by the typed crossover source. -/
def LiteralSU3ExactSourceBundle.d1
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    LiteralSU3D1InfraredSource :=
  { infraredCrossover :=
      ∀ m, source.infrared.crossover ≤ m →
        |source.infrared.trajectory.increment m| ≤
          source.infrared.tailC *
            source.infrared.tailQ ^ (m - source.infrared.crossover)
    allScaleKP := source.infrared.trajectory.q_lt_one
    summableTrajectoryIncrement :=
      Summable
        (fun m =>
          |source.infrared.trajectory.increment
            (m + source.infrared.crossover)|) }

/-- The E1 fields exported by the existing continuum moment/reflection source.
The probability law, finite-prefix projective identity, and OS2 are all
available from source.e1.base; OS0/OS1/OS3/OS4/OS5 remain exactly the
source fields carried by LiteralSU3WilsonE1OS0OS5Source. -/
def LiteralSU3ExactSourceBundle.e1Source
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    LiteralSU3E1WilsonSource :=
  { tightness :=
      ∀ m, IsTightMeasureSet
        {ν : Measure (Fin m → ℝ) |
          ∃ p ∈ Set.range (source.e1.base.moments.family.marginal m),
            ((p : ProbabilityMeasure (Fin m → ℝ)) :
              Measure (Fin m → ℝ)) = ν}
    projectiveConsistency :=
      ∀ n, source.e1.base.projective_prefix n
    continuumMeasure :=
      IsProbabilityMeasure source.e1.base.continuumMeasure
    OS0_analyticity := source.e1.os0_analyticity
    OS1_euclideanCovariance := source.e1.os1_euclidean_covariance
    OS3_permutationSymmetry := source.e1.os3_permutation_symmetry
    OS4_clustering := source.e1.os4_clustering
    OS5_growth := source.e1.os5_growth }

/-- The D2 fields exported by the same E1 Hilbert/Mosco weld. -/
def LiteralSU3ExactSourceBundle.d2Source
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    LiteralSU3D2SameE1Source :=
  { sameE1HilbertIdentification := source.d2.sameE1Hilbert
    moscoRecovery := source.d2.moscoRecovery
    vacuumProjectionContinuity := source.d2.vacuumProjectionContinuity
    positiveVacuumOrthogonalGap :=
      0 < source.d2.gap ∧
        ∀ (t : ℝ≥0)
          (x : vacuumOrthogonalSubmodule source.d2.semigroup.vacuum),
          ‖source.d2.semigroup.excitationTransfer t x‖ ≤
            Real.exp (-source.d2.gap * t) * ‖(x : H)‖ }

/-- The N1 fields exported by the same-E1 renormalized four-point source. -/
def LiteralSU3ExactSourceBundle.n1Source
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    LiteralSU3N1SameE1Source :=
  { renormalizedObservable :=
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ |source.n1.continuumCumulant4|
    κ₄ := source.n1.κ₄
    κ₄_pos := source.n1.κ₄_pos
    connectedFourPointLowerBound :=
      source.n1.κ₄ ≤ |source.n1.continuumCumulant4| }

/-- A concrete D1/E1/D2/N1 package from the same typed source object. -/
def LiteralSU3ExactSourceBundle.conditionalCertificate
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    LiteralSU3ConditionalClayCertificate :=
  clayFourDimensionalSU3YangMillsExistenceAndMassGap_of_source_packages
    source.coarseExtraction.remainder_bound
    source.d1
    source.e1Source
    source.d2Source
    source.n1Source

theorem LiteralSU3ExactSourceBundle.infrared_tail_summable
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    Summable
      (fun m =>
        |source.infrared.trajectory.increment
          (m + source.infrared.crossover)|) :=
  source.infrared.tail_summable

theorem LiteralSU3ExactSourceBundle.e1_os2_and_probability
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    IsProbabilityMeasure source.e1.base.continuumMeasure ∧
      RealCountableObservableNormMomentSource.ProjectiveCylinderOSPositive
        source.e1.base.moments
        source.e1.base.reflection.cylinderReflectedProduct :=
  source.e1.same_probability_and_os2

theorem LiteralSU3ExactSourceBundle.e1_os0_to_os5
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    source.e1.os0_analyticity ∧
      source.e1.os1_euclidean_covariance ∧
      source.e1.os3_permutation_symmetry ∧
      source.e1.os4_clustering ∧
      source.e1.os5_growth :=
  source.e1.os0_to_os5

theorem LiteralSU3ExactSourceBundle.d2_positive_gap
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    0 < source.d2.gap :=
  source.d2.positive_gap

theorem LiteralSU3ExactSourceBundle.n1_continuum_lower
    {Ω Test H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3ExactSourceBundle Ω Test H) :
    0 < source.n1.κ₄ ∧
      source.n1.κ₄ ≤ |source.n1.continuumCumulant4| :=
  source.n1.nonGaussian

end RequestProject.YangMills
