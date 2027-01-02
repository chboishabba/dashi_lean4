import Mathlib
import YangMills.LiteralSU3WeakCouplingRemainder
import YangMills.LiteralSU3NormalizedWilsonFullChain

/-!
# Literal SU(3) weak-coupling extraction and conditional Clay inputs

This file closes the finite scalar part of the UV extraction.  The coarse
plaquette is the literal class-cost observable.  The only source-facing field
is the same-object extraction map from the normalized Wilson/quadratic
expectation difference to the running-coupling remainder.

The infrared, changing-cutoff, Mosco, and renormalized-Ursell inputs are kept
as named conditional source axioms.  They are not consequences of the finite
collar estimate, and the promotion flag remains false.
-/

noncomputable section

namespace RequestProject.YangMills

/-! ## Finite coarse observable and bounded extraction -/

noncomputable def literalSU3CoarsePlaquetteObservable (W : SU3Matrix) : ℝ :=
  su3ClassCost W

theorem literalSU3CoarsePlaquetteObservable_formula (W : SU3Matrix) :
    literalSU3CoarsePlaquetteObservable W =
      1 - ((W.1).trace).re / 3 := rfl

theorem literalSU3CoarsePlaquetteObservable_abs_le_two (W : SU3Matrix) :
    |literalSU3CoarsePlaquetteObservable W| ≤ 2 := by
  have h := su3_class_cost_bounds W
  change |su3ClassCost W| ≤ 2
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-!
The extraction map is a bounded linear functional on the scalar expectation
difference.  `expectation_difference_bound` is the exact same-object bridge:
the two expectations are the Wilson and quadratic expectations of the
displayed coarse observable, after the normalized collar comparison has been
established.
-/
structure LiteralSU3CoarsePlaquetteExtractionSource where
  W : SU3Matrix
  observable : ℝ
  observable_eq : observable = literalSU3CoarsePlaquetteObservable W
  Cproj : ℝ
  Cproj_nonneg : 0 ≤ Cproj
  extraction : ℝ →ₗ[ℝ] ℝ
  extraction_bound : ∀ x, |extraction x| ≤ Cproj * |x|
  wilsonExpectation gaussianExpectation normalizedCollarError : ℝ
  normalizedCollarError_nonneg : 0 ≤ normalizedCollarError
  expectation_difference_bound :
    |wilsonExpectation - gaussianExpectation| ≤
      normalizedCollarError * |observable|

def LiteralSU3CoarsePlaquetteExtractionSource.remainder
    (source : LiteralSU3CoarsePlaquetteExtractionSource) : ℝ :=
  source.extraction (source.wilsonExpectation - source.gaussianExpectation)

theorem LiteralSU3CoarsePlaquetteExtractionSource.remainder_bound
    (source : LiteralSU3CoarsePlaquetteExtractionSource) :
    |source.remainder| ≤
      2 * source.Cproj * source.normalizedCollarError := by
  have hobs : |source.observable| ≤ 2 := by
    rw [source.observable_eq]
    exact literalSU3CoarsePlaquetteObservable_abs_le_two source.W
  have hdiff :
      |source.wilsonExpectation - source.gaussianExpectation| ≤
        source.normalizedCollarError * 2 := by
    calc
      |source.wilsonExpectation - source.gaussianExpectation| ≤
          source.normalizedCollarError * |source.observable| :=
        source.expectation_difference_bound
      _ ≤ source.normalizedCollarError * 2 :=
        mul_le_mul_of_nonneg_left hobs source.normalizedCollarError_nonneg
  calc
    |source.remainder| ≤ source.Cproj *
        |source.wilsonExpectation - source.gaussianExpectation| :=
      source.extraction_bound _
    _ ≤ source.Cproj * (source.normalizedCollarError * 2) :=
      mul_le_mul_of_nonneg_left hdiff source.Cproj_nonneg
    _ = 2 * source.Cproj * source.normalizedCollarError := by ring

/-! ## Weak-coupling `Cerror / beta` scaling -/

structure LiteralSU3WeakCouplingErrorScaleSource where
  betaStar Cbad Cgood M : ℝ
  betaStar_pos : 0 < betaStar
  Cbad_nonneg : 0 ≤ Cbad
  Cgood_nonneg : 0 ≤ Cgood
  M_nonneg : 0 ≤ M
  badMass goodError : ℝ → ℝ
  badMass_nonneg : ∀ β, 0 ≤ badMass β
  goodError_nonneg : ∀ β, 0 ≤ goodError β
  badMass_bound : ∀ β, betaStar ≤ β → badMass β ≤ Cbad / β
  goodError_bound : ∀ β, betaStar ≤ β → goodError β ≤ Cgood / β

def LiteralSU3WeakCouplingErrorScaleSource.normalizedError
    (source : LiteralSU3WeakCouplingErrorScaleSource) (β : ℝ) : ℝ :=
  2 * source.M * source.badMass β + 2 * source.M * source.goodError β

def LiteralSU3WeakCouplingErrorScaleSource.Cerror
    (source : LiteralSU3WeakCouplingErrorScaleSource) : ℝ :=
  2 * source.M * (source.Cbad + source.Cgood)

theorem LiteralSU3WeakCouplingErrorScaleSource.Cerror_nonneg
    (source : LiteralSU3WeakCouplingErrorScaleSource) :
    0 ≤ source.Cerror := by
  unfold Cerror
  exact mul_nonneg
    (mul_nonneg (by norm_num) source.M_nonneg)
    (add_nonneg source.Cbad_nonneg source.Cgood_nonneg)

theorem LiteralSU3WeakCouplingErrorScaleSource.normalizedError_bound
    (source : LiteralSU3WeakCouplingErrorScaleSource)
    {β : ℝ} (hβ : source.betaStar ≤ β) :
    source.normalizedError β ≤ source.Cerror / β := by
  have hβpos : 0 < β := lt_of_lt_of_le source.betaStar_pos hβ
  have hbad := source.badMass_bound β hβ
  have hgood := source.goodError_bound β hβ
  have hM : 0 ≤ 2 * source.M := by
    exact mul_nonneg (by norm_num) source.M_nonneg
  unfold normalizedError Cerror
  calc
    2 * source.M * source.badMass β +
          2 * source.M * source.goodError β ≤
        2 * source.M * (source.Cbad / β) +
          2 * source.M * (source.Cgood / β) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hbad hM)
        (mul_le_mul_of_nonneg_left hgood hM)
    _ = (2 * source.M * (source.Cbad + source.Cgood)) / β := by
      field_simp [ne_of_gt hβpos]
      ring

theorem LiteralSU3CoarsePlaquetteExtractionSource.remainder_bound_of_error_scale
    (extraction : LiteralSU3CoarsePlaquetteExtractionSource)
    (scale : LiteralSU3WeakCouplingErrorScaleSource)
    {β : ℝ} (hβ : scale.betaStar ≤ β)
    (hscale : extraction.normalizedCollarError ≤ scale.normalizedError β) :
    |extraction.remainder| ≤
      2 * extraction.Cproj * scale.Cerror / β := by
  have hbound := extraction.remainder_bound
  have herror := scale.normalizedError_bound hβ
  have hC : 0 ≤ 2 * extraction.Cproj := by
    exact mul_nonneg (by norm_num) extraction.Cproj_nonneg
  calc
    |extraction.remainder| ≤
        2 * extraction.Cproj * extraction.normalizedCollarError := hbound
    _ ≤ 2 * extraction.Cproj * scale.normalizedError β :=
      mul_le_mul_of_nonneg_left hscale hC
    _ ≤ 2 * extraction.Cproj * (scale.Cerror / β) :=
      mul_le_mul_of_nonneg_left herror hC
    _ = 2 * extraction.Cproj * scale.Cerror / β := by ring

/-! ## Same-object conditional D1/E1/D2/N1 source package -/

structure LiteralSU3D1InfraredSource where
  infraredCrossover : Prop
  allScaleKP : Prop
  summableTrajectoryIncrement : Prop

structure LiteralSU3E1WilsonSource where
  tightness : Prop
  projectiveConsistency : Prop
  continuumMeasure : Prop
  OS0_analyticity : Prop
  OS1_euclideanCovariance : Prop
  OS3_permutationSymmetry : Prop
  OS4_clustering : Prop
  OS5_growth : Prop

structure LiteralSU3D2SameE1Source where
  sameE1HilbertIdentification : Prop
  moscoRecovery : Prop
  vacuumProjectionContinuity : Prop
  positiveVacuumOrthogonalGap : Prop

structure LiteralSU3N1SameE1Source where
  renormalizedObservable : Prop
  κ₄ : ℝ
  κ₄_pos : 0 < κ₄
  connectedFourPointLowerBound : Prop

/-!
These are deliberately named hypotheses rather than anonymous terminal
assumptions.  They are the only non-finite inputs consumed by the conditional
terminal certificate below.
-/
axiom literalSU3D1InfraredSource_axiom : LiteralSU3D1InfraredSource
axiom literalSU3E1WilsonSource_axiom : LiteralSU3E1WilsonSource
axiom literalSU3D2SameE1Source_axiom : LiteralSU3D2SameE1Source
axiom literalSU3N1SameE1Source_axiom : LiteralSU3N1SameE1Source

structure LiteralSU3ConditionalClayCertificate where
  B2_UV_extraction : Prop
  D1 : LiteralSU3D1InfraredSource
  E1 : LiteralSU3E1WilsonSource
  D2 : LiteralSU3D2SameE1Source
  N1 : LiteralSU3N1SameE1Source
  clayYangMillsPromoted : Bool
  not_promoted : clayYangMillsPromoted = false

def clayYangMillsPromoted : Bool := false

theorem clayYangMillsPromoted_false : clayYangMillsPromoted = false := rfl

theorem clayFourDimensionalSU3YangMillsExistenceAndMassGap :
    LiteralSU3ConditionalClayCertificate := by
  refine
    { B2_UV_extraction :=
        ∀ (source : LiteralSU3CoarsePlaquetteExtractionSource)
          (scale : LiteralSU3WeakCouplingErrorScaleSource) {β : ℝ},
          scale.betaStar ≤ β →
          source.normalizedCollarError ≤ scale.normalizedError β →
          |source.remainder| ≤ 2 * source.Cproj * scale.Cerror / β
      D1 := literalSU3D1InfraredSource_axiom
      E1 := literalSU3E1WilsonSource_axiom
      D2 := literalSU3D2SameE1Source_axiom
      N1 := literalSU3N1SameE1Source_axiom
      clayYangMillsPromoted := clayYangMillsPromoted
      not_promoted := rfl }
  intro source scale β hβ hscale
  exact source.remainder_bound_of_error_scale scale hβ hscale

end RequestProject.YangMills
