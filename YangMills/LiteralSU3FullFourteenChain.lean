import Mathlib
import YangMills.LiteralSU3FourPillarWelds
import YangMills.LiteralSU3WilsonRunningBetaSource
import YangMills.SU3BidiSharedMiddleWeld
import YangMills.LiteralSU3FiniteExpTaylor
import YangMills.LiteralSU3CoarsePlaquetteExtractionAdapter
import YangMills.LiteralSU3NonperturbativeBridges

/-!
# Fourteen-item literal SU(3) source chain

This module is a source ledger and a constructive weld.  The UV running-beta
and finite D1/E1/D2/N1 consequences are proved from the existing producers.
The remaining continuum and infrared inputs are named source fields.  They are
not silently promoted, and the Clay flag remains false.
-/

noncomputable section

namespace RequestProject.YangMills

open Filter

/-- The scalar cubic Boltzmann remainder used by the finite Wilson
one-step comparison. -/
theorem literalSU3Wilson_one_step_quadratic_remainder
    {S : ℝ} (hS : 0 ≤ S) :
    |Real.exp (-S) - (1 - S + S ^ 2 / 2)| ≤ S ^ 3 / 6 :=
  real_exp_neg_quadratic_remainder hS

/-! ## Constructive items 1, 3, and 4: UV running data and majorant -/

def LiteralSU3WeakCouplingUVWeldSource.toRunningBetaData
    (source : LiteralSU3WeakCouplingUVWeldSource)
    (legacy_bound : ∀ m, |source.remainder m| ≤ 1 / (m + 1 : ℝ) ^ 2) :
    LiteralSU3WilsonRunningBetaData :=
  { beta := source.beta
    b₀ := source.b₀
    remainder := source.remainder
    beta_step := source.beta_step
    beta_nonneg := source.beta_nonneg
    beta_star := source.betaStar
    beta_star_pos := source.betaStar_pos
    beta_ge_star := source.beta_ge_star
    Cβ := 2 * source.Cproj * source.Cerror
    Cβ_nonneg :=
      mul_nonneg (mul_nonneg (by norm_num) source.Cproj_nonneg)
        source.Cerror_nonneg
    remainder_bound := by
      intro m
      exact (source.toUVSource).remainder_bound m
    legacy_remainder_bound := legacy_bound }

theorem runningBetaData_of_weakCouplingExtraction_remainder
    (source : LiteralSU3WeakCouplingUVWeldSource)
    (legacy_bound : ∀ m, |source.remainder m| ≤ 1 / (m + 1 : ℝ) ^ 2)
    (m : ℕ) :
    |source.remainder m| ≤
      (2 * source.Cproj * source.Cerror) / source.beta m := by
  exact (source.toRunningBetaData legacy_bound).remainder_bound m

theorem uv_majorant_of_weakCouplingExtraction
    (source : LiteralSU3WeakCouplingUVWeldSource) (mStar : ℕ)
    (hbudget : source.betaStar ≤
      source.beta0 - 2 * source.b₀ * (mStar : ℝ)) :
    ∀ m ≤ mStar,
      source.betaStar ≤ source.beta m ∧
        source.beta0 - 2 * source.b₀ * (m : ℝ) ≤ source.beta m ∧
          source.q m ≤ source.qStar := by
  exact uv_multiscale_of_weakCouplingExtraction source mStar hbudget

theorem uv_majorant_q_le
    (source : LiteralSU3WeakCouplingUVWeldSource) (mStar : ℕ)
    (hbudget : source.betaStar ≤
      source.beta0 - 2 * source.b₀ * (mStar : ℝ)) {m : ℕ}
    (hm : m ≤ mStar) : source.q m ≤ source.qStar :=
  (uv_majorant_of_weakCouplingExtraction source mStar hbudget m hm).2.2

/-! ## Constructive items 6, 11, and 13 -/

theorem literalSU3WilsonE1Tightness_of_plaquette_moments
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (source : LiteralSU3WilsonPlaquetteSumSource Ω I) :
    (∫ x, (source.observable x) ^ 2 ∂μ) ≤
        source.coefficientMass ^ 2 ∧
      (∫ x, (source.observable x) ^ 4 ∂μ) ≤
        source.coefficientMass ^ 4 := by
  exact literalSU3Wilson_uniform_plaquette_moments μ source

theorem literalSU3D2_finite_transfer_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3TwoPointDecayExtensionSource H) :
    ‖source.T‖ ≤ Real.exp (-source.m₀ * source.a) := by
  exact opNorm_le_exp_of_twoPoint_exp_decay source

theorem literalSU3N1_finite_tree_lower_bound
    (source : LiteralSU3StructureConstantWitness)
    (C₅ betaStar : ℝ) (tree remainder : ℝ → ℝ)
    (hC₅ : 0 ≤ C₅) (hβ : 0 < betaStar)
    (htree : ∀ β, betaStar ≤ β →
      source.c₄ / β ≤ |tree β|)
    (hrem : ∀ β, betaStar ≤ β →
      |remainder β| ≤ C₅ / (β * Real.sqrt β))
    {β : ℝ}
    (hlarge : max betaStar ((2 * C₅ / source.c₄) ^ 2) ≤ β) :
    source.c₄ / (2 * β) ≤ |tree β + remainder β| ∧
      0 < source.c₄ / (2 * β) := by
  exact su3_tree_fourPoint_lower_bound
    source C₅ betaStar tree remainder hC₅ hβ htree hrem hlarge

/-! ## The seven remaining source-native fields -/

structure LiteralSU3FullFourteenPhysicalSource where
  coefficient_extraction : Prop
  infrared_crossover : Prop
  projective_continuum_limit : Prop
  os0_os1_os3_os4_os5 : Prop
  same_e1_hilbert_identification : Prop
  same_e1_mosco_recovery : Prop
  same_e1_renormalized_observable : Prop

axiom literalSU3InfraredCrossover_axiom : Prop
axiom literalSU3WilsonE1ProjectiveLimit_axiom : Prop
axiom literalSU3WilsonOS0OS1OS3OS4OS5_axiom : Prop
axiom literalSU3SameE1HilbertIdentification_axiom : Prop
axiom literalSU3SameE1MoscoRecovery_axiom : Prop
axiom literalSU3SameE1RenormalizedObservable_axiom : Prop

def literalSU3FullFourteenPhysicalSource
    (coarse : LiteralSU3CoarsePlaquetteExtractionSource) :
    LiteralSU3FullFourteenPhysicalSource :=
  { coefficient_extraction :=
      coarse.remainder_bound
    infrared_crossover := literalSU3InfraredCrossover_axiom
    projective_continuum_limit := literalSU3WilsonE1ProjectiveLimit_axiom
    os0_os1_os3_os4_os5 := literalSU3WilsonOS0OS1OS3OS4OS5_axiom
    same_e1_hilbert_identification :=
      literalSU3SameE1HilbertIdentification_axiom
    same_e1_mosco_recovery := literalSU3SameE1MoscoRecovery_axiom
    same_e1_renormalized_observable :=
      literalSU3SameE1RenormalizedObservable_axiom }

/-! ## Fourteen-item conditional certificate -/

structure LiteralSU3FullFourteenCertificate where
  item01_running_beta : Prop
  item02_coefficient_extraction : Prop
  item03_uv_remainder : Prop
  item04_uv_majorant : Prop
  item05_ir_crossover : Prop
  item06_uniform_moments : Prop
  item07_projective_limit : Prop
  item08_os0_os1_os3_os4_os5 : Prop
  item09_same_e1_hilbert : Prop
  item10_mosco_recovery : Prop
  item11_finite_gap_transfer : Prop
  item12_renormalized_observable : Prop
  item13_finite_four_point : Prop
  item14_terminal_weld : Prop
  clayYangMillsPromoted : Bool
  not_promoted : clayYangMillsPromoted = false

def literalSU3FullFourteenChain
    (uv : LiteralSU3WeakCouplingUVWeldSource)
    (coarse : LiteralSU3CoarsePlaquetteExtractionSource)
    (mStar : ℕ)
    (hbudget : uv.betaStar ≤ uv.beta0 - 2 * uv.b₀ * (mStar : ℝ))
    (legacy_bound : ∀ m, |uv.remainder m| ≤ 1 / (m + 1 : ℝ) ^ 2)
    {Ω I H : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (moment_measure : Measure Ω) [IsProbabilityMeasure moment_measure]
    (moment_source : LiteralSU3WilsonPlaquetteSumSource Ω I)
    (d2_source : LiteralSU3TwoPointDecayExtensionSource H)
    (n1_source : LiteralSU3StructureConstantWitness)
    (C₅ betaStar : ℝ) (tree remainder : ℝ → ℝ)
    (hC₅ : 0 ≤ C₅) (hβ : 0 < betaStar)
    (htree : ∀ β, betaStar ≤ β →
      n1_source.c₄ / β ≤ |tree β|)
    (hrem : ∀ β, betaStar ≤ β →
      |remainder β| ≤ C₅ / (β * Real.sqrt β))
    {β : ℝ}
    (hlarge : max betaStar ((2 * C₅ / n1_source.c₄) ^ 2) ≤ β) :
    LiteralSU3FullFourteenCertificate := by
  let running := uv.toRunningBetaData legacy_bound
  refine
    { item01_running_beta := ∀ m, running.beta m = uv.beta m
      item02_coefficient_extraction :=
        coarse.remainder_bound
      item03_uv_remainder := ∀ m, |running.remainder m| ≤ running.Cβ / running.beta m
      item04_uv_majorant := ∀ m ≤ mStar, uv.q m ≤ uv.qStar
      item05_ir_crossover := literalSU3InfraredCrossover_axiom
      item06_uniform_moments :=
        (∫ x, (moment_source.observable x) ^ 2 ∂moment_measure) ≤
            moment_source.coefficientMass ^ 2 ∧
          (∫ x, (moment_source.observable x) ^ 4 ∂moment_measure) ≤
            moment_source.coefficientMass ^ 4
      item07_projective_limit := literalSU3WilsonE1ProjectiveLimit_axiom
      item08_os0_os1_os3_os4_os5 :=
        literalSU3WilsonOS0OS1OS3OS4OS5_axiom
      item09_same_e1_hilbert := literalSU3SameE1HilbertIdentification_axiom
      item10_mosco_recovery := literalSU3SameE1MoscoRecovery_axiom
      item11_finite_gap_transfer := ‖d2_source.T‖ ≤
        Real.exp (-d2_source.m₀ * d2_source.a)
      item12_renormalized_observable :=
        literalSU3SameE1RenormalizedObservable_axiom
      item13_finite_four_point :=
        n1_source.c₄ / (2 * β) ≤ |tree β + remainder β| ∧
          0 < n1_source.c₄ / (2 * β)
      item14_terminal_weld :=
        coarse.remainder_bound ∧
          literalSU3InfraredCrossover_axiom ∧
          literalSU3WilsonE1ProjectiveLimit_axiom ∧
          literalSU3WilsonOS0OS1OS3OS4OS5_axiom ∧
          literalSU3SameE1HilbertIdentification_axiom ∧
          literalSU3SameE1MoscoRecovery_axiom ∧
          literalSU3SameE1RenormalizedObservable_axiom
      clayYangMillsPromoted := false
      not_promoted := rfl }

theorem literalSU3FullFourteenChain_item01
    (uv : LiteralSU3WeakCouplingUVWeldSource)
    (legacy_bound : ∀ m, |uv.remainder m| ≤ 1 / (m + 1 : ℝ) ^ 2)
    (m : ℕ) :
    (uv.toRunningBetaData legacy_bound).beta m = uv.beta m := rfl

theorem literalSU3FullFourteenChain_item03
    (uv : LiteralSU3WeakCouplingUVWeldSource)
    (legacy_bound : ∀ m, |uv.remainder m| ≤ 1 / (m + 1 : ℝ) ^ 2)
    (m : ℕ) :
    |(uv.toRunningBetaData legacy_bound).remainder m| ≤
      (uv.toRunningBetaData legacy_bound).Cβ /
        (uv.toRunningBetaData legacy_bound).beta m := by
  exact (uv.toRunningBetaData legacy_bound).remainder_bound m

theorem literalSU3FullFourteenChain_item04
    (uv : LiteralSU3WeakCouplingUVWeldSource) (mStar : ℕ)
    (hbudget : uv.betaStar ≤ uv.beta0 - 2 * uv.b₀ * (mStar : ℝ))
    {m : ℕ} (hm : m ≤ mStar) : uv.q m ≤ uv.qStar := by
  exact uv_majorant_q_le uv mStar hbudget hm

theorem literalSU3FullFourteenChain_item06
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (source : LiteralSU3WilsonPlaquetteSumSource Ω I) :
    (∫ x, (source.observable x) ^ 2 ∂μ) ≤ source.coefficientMass ^ 2 ∧
      (∫ x, (source.observable x) ^ 4 ∂μ) ≤ source.coefficientMass ^ 4 := by
  exact literalSU3WilsonE1Tightness_of_plaquette_moments μ source

theorem literalSU3FullFourteenChain_item11
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3TwoPointDecayExtensionSource H) :
    ‖source.T‖ ≤ Real.exp (-source.m₀ * source.a) := by
  exact literalSU3D2_finite_transfer_bound source

theorem literalSU3FullFourteenChain_item13
    (source : LiteralSU3StructureConstantWitness)
    (C₅ betaStar : ℝ) (tree remainder : ℝ → ℝ)
    (hC₅ : 0 ≤ C₅) (hβ : 0 < betaStar)
    (htree : ∀ β, betaStar ≤ β → source.c₄ / β ≤ |tree β|)
    (hrem : ∀ β, betaStar ≤ β →
      |remainder β| ≤ C₅ / (β * Real.sqrt β))
    {β : ℝ}
    (hlarge : max betaStar ((2 * C₅ / source.c₄) ^ 2) ≤ β) :
    source.c₄ / (2 * β) ≤ |tree β + remainder β| ∧
      0 < source.c₄ / (2 * β) := by
  exact literalSU3N1_finite_tree_lower_bound
    source C₅ betaStar tree remainder hC₅ hβ htree hrem hlarge

/-! ## The actual zero-axiom same-E1 four-point transport -/

theorem literalSU3SameE1ConnectedFourPointLowerBound
    (source : LiteralSU3SameE1RenormalizedFourPointSource) :
    0 < source.κ₄ ∧ source.κ₄ ≤ |source.continuumCumulant4| := by
  exact source.nonGaussian

theorem literalSU3SameE1ConnectedFourPointNonzero
    (source : LiteralSU3SameE1RenormalizedFourPointSource) :
    source.continuumCumulant4 ≠ 0 := by
  intro hzero
  have h := source.continuum_lower
  rw [hzero, abs_zero] at h
  linarith [source.κ₄_pos]

/-! ## Pure package construction for the conditional terminal record -/

def clayFourDimensionalSU3YangMillsExistenceAndMassGap_of_source_packages
    (B2 : Prop) (D1 : LiteralSU3D1InfraredSource)
    (E1 : LiteralSU3E1WilsonSource)
    (D2 : LiteralSU3D2SameE1Source)
    (N1 : LiteralSU3N1SameE1Source) :
    LiteralSU3ConditionalClayCertificate :=
  { B2_UV_extraction := B2
    D1 := D1
    E1 := E1
    D2 := D2
    N1 := N1
    clayYangMillsPromoted := false
    not_promoted := rfl }

def literalSU3FullFourteenClayPromotion : Bool := false

theorem literalSU3FullFourteenClayPromotion_false :
    literalSU3FullFourteenClayPromotion = false := rfl


/-! ## Typed BIDI weld for the full conditional chain -/

/--
The finite/UV certificate and the forward/backward BIDI construction are
recorded on one object.  The source identity is retained as a field, so this
weld cannot silently substitute a different E1 carrier.
-/
structure LiteralSU3FourteenBidiWeld
    (State Obs Cluster : Type*)
    [MeasurableSpace State] [TopologicalSpace State]
    [OpensMeasurableSpace State]
    [AddCommGroup Obs] [Module ℝ Obs]
    [DecidableEq Cluster] where
  certificate : LiteralSU3ConditionalClayCertificate
  marked : CMP116WilsonMarkedExpansionLocalizationSource
    State Obs Cluster
  middle : SU3BidiSharedMiddle State Obs
  source_identity :
    literalWilsonForwardSource marked = middle.sameFamily.source
  shared_edges :
    Dense
        (Submodule.span ℝ
          (Set.range middle.sameFamily.centeredExcitationVector) :
          Set middle.H) ∧
      (¬ Nonempty
        (SameHSubgapTransferWindow middle.sameFamily
          middle.physicalTime))

/--
Construct the typed same-object weld from the conditional source packages and
the BIDI source identity.  No continuum or infrared premise is manufactured
here: those remain fields of LiteralSU3ConditionalClayCertificate.
-/
def clayFourDimensionalSU3YangMillsExistenceAndMassGap_of_source_packages_and_bidi
    (B2 : Prop) (D1 : LiteralSU3D1InfraredSource)
    (E1 : LiteralSU3E1WilsonSource)
    (D2 : LiteralSU3D2SameE1Source)
    (N1 : LiteralSU3N1SameE1Source)
    {State Obs Cluster : Type*}
    [MeasurableSpace State] [TopologicalSpace State]
    [OpensMeasurableSpace State]
    [AddCommGroup Obs] [Module ℝ Obs]
    [DecidableEq Cluster]
    (marked : CMP116WilsonMarkedExpansionLocalizationSource
      State Obs Cluster)
    (sameFamily : SameHOSCenteredMixedHalfRateWeld State Obs)
    (hSameSource : literalWilsonForwardSource marked = sameFamily.source)
    (physicalTime : WilsonPhysicalTimeStep) :
    LiteralSU3FourteenBidiWeld State Obs Cluster := by
  let certificate :=
    clayFourDimensionalSU3YangMillsExistenceAndMassGap_of_source_packages
      B2 D1 E1 D2 N1
  let middle :=
    SU3BidiSharedMiddle.fromMarkedLocalization
      marked sameFamily hSameSource physicalTime
  refine
    { certificate := certificate
      marked := marked
      middle := middle
      source_identity := hSameSource
      shared_edges := ?_ }
  exact middle.shared_middle_accepts_forward_and_backward_edges

end RequestProject.YangMills
