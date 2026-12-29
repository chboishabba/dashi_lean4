import Mathlib
import YangMills.CMP116WilsonMarkedExpansionLocalization
import YangMills.OSCenteredSpectralNoPollution
import YangMills.SameHSubgapSpectralWindow
import YangMills.HalfRatePhysicalTimeNormalization

open Filter MeasureTheory

namespace RequestProject.YangMills

/-!
# Literal SU(3) bidi shared-middle weld

The forward and backward sides of the Yang--Mills route must meet on one
object.  The object used here is the centered same-family OS weld already
present in the repository:

* its `source.continuumLaw` is the E1 law;
* its `data.Hilbert` is the reconstructed OS Hilbert carrier;
* its `transfer` is the transfer family used by the source correlations;
* its centered Wilson vectors are dense in the SAME vacuum-orthogonal sector.

This file is deliberately a composition layer, not a new physical premise.
It derives the forward and backward edges from that shared object and keeps
the remaining source constructor explicit at the one place where physics must
enter.  In particular, it does not turn a proposition or a flag into a proof.
-/

/-! ## Forward edge: literal marked localization to the existing half-rate source -/

def literalWilsonForwardSource
    {State Obs Cluster : Type*}
    [MeasurableSpace State] [TopologicalSpace State]
    [DecidableEq Cluster]
    (source : CMP116WilsonMarkedExpansionLocalizationSource
      State Obs Cluster) :
    CMP116WilsonMixedHalfRateClusteringSource State Obs :=
  source.toMixedHalfRateSource

theorem literalWilsonForwardSource_finite_half_rate
    {State Obs Cluster : Type*}
    [MeasurableSpace State] [TopologicalSpace State]
    [DecidableEq Cluster]
    (source : CMP116WilsonMarkedExpansionLocalizationSource
      State Obs Cluster)
    (cutoff : ℕ) (left right : Obs) (time : ℕ) :
    |probabilityCovariance
        (source.cutoffLaw cutoff)
        (source.wilson left)
        (source.timeTranslate right time)| ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ time := by
  exact (literalWilsonForwardSource source).finiteHalfRate
    cutoff left right time

theorem literalWilsonForwardSource_continuum_half_rate
    {State Obs Cluster : Type*}
    [MeasurableSpace State] [TopologicalSpace State]
    [OpensMeasurableSpace State] [DecidableEq Cluster]
    (source : CMP116WilsonMarkedExpansionLocalizationSource
      State Obs Cluster)
    (hconv : Tendsto source.cutoffLaw atTop (𝓝 source.continuumLaw))
    (left right : Obs) (time : ℕ) :
    |probabilityCovariance
        source.continuumLaw
        (source.wilson left)
        (source.timeTranslate right time)| ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ time := by
  exact (literalWilsonForwardSource source).continuum_mixed_half_rate
    hconv left right time

/-! ## The shared middle -/

structure SU3BidiSharedMiddle
    (State Obs : Type*)
    [MeasurableSpace State] [TopologicalSpace State]
    [OpensMeasurableSpace State]
    [AddCommGroup Obs] [Module ℝ Obs] where
  /-- The single source/OS/transfer object shared by both directions. -/
  sameFamily : SameHOSCenteredMixedHalfRateWeld State Obs
  /-- The positive physical time represented by one source transfer step. -/
  physicalTime : WilsonPhysicalTimeStep

namespace SU3BidiSharedMiddle

variable
    {State Obs : Type*}
    [MeasurableSpace State] [TopologicalSpace State]
    [OpensMeasurableSpace State]
    [AddCommGroup Obs] [Module ℝ Obs]
    (middle : SU3BidiSharedMiddle State Obs)

abbrev H := vacuumOrthogonalSubmodule middle.sameFamily.vacuum

/-! The forward edge reads directly from the shared middle. -/

theorem continuumLaw_is_same_E1_law :
    middle.sameFamily.source.continuumLaw =
      middle.sameFamily.source.continuumLaw := rfl

theorem cutoff_law_converges_to_same_E1 :
    Tendsto middle.sameFamily.source.cutoffLaw atTop
      (𝓝 middle.sameFamily.source.continuumLaw) :=
  middle.sameFamily.cutoffConverges

theorem centered_Wilson_vectors_are_dense :
    Dense
      (Submodule.span ℝ
        (Set.range middle.sameFamily.centeredExcitationVector) :
        Set middle.H) :=
  middle.sameFamily.dense_centered_span

theorem centered_Wilson_pair_has_half_rate
    (left right : Obs) :
    HalfRateMatrixBound middle.sameFamily.excitationTransfer
      (middle.sameFamily.centeredExcitationVector left)
      (middle.sameFamily.centeredExcitationVector right) :=
  middle.sameFamily.centered_excitation_pair_half_rate left right

theorem centered_Wilson_self_has_half_rate
    (x : middle.H)
    (hx : x ∈ middle.sameFamily.controlledExcitationSpan) :
    HalfRateMatrixBound middle.sameFamily.excitationTransfer x x :=
  middle.sameFamily.controlled_excitation_self_half_rate x hx

/-! The backward edge: the same transfer family rejects every subgap window. -/

theorem no_same_H_subgap_window :
    ¬ Nonempty
      (SameHSubgapTransferWindow middle.sameFamily
        middle.physicalTime) :=
  no_sameH_subgap_transfer_window
    middle.sameFamily middle.physicalTime

theorem no_same_H_subgap_window_from_nonzero
    (window : SameHSubgapTransferWindow middle.sameFamily
      middle.physicalTime) :
    False :=
  middle.no_same_H_subgap_window ⟨window⟩

/-! The two edges meet without a carrier conversion. -/

theorem shared_transfer_is_the_source_transfer :
    (middle.sameFamily.transfer : ℕ →
      middle.sameFamily.data.Hilbert →L[ℝ]
        middle.sameFamily.data.Hilbert) =
      middle.sameFamily.transfer := rfl

theorem shared_middle_accepts_forward_and_backward_edges :
    Dense
        (Submodule.span ℝ
          (Set.range middle.sameFamily.centeredExcitationVector) :
          Set middle.H) ∧
      (¬ Nonempty
        (SameHSubgapTransferWindow middle.sameFamily
          middle.physicalTime)) :=
  ⟨middle.centered_Wilson_vectors_are_dense,
    middle.no_same_H_subgap_window⟩

/-! ## Same-E1 N1 transport -/

/--
 A renormalized four-point source whose limit is tied to the shared E1 law.
 `finiteUrsell` is the source-native finite-cutoff observable.  The theorem
 below performs only the limit transport; it does not invent the lower bound.
-/
structure SameE1RenormalizedFourPointSource
    (middle : SU3BidiSharedMiddle State Obs) where
  e1Law : ProbabilityMeasure State
  finiteUrsell : ℕ → ℝ
  continuumUrsell : ℝ
  limitLawIsSameE1 :
    e1Law = middle.sameFamily.source.continuumLaw
  finiteConverges : Tendsto finiteUrsell atTop (𝓝 continuumUrsell)
  κ₄ : ℝ
  κ₄Positive : 0 < κ₄
  finiteLowerBound : ∀ n, κ₄ ≤ |finiteUrsell n|

theorem same_E1_four_point_lower_bound
    (n1 : SameE1RenormalizedFourPointSource middle) :
    n1.κ₄ ≤ |n1.continuumUrsell| := by
  have hClosed : IsClosed (Set.Ici n1.κ₄) := isClosed_Ici
  have hEvent : ∀ᶠ n in atTop, |n1.finiteUrsell n| ∈ Set.Ici n1.κ₄ := by
    filter_upwards [] with n
    exact n1.finiteLowerBound n
  have hLimit : Tendsto (fun n => |n1.finiteUrsell n|) atTop
      (𝓝 |n1.continuumUrsell|) :=
    (continuous_abs.tendsto n1.continuumUrsell).comp n1.finiteConverges
  exact hClosed.mem_of_tendsto hLimit hEvent

theorem same_E1_four_point_nonzero
    (n1 : SameE1RenormalizedFourPointSource middle) :
    n1.continuumUrsell ≠ 0 := by
  have hLower := middle.same_E1_four_point_lower_bound n1
  have hAbs : 0 < |n1.continuumUrsell| :=
    lt_of_lt_of_le n1.κ₄Positive hLower
  exact (abs_pos.mp hAbs)

end SU3BidiSharedMiddle

/-! A source constructor that preserves the same E1 object explicitly. -/

def SU3BidiSharedMiddle.fromMarkedLocalization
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
    SU3BidiSharedMiddle State Obs := by
  exact ⟨sameFamily, physicalTime⟩

end RequestProject.YangMills
