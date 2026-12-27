import Mathlib
import YangMills.NativeSU2WilsonHaarResponse

/-!
# Exact native polymer form of connected Wilson covariance

This is a finite, normalized W1 identity.  It expands the product and the two
one-point numerators using the already-proved native marked polymer integral,
then keeps the common partition denominator explicit.  It is not a KP bound,
localization theorem, or positive-β clustering estimate.

Source calibration is inherited from `NativeSU2WilsonHaarResponse.lean`:
Wilson (1974), DOI: 10.1103/PhysRevD.10.2445; Balaban (1988),
DOI: 10.1007/BF01217741.  The normalized covariance identity is a new DASHI
reconstruction on the literal unit-quaternion carrier.
-/

namespace RequestProject.YangMills

open MeasureTheory

noncomputable def nativeWilsonPolymerNumerator
    {L : ℕ} [NeZero L] (β : ℝ) (mark : NativeLinks L → ℝ) : ℝ :=
  ∑ Γ ∈ nativeCompatiblePolymerSets L,
    ∫ links : NativeLinks L,
      (∏ γ ∈ Γ, ∏ p ∈ γ, nativeWilsonMayerActivity L β p links) * mark links ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))

theorem native_wilson_covariance_eq_polymer_ratio_difference
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (NativeLinks L) ℝ)
    (hF : ∀ S ∈ (nativePlaquetteSet L).powerset,
      Integrable
        (fun links =>
          (∏ p ∈ S, nativeWilsonMayerActivity L β p links) * f links)
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)))
    (hG : ∀ S ∈ (nativePlaquetteSet L).powerset,
      Integrable
        (fun links =>
          (∏ p ∈ S, nativeWilsonMayerActivity L β p links) * g links)
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)))
    (hFG : ∀ S ∈ (nativePlaquetteSet L).powerset,
      Integrable
        (fun links =>
          (∏ p ∈ S, nativeWilsonMayerActivity L β p links) *
            (f links * g links))
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) :
    nativeWilsonProbabilityCovariance L β hβ f g =
      nativeWilsonPolymerNumerator β (fun links => f links * g links) /
          nativeWilsonPartition L β -
      (nativeWilsonPolymerNumerator β f / nativeWilsonPartition L β) *
        (nativeWilsonPolymerNumerator β g / nativeWilsonPartition L β) := by
  rw [native_wilson_probability_covariance_eq_normalized]
  unfold nativeWilsonNormalizedExpectation
  rw [native_wilson_marked_polymer_integral L β (fun links => f links * g links) hFG]
  rw [native_wilson_marked_polymer_integral L β f hF]
  rw [native_wilson_marked_polymer_integral L β g hG]
  rfl

end RequestProject.YangMills
