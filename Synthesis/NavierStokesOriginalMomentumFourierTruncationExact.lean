import Synthesis.NavierStokesOriginalMomentumTestLinearityExact

/-!
Section71: original NS momentum distribution, finite Fourier
truncation and exact weighted-tail error. The source U, its finite-set
energy B, the original raw convection and canonical pressure are all
unchanged. This identifies the remaining rapid-decay test coefficient
lemma needed to transport the pairing to smooth physical torus tests.

The explicit summability premises are test-class properties, NOT
new assumptions about pressure, velocity or a Clay endpoint.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

def originalMomentumTruncate
    (S : Finset Lattice) (test : Lattice → ℂ) :
    Lattice → ℂ :=
  fun k => if k ∈ S then test k else 0

def originalMomentumTail
    (S : Finset Lattice) (test : Lattice → ℂ) :
    Lattice → ℂ :=
  fun k => if k ∈ S then 0 else test k

theorem originalMomentumTruncate_add_tail
    (S : Finset Lattice) (test : Lattice → ℂ) :
    (fun k => originalMomentumTruncate S test k +
      originalMomentumTail S test k) = test := by
  funext k
  by_cases hk : k ∈ S <;>
    simp [originalMomentumTruncate, originalMomentumTail, hk]

/-- The bound is for the ORIGINAL full nonlinear and pressure source.
It is uniform in S and is driven only by the exact weighted Fourier
tail of the test. -/
theorem original_momentum_truncation_error
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (S : Finset Lattice) (i : Fin 3)
    (hfull : Summable (fun k : Lattice =>
      ‖test k‖ * originalMomentumTestWeight k i))
    (htrunc : Summable (fun k : Lattice =>
      ‖originalMomentumTruncate S test k‖ *
        originalMomentumTestWeight k i))
    (htail : Summable (fun k : Lattice =>
      ‖originalMomentumTail S test k‖ *
        originalMomentumTestWeight k i)) :
    ‖originalMomentumFourierPair U test i -
      originalMomentumFourierPair U
        (originalMomentumTruncate S test) i‖ ≤
      B * originalMomentumTestSeminorm
        (originalMomentumTail S test) i := by
  have hdiff : (fun k => test k -
      originalMomentumTruncate S test k) =
      originalMomentumTail S test := by
    funext k
    by_cases hk : k ∈ S <;>
      simp [originalMomentumTruncate, originalMomentumTail, hk]
  have h :=
    original_momentum_pair_test_difference U B hE
      test (originalMomentumTruncate S test) i hfull htrunc
      (by simpa only [hdiff] using htail)
  simpa only [hdiff] using h

/-- A genuine source test pair has no error when the truncation
contains every nonzero coefficient; this does not require a
physical-space Fourier inversion. -/
theorem originalMomentumTail_zero_of_support
    (S : Finset Lattice) (test : Lattice → ℂ)
    (hs : ∀ k, k ∉ S → test k = 0) :
    originalMomentumTail S test = 0 := by
  funext k
  by_cases hk : k ∈ S
  · simp [originalMomentumTail, hk]
  · simp [originalMomentumTail, hk, hs k hk]

end
end DASHI.NavierStokes.PhysicalMixed
