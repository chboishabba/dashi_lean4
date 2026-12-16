import Synthesis.NavierStokesOriginalMomentumFourierTruncationExact

/-!
Section72 — original NS weighted Fourier truncation, finite pairing
identity and tail decomposition, on the unchanged original nonlinear
velocity+canonical pressure source.

The existing originalMomentumFourierPair is an infinite sum. This
module shows that its truncation truly equals the finite polynomial
test pairing, and separates the tail by an exact sum identity. No
physical-space Fourier inversion, time regularity or global
continuation is assumed.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

/-- The source-level polynomial test receiver is an ACTUAL finite
sum over the original lattice, not another distributional oracle. -/
def originalMomentumFinitePair
    (U : Lattice → CVec3) (S : Finset Lattice)
    (test : Lattice → ℂ) (i : Fin 3) : ℂ :=
  ∑ k ∈ S, test k * originalRawMomentumRHS k U i

/-- The already constructed infinite pairing restricted to finite
Fourier support coincides exactly with the original finite pairing. -/
theorem original_momentum_truncated_pair_eq_finite
    (U : Lattice → CVec3) (S : Finset Lattice)
    (test : Lattice → ℂ) (i : Fin 3) :
    originalMomentumFourierPair U
      (originalMomentumTruncate S test) i =
    originalMomentumFinitePair U S test i := by
  classical
  unfold originalMomentumFourierPair originalMomentumFinitePair
    originalMomentumTruncate
  simp [mul_ite, ite_mul]

/-- Absolute summability of the original full test is inherited
by its explicit zeroed tail without introducing a second energy
hypothesis on velocity or pressure. -/
theorem original_momentum_tail_weight_summable
    (S : Finset Lattice) (test : Lattice → ℂ) (i : Fin 3)
    (h : Summable (fun k : Lattice =>
      ‖test k‖ * originalMomentumTestWeight k i)) :
    Summable (fun k : Lattice =>
      ‖originalMomentumTail S test k‖ *
        originalMomentumTestWeight k i) := by
  classical
  have hf : Summable (fun k : Lattice =>
      if k ∈ S then ‖test k‖ * originalMomentumTestWeight k i else 0) := by
    apply summable_of_ne_finset_zero S
    intro k hk
    simp [hk]
  have ht := h.sub hf
  convert ht using 1
  funext k
  by_cases hk : k ∈ S <;>
    simp [originalMomentumTail, hk]

/-- The finite part is summable without any decay hypothesis,
because its support lies in the actual finite source set. -/
theorem original_momentum_truncate_weight_summable
    (S : Finset Lattice) (test : Lattice → ℂ) (i : Fin 3) :
    Summable (fun k : Lattice =>
      ‖originalMomentumTruncate S test k‖ *
        originalMomentumTestWeight k i) := by
  classical
  apply summable_of_ne_finset_zero S
  intro k hk
  simp [originalMomentumTruncate, hk]

/-- Exact original distributional test error between the whole
sequence and its actual finite Fourier polynomial truncation.
Only the original source energy B appears on the right. -/
theorem original_momentum_finite_pair_error
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ F : Finset Lattice,
      ∑ p ∈ F, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (S : Finset Lattice) (i : Fin 3)
    (h : Summable (fun k : Lattice =>
      ‖test k‖ * originalMomentumTestWeight k i)) :
    ‖originalMomentumFourierPair U test i -
      originalMomentumFinitePair U S test i‖ ≤
      B * originalMomentumTestSeminorm
        (originalMomentumTail S test) i := by
  rw [← original_momentum_truncated_pair_eq_finite]
  exact original_momentum_truncation_error U B hE test S i h
    (original_momentum_truncate_weight_summable S test i)
    (original_momentum_tail_weight_summable S test i h)

end
end DASHI.NavierStokes.PhysicalMixed
