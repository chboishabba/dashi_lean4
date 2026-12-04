import Mathlib
import Welds.PNPTerminalPolynomialCoverExact

namespace PNPGuardedCollisionBarrier

/-- Actual zero Toeplitz hash: all witnesses have label zero.
The signed potential is m(2-m); the label-zero contrast is twice it.
A guard with one anchor and two extensions per extra witness
has m=1 or m>=3. -/
theorem zeroHashAdmitIffAnchor (m L : ℤ) (hL : 1 ≤ L)
    (hm : m = 1 ∨ 3 ≤ m) :
    (-1 ≤ 8 * L * (2 * (m * (2-m)))) ↔ m = 1 := by
  constructor
  · intro h
    rcases hm with h1 | h3
    · exact h1
    · have hpos : 0 ≤ (m-3)*(m+1) :=
        mul_nonneg (by omega) (by omega)
      have hpsi : m*(2-m) ≤ -3 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left
        (show 2*(m*(2-m)) ≤ -6 by linarith)
        (show 0 ≤ 8*L by omega)
      linarith
  · intro h
    subst m
    norm_num
    omega

theorem anchorOtherBlocked (L : ℤ) (hL : 1 ≤ L) :
    ¬ (-1 ≤ 8*L*(-1)) := by omega

/-- No unresolved negative cell of integral capacity >=1 may survive
label-zero admission on the unique-anchor source. This is the arithmetic
part, not a formalization of the entire executable proof extractor. -/
theorem collisionDebtBlocks (p q L : ℤ)
    (hp : p ≤ 1) (hq : 1 ≤ q) (hL : 1 ≤ L) :
    ¬ (-1 ≤ 8*L*(2*p-4*q)) := by
  intro h
  have hlocal : 2*p-4*q ≤ -2 := by omega
  have hmul := mul_le_mul_of_nonneg_left hlocal
    (show 0 ≤ 8*L by omega)
  linarith

end PNPGuardedCollisionBarrier

namespace PNPMovingOwnerHeavyCuts

/-- Different residue classes supply different actual interior cuts.
This is the finite counting receiver for the shifted-grid union bound. -/
theorem distinctHeavyCuts {b N : Nat} (H : Finset (Fin N))
    (pick : Fin b → Fin N) (mem : ∀ i, pick i ∈ H)
    (residue : ∀ i, (pick i).val % b = i.val) :
    b ≤ H.card := by
  classical
  let f : Fin b → ↥H := fun i => ⟨pick i, mem i⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have h' := congrArg (fun z : ↥H => (z.val.val % b)) h
    change (pick i).val % b = (pick j).val % b at h'
    simpa only [residue] using h'
  simpa using Fintype.card_le_of_injective f hf

end PNPMovingOwnerHeavyCuts
