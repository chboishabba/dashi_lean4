import Welds.PNPOriginalAnchoredFinClockObservationReceiptExact

/-!
Section42: SAME original legally-reopened F3 source pair, now using
a FINITE-BLOCK real input-read interface rather than assuming every
physical observation is a single bit.

At time j the actual observed value may depend on a block of b
addressed original input bits; the only machine hypothesis is that
the actual observation factors through that block. A faithful
Boolean terminal divergence requires SOME bit in a genuinely
observed block to differ at a legitimate j : Fin k.

This is a causal read-support theorem for a specified machine ABI,
not a universal lower bound for unrestricted SAT algorithms.
The original F3 residual, input pair and terminal consumer remain
unchanged. Native Lean source elaboration pending.
-/
namespace PNPOriginalResidualClosedEventNoGo
open PNPResidualGeometryBridge PNPLinearConsumerCut
open PNPF3SyndromeBoundary

/-- Original observation factors through a concrete finite vector
of input coordinates selected by the real machine at time j. -/
theorem anchored_original_visible_requires_divergent_block_coordinate
    {n w m b : Nat} {S I : Type*}
    (A : Syndrome n →ₗ[ZMod 3] Syndrome w)
    (B : Syndrome n →ₗ[ZMod 3] Syndrome m)
    (state : (Fin n → Bool) → Nat → S)
    (observe : Nat → (Fin n → Bool) → I)
    (step : Nat → S → I → S)
    (accept : S → Bool)
    (terminal : Syndrome m → Bool)
    (address : Nat → Fin b → Fin n)
    (probe : Nat → (Fin b → Bool) → I)
    (hblock : ∀ (j : Nat) (u : Fin n → Bool),
      observe j u =
        probe j (fun i : Fin b => u (address j i)))
    (x : Fin n → Bool) (d : Syndrome n) (k : Nat)
    (hlegal : LegalAt x d)
    (hkernel : A d = 0)
    (hinit : ∀ u v : Fin n → Bool,
      A (boolEmbed u) = A (boolEmbed v) →
        state u 0 = state v 0)
    (hstep : ∀ u j,
      state u (j+1) = step j (state u j) (observe j u))
    (hterminal : ∀ u,
      accept (state u k) = terminal (B (boolEmbed u)))
    (hvisible : terminal (B (boolEmbed x)) ≠
      terminal (B (boolEmbed (reopen x d)))) :
    ∃ j : Fin k, ∃ i : Fin b,
      x (address j.val i) ≠
        (reopen x d) (address j.val i) := by
  classical
  obtain ⟨j, hobs⟩ :=
    anchored_original_visible_has_finite_clock_observation_witness
      A B state observe step accept terminal x d k
      hlegal hkernel hinit hstep hterminal hvisible
  by_contra hnone
  have hequal : ∀ i : Fin b,
      x (address j.val i) =
        (reopen x d) (address j.val i) := by
    intro i
    by_contra hi
    exact hnone ⟨j, i, hi⟩
  have hfunctions :
      (fun i : Fin b => x (address j.val i)) =
      (fun i : Fin b => (reopen x d) (address j.val i)) := by
    funext i
    exact hequal i
  apply hobs
  rw [hblock j.val x, hblock j.val (reopen x d), hfunctions]

/-- A faithful original visible residual is IMPOSSIBLE for an empty
block observation interface. A zero-size block has no addressed
input bit, so its observation cannot separate the same source pair
without a distinct unmodelled information channel. -/
theorem anchored_original_empty_block_cannot_split
    {n w m : Nat} {S I : Type*}
    (A : Syndrome n →ₗ[ZMod 3] Syndrome w)
    (B : Syndrome n →ₗ[ZMod 3] Syndrome m)
    (state : (Fin n → Bool) → Nat → S)
    (observe : Nat → (Fin n → Bool) → I)
    (step : Nat → S → I → S)
    (accept : S → Bool)
    (terminal : Syndrome m → Bool)
    (address : Nat → Fin 0 → Fin n)
    (probe : Nat → (Fin 0 → Bool) → I)
    (hblock : ∀ (j : Nat) (u : Fin n → Bool),
      observe j u =
        probe j (fun i : Fin 0 => u (address j i)))
    (x : Fin n → Bool) (d : Syndrome n) (k : Nat)
    (hlegal : LegalAt x d)
    (hkernel : A d = 0)
    (hinit : ∀ u v : Fin n → Bool,
      A (boolEmbed u) = A (boolEmbed v) →
        state u 0 = state v 0)
    (hstep : ∀ u j,
      state u (j+1) = step j (state u j) (observe j u))
    (hterminal : ∀ u,
      accept (state u k) = terminal (B (boolEmbed u))) :
    terminal (B (boolEmbed x)) =
      terminal (B (boolEmbed (reopen x d))) := by
  classical
  by_contra hvisible
  obtain ⟨_, i, _⟩ :=
    anchored_original_visible_requires_divergent_block_coordinate
      A B state observe step accept terminal address probe hblock
      x d k hlegal hkernel hinit hstep hterminal hvisible
  exact Fin.elim0 i

end PNPOriginalResidualClosedEventNoGo
