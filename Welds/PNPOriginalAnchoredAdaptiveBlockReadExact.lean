import Welds.PNPOriginalAnchoredCausalFiniteBlockReadExact

/-!
Section43 original F3: ADAPTIVE finite-block input observations.

The Section42 machine ABI allowed physical block address(j,i) only.
Actual deterministic solvers may choose the next read addresses from
their CURRENT retained machine state. Here the original source pair
uses the SAME original transition/terminal consumer, but the block
address may depend on state(u,j).

A faithful original terminal consumer split forces a bounded clock
j < k and an input coordinate in the actual adaptively selected
block on the x execution whose original Boolean values differ.
Under the contradiction (states never diverge), both executions
choose IDENTICAL addresses and have IDENTICAL probed blocks; this
inductively contradicts the actual terminal split.

This is causal information necessity under an explicitly stated
adaptive finite-block ABI, not unavoidable exponential internal
work for arbitrary unrestricted SAT algorithms. No source oracle.
Native Lean kernel/axiom audit pending.
-/
namespace PNPOriginalResidualClosedEventNoGo
open PNPResidualGeometryBridge PNPLinearConsumerCut
open PNPF3SyndromeBoundary

theorem anchored_original_adaptive_block_read_must_see_difference
    {n w m b : Nat} {S I : Type*}
    (A : Syndrome n →ₗ[ZMod 3] Syndrome w)
    (B : Syndrome n →ₗ[ZMod 3] Syndrome m)
    (state : (Fin n → Bool) → Nat → S)
    (observe : Nat → (Fin n → Bool) → I)
    (step : Nat → S → I → S)
    (accept : S → Bool)
    (terminal : Syndrome m → Bool)
    (address : Nat → S → Fin b → Fin n)
    (probe : Nat → S → (Fin b → Bool) → I)
    (hblock : ∀ (j : Nat) (u : Fin n → Bool),
      observe j u =
        probe j (state u j)
          (fun i : Fin b => u (address j (state u j) i)))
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
      x (address j.val (state x j.val) i) ≠
        (reopen x d) (address j.val (state x j.val) i) := by
  classical
  let y := reopen x d
  have hdiff : boolEmbed x - boolEmbed y = d :=
    anchored_reopen x d hlegal
  have hretained : A (boolEmbed x) = A (boolEmbed y) := by
    apply sub_eq_zero.mp
    rw [← map_sub, hdiff, hkernel]
  have hzero : state x 0 = state y 0 := hinit x y hretained
  by_contra hn
  have hbits (j : Nat) (hj : j < k) :
      ∀ i : Fin b,
        x (address j (state x j) i) =
          y (address j (state x j) i) := by
    intro i
    by_contra hne
    exact hn ⟨⟨j,hj⟩, i, hne⟩
  have hstates : ∀ j, j ≤ k → state x j = state y j := by
    intro j
    induction j with
    | zero =>
        intro _
        exact hzero
    | succ j ih =>
        intro hj
        have hlt : j < k := Nat.lt_of_succ_le hj
        have hprev := ih (Nat.le_of_lt hlt)
        have hobs : observe j x = observe j y := by
          rw [hblock j x, hblock j y, ← hprev]
          have hfun :
              (fun i : Fin b =>
                x (address j (state x j) i)) =
              (fun i : Fin b =>
                y (address j (state x j) i)) := by
            funext i
            exact hbits j hlt i
          rw [hfun]
        rw [hstep x j, hstep y j, hprev, hobs]
  have hterminalEq :=
    congrArg accept (hstates k (Nat.le_refl k))
  apply hvisible
  exact (hterminal x).symm.trans
    (hterminalEq.trans (hterminal y))

/-- In the adaptive ABI too, empty blocks cannot distinguish
the original legally reopened same-retained-state input pair. -/
theorem anchored_original_adaptive_empty_block_no_go
    {n w m : Nat} {S I : Type*}
    (A : Syndrome n →ₗ[ZMod 3] Syndrome w)
    (B : Syndrome n →ₗ[ZMod 3] Syndrome m)
    (state : (Fin n → Bool) → Nat → S)
    (observe : Nat → (Fin n → Bool) → I)
    (step : Nat → S → I → S)
    (accept : S → Bool)
    (terminal : Syndrome m → Bool)
    (address : Nat → S → Fin 0 → Fin n)
    (probe : Nat → S → (Fin 0 → Bool) → I)
    (hblock : ∀ (j : Nat) (u : Fin n → Bool),
      observe j u =
        probe j (state u j)
          (fun i : Fin 0 => u (address j (state u j) i)))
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
    anchored_original_adaptive_block_read_must_see_difference
      A B state observe step accept terminal address probe hblock
      x d k hlegal hkernel hinit hstep hterminal hvisible
  exact Fin.elim0 i

end PNPOriginalResidualClosedEventNoGo
