import Welds.PNPOriginalAnchoredAdaptiveBlockReadExact

/-!
Section45 — sharing-stable original anchored F3 read packing.

SAME source Boolean x; a family of true legal reopen directions d_r
in the actual F3 kernel A, all visible through the SAME faithful
terminal consumer B. The original adaptive single-bit machine uses
one state-dependent original input address per physical clock step.

For each rival, the Section43 ORIGINAL causal-read theorem gives
a specific time j_r : Fin k on the ONE common x-run where its real
differing input bit is read. If rival difference supports are
pairwise disjoint, those clock witnesses MUST be DISTINCT:
the same real x-run clock and same original state-dependent address
cannot distinguish two disjoint supports with only ONE bit read.

Hence r |-> j_r is injective and t <= k. This is a genuine original
multi-rival sharing-aware PACKING lower bound, but is CONDITIONAL
on disjoint original supports and the concrete adaptive one-bit
read interface. It DOES NOT imply superpolynomial SAT complexity
or P!=NP for arbitrary unrestricted algorithms.
Native Lean/Lake/kernel/axiom acceptance pending.
-/
namespace PNPOriginalResidualClosedEventNoGo
open PNPResidualGeometryBridge PNPLinearConsumerCut
open PNPF3SyndromeBoundary

theorem original_anchored_disjoint_rivals_force_distinct_bit_clocks
    {n w m t : Nat} {S I : Type*}
    (A : Syndrome n →ₗ[ZMod 3] Syndrome w)
    (B : Syndrome n →ₗ[ZMod 3] Syndrome m)
    (state : (Fin n → Bool) → Nat → S)
    (observe : Nat → (Fin n → Bool) → I)
    (step : Nat → S → I → S)
    (accept : S → Bool)
    (terminal : Syndrome m → Bool)
    (address : Nat → S → Fin 1 → Fin n)
    (probe : Nat → S → (Fin 1 → Bool) → I)
    (hread : ∀ (j : Nat) (u : Fin n → Bool),
      observe j u = probe j (state u j)
        (fun i : Fin 1 => u (address j (state u j) i)))
    (x : Fin n → Bool) (d : Fin t → Syndrome n) (k : Nat)
    (hlegal : ∀ r : Fin t, LegalAt x (d r))
    (hkernel : ∀ r : Fin t, A (d r) = 0)
    (hinit : ∀ u v : Fin n → Bool,
      A (boolEmbed u) = A (boolEmbed v) →
        state u 0 = state v 0)
    (hstep : ∀ u j,
      state u (j+1) = step j (state u j) (observe j u))
    (hterminal : ∀ u,
      accept (state u k) = terminal (B (boolEmbed u)))
    (hvisible : ∀ r : Fin t,
      terminal (B (boolEmbed x)) ≠
        terminal (B (boolEmbed (reopen x (d r)))))
    (hdisjoint : ∀ r s : Fin t, r ≠ s →
      ∀ p : Fin n,
        x p ≠ (reopen x (d r)) p →
        x p = (reopen x (d s)) p) :
    t ≤ k := by
  classical
  have hreceipts : ∀ r : Fin t,
      ∃ j : Fin k,
        x (address j.val (state x j.val) (0 : Fin 1)) ≠
          (reopen x (d r))
            (address j.val (state x j.val) (0 : Fin 1)) := by
    intro r
    obtain ⟨j, i, hdiff⟩ :=
      anchored_original_adaptive_block_read_must_see_difference
        A B state observe step accept terminal address probe hread
        x (d r) k
        (hlegal r) (hkernel r) hinit hstep hterminal
        (hvisible r)
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact ⟨j, hdiff⟩
  choose clock hclock using hreceipts
  have hinjective : Function.Injective clock := by
    intro r s heq
    by_contra hne
    have hsame :
        address (clock r).val (state x (clock r).val) (0 : Fin 1) =
        address (clock s).val (state x (clock s).val) (0 : Fin 1) := by
      rw [heq]
    have hother :=
      hdisjoint r s hne
        (address (clock r).val (state x (clock r).val) (0 : Fin 1))
        (hclock r)
    have hother' :
        x (address (clock s).val (state x (clock s).val) (0 : Fin 1)) =
        (reopen x (d s))
          (address (clock s).val (state x (clock s).val) (0 : Fin 1)) := by
      simpa only [hsame] using hother
    exact (hclock s) hother'
  simpa using (Fintype.card_le_of_injective clock hinjective)

end PNPOriginalResidualClosedEventNoGo
