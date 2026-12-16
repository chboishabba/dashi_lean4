import Mathlib
import Welds.PNPConsumerAffineBackdoorExact

namespace PNPBooleanBall

def mono {I : Type} [DecidableEq I] (A X : Finset I) : Bool :=
  decide (A ⊆ X)

theorem unionHigh {I : Type} [DecidableEq I] (A B : Finset I) (d : Nat)
    (h : d < A.card ∨ d < B.card) : d < (A ∪ B).card := by
  rcases h with h | h
  · exact lt_of_lt_of_le h (Finset.card_le_card Finset.subset_union_left)
  · exact lt_of_lt_of_le h (Finset.card_le_card Finset.subset_union_right)

theorem highVanish {I : Type} [DecidableEq I] (A X : Finset I) (d : Nat)
    (hA : d < A.card) (hX : X.card ≤ d) : mono A X = false := by
  have hn : ¬ A ⊆ X := by
    intro h
    exact (not_lt_of_ge (le_trans (Finset.card_le_card h) hX)) hA
  simp [mono, hn]

theorem highProductVanish {I : Type} [DecidableEq I]
    (A B X : Finset I) (d : Nat) (h : d < A.card ∨ d < B.card)
    (hX : X.card ≤ d) : mono (A ∪ B) X = false :=
  highVanish _ _ d (unionHigh A B d h) hX

/-- A nonzero coefficient of minimum support is itself a witness:
the only retained support contained in it is that support. This is
the finite support statement used by Boolean ANF evaluation. -/
theorem minimalSupport {I : Type} [DecidableEq I]
    (P : Finset (Finset I)) (A B : Finset I)
    (minimal : ∀ C ∈ P, A.card ≤ C.card)
    (hB : B ∈ P) (hBA : B ⊆ A) : B = A := by
  exact Finset.eq_of_subset_of_card_le hBA (minimal B hB)

/-- The all-schedule state uses a joint active head/state/cursor
indicator. At a cell outside the active head the old value persists. -/
def nextCell (active old written : Bool) : Bool :=
  (old && !active) ^^ written

theorem inactivePreserves (old : Bool) : nextCell false old false = old := by
  cases old <;> decide

theorem activeWrites (old written : Bool) : nextCell true old written = written := by
  cases old <;> cases written <;> decide

end PNPBooleanBall

namespace PNPComponentComposition
open PNPFixedSourceGain

theorem transportClause {n : Nat} (c : List (Literal n))
    (x y : Assignment n)
    (agree : ∀ l ∈ c, x l.1 = y l.1)
    (h : ∃ l ∈ c, y l.1 = l.2) :
    ∃ l ∈ c, x l.1 = l.2 := by
  obtain ⟨l,hl,hy⟩ := h
  exact ⟨l,hl,(agree l hl).trans hy⟩

/-- Merge component witnesses in original coordinates; no independent
component may change another component's demanded assignment. -/
theorem mergeSound {n : Nat} (F : CNF n)
    (parts : List (CNF n)) (x : Assignment n)
    (local : CNF n → Assignment n)
    (cover : ∀ c ∈ F, ∃ G ∈ parts, c ∈ G)
    (paid : ∀ G ∈ parts, Sat G (local G))
    (agree : ∀ G ∈ parts, ∀ c ∈ G, ∀ l ∈ c, x l.1 = local G l.1) :
    Sat F x := by
  intro c hc
  obtain ⟨G,hG,hcG⟩ := cover c hc
  exact transportClause c x (local G) (agree G hG c hcG) (paid G hG c hcG)

/-- Receiver for the intact-row/column proof: bounded charged removals
cannot cover every row when fewer than k cells were removed. -/
theorem rowSurvives {k : Nat} (removedRows : Finset (Fin k))
    (d : Nat) (charge : removedRows.card ≤ 7*d) (small : 7*d < k) :
    ∃ i : Fin k, i ∉ removedRows := by
  by_contra h
  push_neg at h
  have e : removedRows = Finset.univ := Finset.eq_univ_of_forall h
  rw [e, Finset.card_univ, Fintype.card_fin] at charge
  omega

end PNPComponentComposition
