import Mathlib
import AgdaMirror.Moonshine

/-! Original JMD prime-acquisition specimen: finite block-cost and Bellman lemmas.
The Agda companion and independently evaluated fixture are at
https://github.com/chboishabba/dashi_agda/commit/ae0eefb82aeacc51eb0bbf78a154e199d0a4a8da
No claim about arbitrary interleaved words, group normalization, native clock,
or uniform SAT witness discovery. -/
namespace AgdaMirror.JMDMonsterAcquisition

/-- All unit edges of a one-coordinate chain are numbered from zero. -/
def blockEdges : List Nat → Finset Nat
  | [] => ∅
  | n :: ns => Finset.range n ∪ blockEdges ns

def blockMax : List Nat → Nat
  | [] => 0
  | n :: ns => max n (blockMax ns)

/-- Exact shared cost in one fibre: union of initial segments is the longest. -/
theorem blockEdges_eq_range (ns : List Nat) :
    blockEdges ns = Finset.range (blockMax ns) := by
  induction ns with
  | nil => simp [blockEdges, blockMax]
  | cons n ns ih =>
    simp only [blockEdges, blockMax, ih]
    ext k
    simp only [Finset.mem_union, Finset.mem_range]
    by_cases h : n ≤ blockMax ns
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left (by omega : blockMax ns ≤ n)]
      omega

theorem blockCost_exact (ns : List Nat) :
    (blockEdges ns).card = blockMax ns := by
  rw [blockEdges_eq_range, Finset.card_range]

/-- Nonempty finite decision tree. Choice is alternative; both is a
    disjoint-subproblem sum. Disjointness must be proved by the caller. -/
inductive CostTree where
  | leaf : Nat → CostTree
  | choice : CostTree → CostTree → CostTree
  | both : CostTree → CostTree → CostTree

def optimum : CostTree → Nat
  | .leaf n => n
  | .choice l r => min (optimum l) (optimum r)
  | .both l r => optimum l + optimum r

inductive Realizes : CostTree → Nat → Prop where
  | leaf (n : Nat) : Realizes (.leaf n) n
  | left {l r n} : Realizes l n → Realizes (.choice l r) n
  | right {l r n} : Realizes r n → Realizes (.choice l r) n
  | both {l r n m} : Realizes l n → Realizes r m →
      Realizes (.both l r) (n + m)

/-- Every admissible policy costs at least the Bellman value. -/
theorem optimum_lower {t : CostTree} {n : Nat} (h : Realizes t n) :
    optimum t ≤ n := by
  induction h with
  | leaf n => exact le_rfl
  | left h ih => exact le_trans (min_le_left _ _) ih
  | right h ih => exact le_trans (min_le_right _ _) ih
  | both h₁ h₂ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂

/-- The finite Bellman value is attained, not just a lower bound. -/
theorem optimum_realizes (t : CostTree) : Realizes t (optimum t) := by
  induction t with
  | leaf n => exact Realizes.leaf n
  | choice l r hl hr =>
    by_cases h : optimum l ≤ optimum r
    · rw [optimum, min_eq_left h]
      exact Realizes.left hl
    · rw [optimum, min_eq_right (by omega : optimum r ≤ optimum l)]
      exact Realizes.right hr
  | both l r hl hr => exact Realizes.both hl hr

theorem optimum_exact (t : CostTree) :
    Realizes t (optimum t) ∧ ∀ n, Realizes t n → optimum t ≤ n :=
  ⟨optimum_realizes t, fun _ h => optimum_lower h⟩

end AgdaMirror.JMDMonsterAcquisition
