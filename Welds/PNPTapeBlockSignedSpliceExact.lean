import Welds.PNPMultiCutCrossingExact
import Welds.PNPHyperfabricCorrectWindowPackingExact

namespace PNPTapeBlockSignedSplice

/- The concrete Section65 replay supplies a canonical crossing label and one
   local test for each block (including the unread suffix). These lemmas
   operate on THAT fixed label; they do not assert that every algorithm
   exposes a large rectangle or charge a counterfactual event. -/

def fibre {I : Type*} {X : I → Type*}
    (ok : ∀ i, X i → Prop) (x : ∀ i, X i) : Prop :=
  ∀ i, ok i (x i)

def lowProjection {I : Type*} {X : I → Type*}
    (ok : ∀ i, X i → Prop) (low : (∀ i, X i) → Prop)
    (i : I) (a : X i) : Prop :=
  ∃ x, low x ∧ fibre ok x ∧ x i = a

theorem reopen_splice {I : Type*} {X : I → Type*}
    (ok : ∀ i, X i → Prop) (low : (∀ i, X i) → Prop)
    (x : ∀ i, X i)
    (h : ∀ i, lowProjection ok low i (x i)) :
    fibre ok x := by
  intro i
  obtain ⟨y, _, hy, heq⟩ := h i
  exact heq ▸ hy i

theorem high_splice_refutes_correctness {I : Type*} {X : I → Type*}
    (ok : ∀ i, X i → Prop) (low : (∀ i, X i) → Prop)
    (x : ∀ i, X i) (h : ∀ i, lowProjection ok low i (x i))
    (high : ¬ low x) :
    ¬ (∀ y, fibre ok y → low y) := by
  intro sound
  exact high (sound x (reopen_splice ok low x h))

-- The Cartesian closure of the actual low projection fits into low
-- support if the fixed accepting fibre is sound. The embedding retains
-- all coordinates, so capacity cannot be inferred from marginal sums.
theorem splice_capacity {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*}
    (ok : ∀ i, X i → Prop) (low : (∀ i, X i) → Prop)
    [∀ i, Fintype {a : X i // lowProjection ok low i a}]
    [Fintype {x : (∀ i, X i) // low x}]
    (sound : ∀ x, fibre ok x → low x) :
    Fintype.card (∀ i, {a : X i // lowProjection ok low i a}) ≤
      Fintype.card {x : (∀ i, X i) // low x} := by
  let f : (∀ i, {a : X i // lowProjection ok low i a}) →
      {x : (∀ i, X i) // low x} := fun a =>
    ⟨fun i => (a i).val,
      sound _ (reopen_splice ok low _ (fun i => (a i).property))⟩
  apply Fintype.card_le_of_injective f
  intro a b h
  funext i
  apply Subtype.ext
  exact congrFun (congrArg Subtype.val h) i

-- Canonical labels are a partition, not unrelated ROBP tests.
-- Signed mass can cancel between accepting labels. This identity retains
-- the entire joint label, rather than multiplying unconditioned marginals.
theorem signed_partition {X K : Type*} [Fintype X] [Fintype K]
    [DecidableEq K] (key : X → K) (accept : K → Bool)
    (w : X → ℤ) :
    (∑ x : X, if accept (key x) = true then w x else 0) =
      ∑ k : K, ∑ x : X,
        if key x = k ∧ accept k = true then w x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (key x)]
  · simp
  · intro k _ h
    simp [Ne.symm h]
  · simp

end PNPTapeBlockSignedSplice


namespace PNPTapeBlockSignedSplice

-- Section80: exact terminal consumer of a compressed path.
-- The finite graph pigeonhole and residue shortest-path bounds live
-- in the companion roadmap and executable; they are not assumed here.
def cycleWord {B : Type*} (v : List B) : Nat → List B
  | 0 => []
  | m+1 => v ++ cycleWord v m

theorem cycleWord_length {B : Type*} (v : List B) (m : Nat) :
    (cycleWord v m).length = m * v.length := by
  induction m with
  | zero => simp [cycleWord]
  | succ m ih =>
    simp [cycleWord, ih, Nat.succ_mul, Nat.add_comm]

theorem cycleWord_replay {Q B : Type*} (step : Q → B → Q)
    (q : Q) (v : List B) (closed : v.foldl step q = q)
    (m : Nat) : (cycleWord v m).foldl step q = q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cycleWord, List.foldl_append, closed, ih]

theorem periodicPath_replay {Q B : Type*} (step : Q → B → Q)
    (start mid target : Q) (u v w : List B) (m : Nat)
    (enter : u.foldl step start = mid)
    (closed : v.foldl step mid = mid)
    (leave : w.foldl step mid = target) :
    ((u ++ cycleWord v m) ++ w).foldl step start = target := by
  rw [List.foldl_append, List.foldl_append, enter,
    cycleWord_replay step mid v closed m, leave]

theorem periodicPath_length {B : Type*} (u v w : List B) (m : Nat) :
    ((u ++ cycleWord v m) ++ w).length =
      u.length + m * v.length + w.length := by
  simp [cycleWord_length]

end PNPTapeBlockSignedSplice
