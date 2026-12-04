import Mathlib

namespace PNPLocalAutarky

abbrev Assignment (n : Nat) := Fin n → Bool
abbrev Clause (n : Nat) := List (Fin n × Bool)

def holds {n : Nat} (x : Assignment n) (c : Clause n) : Prop :=
  ∃ l ∈ c, x l.1=l.2

def touches {n : Nat} (D : Finset (Fin n)) (c : Clause n) : Prop :=
  ∃ l ∈ c, l.1 ∈ D

def models {n : Nat} (F : List (Clause n)) (x : Assignment n) : Prop :=
  ∀ c ∈ F, holds x c

def residual {n : Nat} (F : List (Clause n)) (D : Finset (Fin n))
    (x : Assignment n) : Prop := ∀ c ∈ F, ¬touches D c → holds x c

def good {n : Nat} (F : List (Clause n)) (D : Finset (Fin n))
    (p : Assignment n) : Prop :=
  ∀ c ∈ F, touches D c → ∃ l ∈ c, l.1 ∈ D ∧ p l.1=l.2

def overwrite {n : Nat} (D : Finset (Fin n)) (p x : Assignment n) :
    Assignment n := fun i => if i∈D then p i else x i

-- Every touched original clause is satisfied by the local patch;
-- all untouched clauses keep their original truth value.
theorem reopen {n : Nat} (F : List (Clause n)) (D : Finset (Fin n))
    (p x : Assignment n) (hp : good F D p) (hx : residual F D x) :
    models F (overwrite D p x) := by
  classical
  intro c hc
  by_cases h : touches D c
  · obtain ⟨l,hl,hd,he⟩ := hp c hc h
    exact ⟨l,hl,by simpa [overwrite,hd] using he⟩
  · obtain ⟨l,hl,he⟩ := hx c hc h
    have hn : l.1 ∉ D := fun hd => h ⟨l,hl,hd⟩
    exact ⟨l,hl,by simpa [overwrite,hn] using he⟩

theorem sat_bidi {n : Nat} (F : List (Clause n)) (D : Finset (Fin n))
    (p : Assignment n) (hp : good F D p) :
    (∃ x, models F x) ↔ ∃ x, residual F D x := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,fun c hc _ => hx c hc⟩
  · rintro ⟨x,hx⟩
    exact ⟨overwrite D p x,reopen F D p x hp hx⟩

-- The only forgotten coordinates are exactly D. Keeping these bits
-- in the fibre gives an inverse of the overwrite image.
theorem overwrite_fibre_injective {n : Nat} (D : Finset (Fin n))
    (p : Assignment n) :
    Function.Injective (fun x : Assignment n =>
      (overwrite D p x,fun i : ↥D => x i)) := by
  intro x y h
  funext i
  by_cases hi : i∈D
  · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
  · simpa [overwrite,hi] using congrFun (congrArg Prod.fst h) i

theorem mass_image_bound {n : Nat} (S : Finset (Assignment n))
    (D : Finset (Fin n)) (p : Assignment n) :
    S.card ≤ (S.image (overwrite D p)).card*2^D.card := by
  classical
  let f : ↥S → ↥(S.image (overwrite D p)) × (↥D → Bool) :=
    fun x => (⟨overwrite D p x,Finset.mem_image.mpr ⟨x,x.property,rfl⟩⟩,
      fun i => x i)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply overwrite_fibre_injective D p
    exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg Prod.snd h)
  simpa using Fintype.card_le_of_injective f hf

-- These are local sufficient certificates, not an assertion that every
-- inhabited CNF has a bounded-width autarky. No affine side constraints
-- are discarded: the executable caller admits this only on plain CNF.

/-! Section43. Greatest autarky in a fixed orientation. This is
source-written mathematics, not a claim that an affordable orientation
always exists. Reuse the original good/residual/reopen carrier. -/

def pruneClauseDomain {n : Nat} (D : Finset (Fin n)) (c : Clause n) :
    Finset (Fin n) := D.filter (fun i => ∀ l ∈ c, l.1 ≠ i)

theorem badClauseForcesPrune {n : Nat} (F : List (Clause n))
    (D E : Finset (Fin n)) (p : Assignment n) (c : Clause n)
    (hc : c ∈ F) (hsub : E ⊆ D) (hg : good F E p)
    (bad : ¬ ∃ l ∈ c, l.1 ∈ D ∧ p l.1 = l.2) :
    E ⊆ pruneClauseDomain D c := by
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨hsub hi,?_⟩
  intro l hl he
  have touch : touches E c := ⟨l,hl,he.symm ▸ hi⟩
  obtain ⟨j,hj,hE,hp⟩ := hg c hc touch
  exact bad ⟨j,hj,hsub hE,hp⟩

theorem goodUnionSameOrientation {n : Nat} (F : List (Clause n))
    (D E : Finset (Fin n)) (p : Assignment n)
    (hd : good F D p) (he : good F E p) :
    good F (D ∪ E) p := by
  intro c hc ht
  obtain ⟨l,hl,hu⟩ := ht
  rcases Finset.mem_union.mp hu with h | h
  · obtain ⟨j,hj,hD,hp⟩ := hd c hc ⟨l,hl,h⟩
    exact ⟨j,hj,Finset.mem_union.mpr (Or.inl hD),hp⟩
  · obtain ⟨j,hj,hE,hp⟩ := he c hc ⟨l,hl,h⟩
    exact ⟨j,hj,Finset.mem_union.mpr (Or.inr hE),hp⟩

-- Exact one-stage subsumption, independent of any solver.
theorem subsumedClauseHolds {n : Nat} (x : Assignment n)
    (a b : Clause n) (sub : ∀ l ∈ a, l ∈ b) (h : holds x a) :
    holds x b := by
  obtain ⟨l,hl,hv⟩ := h
  exact ⟨l,sub l hl,hv⟩

-- Three positive pair pins imply at least one pair of live true
-- selectors. Every payload tail with all three negative pair guards
-- must hold. The other implication is immediate.
theorem completeGuardCopies (a b c d : Prop) :
    ((a ∨ b) ∧ (a ∨ c) ∧ (b ∨ c) ∧
      (¬a ∨ ¬b ∨ d) ∧ (¬a ∨ ¬c ∨ d) ∧ (¬b ∨ ¬c ∨ d)) ↔
    ((a ∨ b) ∧ (a ∨ c) ∧ (b ∨ c) ∧ d) := by
  classical
  tauto

-- Option-valued partial selector states. A touched positive pair must
-- be satisfied inside the domain. If any selector is assigned, some
-- pair contains an assigned true selector and neither member false.
-- Its negative guard cannot be satisfied by selector literals.
def pairGood (a b : Option Bool) : Prop :=
  (a ≠ none ∨ b ≠ none) → (a = some true ∨ b = some true)

def pairActive (a b : Option Bool) : Prop :=
  (a = some true ∨ b = some true) ∧
    a ≠ some false ∧ b ≠ some false

theorem partialSelectorActivePair (a b c : Option Bool)
    (touched : a ≠ none ∨ b ≠ none ∨ c ≠ none)
    (ab : pairGood a b) (ac : pairGood a c) (bc : pairGood b c) :
    pairActive a b ∨ pairActive a c ∨ pairActive b c := by
  cases a with
  | none =>
    cases b with
    | none => cases c <;> simp_all [pairGood,pairActive]
    | some b => cases b <;> cases c <;> simp_all [pairGood,pairActive]
  | some a =>
    cases a <;> cases b <;> cases c <;> simp_all [pairGood,pairActive] <;>
      (repeat' first | split at * | contradiction) <;> simp_all

-- A payload assignment touching the two redundant clauses
-- (a ∨ b ∨ x) and (a ∨ b ∨ ¬x) must satisfy the positive pair
-- from the selector domain, regardless of the payload orientation.
theorem touchedPayloadForcesPair (a b : Prop) (x : Bool)
    (p : a ∨ b ∨ x = true) (q : a ∨ b ∨ x = false) : a ∨ b := by
  cases x <;> simp_all

#print axioms badClauseForcesPrune
#print axioms goodUnionSameOrientation
#print axioms completeGuardCopies
#print axioms partialSelectorActivePair
#print axioms touchedPayloadForcesPair

end PNPLocalAutarky
