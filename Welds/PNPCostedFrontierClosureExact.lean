import Mathlib
import Welds.PNPModelCountLocalReceiptExact

namespace PNPCostedFrontierClosure

/-- OR-frontier: no feasibility oracle is used to choose an inhabited
child. A split can retain all children and the existential invariant. -/
def Live {R : Type} (good : R → Prop) (rs : List R) : Prop :=
  ∃ r ∈ rs, good r

theorem replaceHead {R : Type} (good : R → Prop) (r : R)
    (rest children : List R) (preserve : good r ↔ Live good children) :
    Live good (r :: rest) ↔ Live good (children ++ rest) := by
  simp only [Live, List.mem_cons, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, hg⟩
    · subst a
      obtain ⟨b,hb,hg'⟩ := preserve.mp hg
      exact ⟨b,Or.inl hb,hg'⟩
    · exact ⟨a,Or.inr ha,hg⟩
  · rintro ⟨a,ha | ha,hg⟩
    · exact ⟨r,Or.inl rfl,preserve.mpr ⟨a,ha,hg⟩⟩
    · exact ⟨a,Or.inr ha,hg⟩

/-- Producer returns paid hit, paid next state, or refusal. Cost is
ordinary Nat here; a concrete implementation must justify its units. -/
def run {R W : Type} (step : R → Option (Nat × (W ⊕ R))) :
    Nat → R → Option (Nat × W)
  | 0, _ => none
  | fuel+1, r =>
    match step r with
    | none => none
    | some (c, Sum.inl w) => some (c,w)
    | some (c, Sum.inr r') =>
      match run step fuel r' with
      | none => none
      | some (d,w) => some (c+d,w)

/-- A globally paid deterministic step law discharges the whole
frontier, including acquisition and verification. This is a receiver,
not a producer of the universal step law. -/
theorem paidComplete {R W : Type} (step : R → Option (Nat × (W ⊕ R)))
    (good : R → Prop) (verify : W → Prop) (pot : R → Nat)
    (progress : ∀ r, good r →
      (∃ c w, step r = some (c, Sum.inl w) ∧ verify w ∧ c ≤ pot r) ∨
      (∃ c r', step r = some (c, Sum.inr r') ∧ good r' ∧
        0 < c ∧ c + pot r' ≤ pot r)) :
    ∀ fuel r, good r → pot r < fuel →
      ∃ c w, run step fuel r = some (c,w) ∧ verify w ∧ c ≤ pot r := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hg hp
    omega
  | succ fuel ih =>
    intro r hg hp
    rcases progress r hg with h | h
    · obtain ⟨c,w,hs,hv,hc⟩ := h
      exact ⟨c,w,by simp [run,hs],hv,hc⟩
    · obtain ⟨c,r',hs,hg',pos,hc⟩ := h
      have hp' : pot r' < fuel := by omega
      obtain ⟨d,w,hr,hv,hd⟩ := ih r' hg' hp'
      exact ⟨c+d,w,by simp [run,hs,hr],hv,by omega⟩

/-- Soundness even on inputs where the progress guarantee is absent. -/
theorem paidSound {R W : Type} (step : R → Option (Nat × (W ⊕ R)))
    (verify : W → Prop)
    (hitSound : ∀ r c w, step r = some (c, Sum.inl w) → verify w) :
    ∀ fuel r c w, run step fuel r = some (c,w) → verify w := by
  intro fuel
  induction fuel with
  | zero => simp [run]
  | succ fuel ih =>
    intro r c w h
    cases hs : step r with
    | none => simp [run,hs] at h
    | some p =>
      obtain ⟨a,z⟩ := p
      cases z with
      | inl v =>
        have e : (a,v) = (c,w) := Option.some.inj (by simpa [run,hs] using h)
        have ev := congrArg Prod.snd e
        subst w
        exact hitSound r a v hs
      | inr s =>
        cases hr : run step fuel s with
        | none => simp [run,hs,hr] at h
        | some p =>
          obtain ⟨d,v⟩ := p
          have e : (a+d,v) = (c,w) := Option.some.inj (by simpa [run,hs,hr] using h)
          have ev := congrArg Prod.snd e
          subst w
          exact ih s d v hr

/-- Cross-ensemble donors are admissible precisely at matching original
receipt keys. The full product closure contains each same-ensemble
product. This elementary receiver does not bound the number of keys. -/
theorem mixedDonors {I B : Type} (old new : I → B → Prop)
    (incl : ∀ i b, old i b → new i b) (blocks : I → B)
    (h : ∀ i, old i (blocks i)) : ∀ i, new i (blocks i) :=
  fun i => incl i _ (h i)

end PNPCostedFrontierClosure


namespace PNPCostedFrontierClosure
open scoped BigOperators

-- The same original column owns both loss entries for every window.
-- All hard-compatible original paths survive; a minimum is an
-- observer on that relation, never the stored relation itself.
def ownerCredit {n : Nat} (zero one : Fin n → Nat)
    (x : Fin n → Bool) : Nat :=
  ∑ i, if x i then one i else zero i

theorem ownerCreditAccumulates {n : Nat}
    (z₀ o₀ z₁ o₁ : Fin n → Nat) (x : Fin n → Bool) :
    ownerCredit (fun i => z₀ i + z₁ i) (fun i => o₀ i + o₁ i) x =
      ownerCredit z₀ o₀ x + ownerCredit z₁ o₁ x := by
  unfold ownerCredit
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [h]

-- A layer owns a disjoint set of original columns. An arc either
-- selects none of them or selects exactly one of them.
def layerCredit {I : Type*} [DecidableEq I]
    (owners : Finset I) (zero one : I → Nat) (selected : Option I) : Nat :=
  ∑ i ∈ owners, if selected = some i then one i else zero i

theorem layerSkipCredit {I : Type*} [DecidableEq I]
    (owners : Finset I) (zero one : I → Nat) :
    layerCredit owners zero one none = ∑ i ∈ owners, zero i := by
  simp [layerCredit]

theorem layerSelectCredit {I : Type*} [DecidableEq I]
    (owners : Finset I) (zero one : I → Nat) (v : I)
    (hv : v ∈ owners) :
    layerCredit owners zero one (some v) =
      (∑ i ∈ owners.erase v, zero i) + one v := by
  classical
  unfold layerCredit
  rw [← Finset.sum_erase_add owners (fun i => if some v = some i then one i else zero i) hv]
  simp only [if_pos rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hn := (Finset.mem_erase.mp hi).1
  simp [Ne.symm hn]

-- A suffix cache contains exact minima or no feasible continuation.
-- The complete archive is unchanged. A changed local best witness
-- with unchanged minimum does not invalidate any predecessor value.
def minCredit : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def suffixCredit {S : Type*} (tail : S → Option Nat) :
    List (Nat × S) → Option Nat
  | [] => none
  | (c,s) :: es =>
    minCredit ((tail s).map (fun t => c + t)) (suffixCredit tail es)

theorem suffixCreditCongruence {S : Type*}
    (a b : S → Option Nat) (es : List (Nat × S))
    (same : ∀ s, a s = b s) :
    suffixCredit a es = suffixCredit b es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨c,s⟩
    simp [suffixCredit,same s,ih]

theorem minCreditNone (a b : Option Nat) :
    minCredit a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [minCredit]

theorem suffixCreditNone {S : Type*} (tail : S → Option Nat)
    (es : List (Nat × S)) :
    suffixCredit tail es = none ↔ ∀ e ∈ es, tail e.2 = none := by
  induction es with
  | nil => simp [suffixCredit]
  | cons e es ih =>
    rcases e with ⟨c,s⟩
    cases h : tail s <;> simp [suffixCredit,minCreditNone,ih,h]

-- These are the same two original alternatives, not new primitive
-- values. The previously disfavoured alternative wins after evidence.
example :
    (0 : Nat) < 1 ∧ (1 : Nat) < 3 := by decide

end PNPCostedFrontierClosure
