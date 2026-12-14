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


namespace PNPCostedFrontierClosure

/-- The existing paid frontier run, specialized to an original bounded
rank (e.g. the number of disjoint triples in a packing). No preservation
of the individual paid rows is required. The step law must account for
all discovery, failed attempts and verification inside the step.
This is a receiver theorem, not a uniform producer of that law. -/
theorem rankedPaidComplete {R W : Type}
    (step : R → Option (Nat × (W ⊕ R)))
    (good : R → Prop) (verify : W → Prop) (rank : R → Nat)
    (capacity B : Nat)
    (bounded : ∀ r, good r → rank r ≤ capacity)
    (progress : ∀ r, good r →
      (∃ c w, step r = some (c, Sum.inl w) ∧ verify w ∧ c ≤ B) ∨
      (∃ c r', step r = some (c, Sum.inr r') ∧
        good r' ∧ rank r < rank r' ∧ c ≤ B)) :
    ∀ fuel r, good r → capacity - rank r < fuel →
      ∃ c w, run step fuel r = some (c,w) ∧ verify w ∧
        c ≤ (capacity + 1 - rank r) * B := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hg hf
    omega
  | succ fuel ih =>
    intro r hg hf
    have hr := bounded r hg
    rcases progress r hg with hit | next
    · obtain ⟨c,w,hs,hv,hc⟩ := hit
      refine ⟨c,w,by simp [run,hs],hv,?_⟩
      calc
        c ≤ B := hc
        _ = 1 * B := by simp
        _ ≤ (capacity + 1 - rank r) * B :=
          Nat.mul_le_mul_right B (by omega)
    · obtain ⟨c,r',hs,hg',hinc,hc⟩ := next
      have hr' := bounded r' hg'
      have hf' : capacity - rank r' < fuel := by omega
      obtain ⟨d,w,hd,hv,hcost⟩ := ih r' hg' hf'
      refine ⟨c+d,w,by simp [run,hs,hd],hv,?_⟩
      calc
        c + d ≤ B + (capacity + 1 - rank r') * B :=
          Nat.add_le_add hc hcost
        _ = ((capacity + 1 - rank r') + 1) * B := by ring
        _ ≤ (capacity + 1 - rank r) * B :=
          Nat.mul_le_mul_right B (by omega)

open scoped BigOperators

/-- Original incidence payment, in integer scaled cost units.
The chosen columns pay every original row exactly once. This is the
weak-duality identity used by the retained exterior bank. -/
theorem originalDualPayment {R J : Type} [Fintype R]
    (A : R → J → ℤ) (w : R → ℤ) (cost : J → ℤ)
    (Y : Finset J) (paid : ∀ r, (∑ j ∈ Y, A r j) = 1) :
    (∑ j ∈ Y, cost j) =
      (∑ r : R, w r) +
        ∑ j ∈ Y, (cost j - ∑ r : R, w r * A r j) := by
  classical
  have htransport :
      (∑ j ∈ Y, ∑ r : R, w r * A r j) = ∑ r : R, w r := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_sum, paid r, mul_one]
  rw [Finset.sum_sub_distrib, htransport]
  ring

/-- Reduced-cost deletion is safe for every original cover within the
declared cost budget, not only for a particular forward search path.
No conclusion about unrestricted machine time is implied. -/
theorem originalDualColumnBound {R J : Type} [Fintype R]
    (A : R → J → ℤ) (w : R → ℤ) (cost : J → ℤ)
    (Y : Finset J) (paid : ∀ r, (∑ j ∈ Y, A r j) = 1)
    (dual : ∀ j, (∑ r : R, w r * A r j) ≤ cost j)
    (budget : ℤ) (fits : (∑ j ∈ Y, cost j) ≤ budget)
    (j : J) (hj : j ∈ Y) :
    cost j - (∑ r : R, w r * A r j) ≤ budget - ∑ r : R, w r := by
  classical
  have nonneg : ∀ i : J, 0 ≤ cost i - ∑ r : R, w r * A r i :=
    fun i => sub_nonneg.mpr (dual i)
  have hsingle :
      cost j - (∑ r : R, w r * A r j) ≤
        ∑ i ∈ Y, (cost i - ∑ r : R, w r * A r i) :=
    Finset.single_le_sum (fun i _ => nonneg i) hj
  have heq := originalDualPayment A w cost Y paid
  linarith

end PNPCostedFrontierClosure


namespace PNPCostedFrontierClosure
open scoped BigOperators

/-- Original-row payment plus acquired global cardinality requirements.
Each H coordinate is a replayed original-source hit requirement, not
a new oracle or an independent lower bound on arbitrary computation.
A selected original column can contribute to several requirements;
the one column slack accounts for all of them simultaneously. -/
theorem originalMultiHitDualPayment
    {R J H : Type} [Fintype R] [Fintype H]
    (A : R → J → ℤ) (w : R → ℤ) (cost : J → ℤ)
    (K : H → J → ℤ) (price minimum : H → ℤ)
    (Y : Finset J) (paid : ∀ r, (∑ j ∈ Y, A r j) = 1) :
    (∑ j ∈ Y, cost j) =
      (∑ r : R, w r) + (∑ h : H, price h * minimum h) +
      (∑ j ∈ Y, (cost j - (∑ r : R, w r * A r j) -
        (∑ h : H, price h * K h j))) +
      (∑ h : H, price h * ((∑ j ∈ Y, K h j) - minimum h)) := by
  classical
  have hrow :
      (∑ j ∈ Y, ∑ r : R, w r * A r j) = ∑ r : R, w r := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_sum, paid r, mul_one]
  have hcore :
      (∑ j ∈ Y, ∑ h : H, price h * K h j) =
        ∑ h : H, price h * (∑ j ∈ Y, K h j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
  have hexcess :
      (∑ h : H, price h * ((∑ j ∈ Y, K h j) - minimum h)) =
        (∑ h : H, price h * (∑ j ∈ Y, K h j)) -
        ∑ h : H, price h * minimum h := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hrow, hcore, hexcess]
  ring

/-- Multi-hit prices strengthen the existing original-column deletion
law, provided every acquired requirement is true of the original
cover. The excess is nonnegative; no double counting of a selected
column, no independence assumption on the overlapping hit sets. -/
theorem originalMultiHitDualColumnBound
    {R J H : Type} [Fintype R] [Fintype H]
    (A : R → J → ℤ) (w : R → ℤ) (cost : J → ℤ)
    (K : H → J → ℤ) (price minimum : H → ℤ)
    (Y : Finset J) (paid : ∀ r, (∑ j ∈ Y, A r j) = 1)
    (nonnegPrice : ∀ h, 0 ≤ price h)
    (hits : ∀ h, minimum h ≤ ∑ j ∈ Y, K h j)
    (dual : ∀ j, (∑ r : R, w r * A r j) +
      (∑ h : H, price h * K h j) ≤ cost j)
    (budget : ℤ) (fits : (∑ j ∈ Y, cost j) ≤ budget)
    (j : J) (hj : j ∈ Y) :
    cost j - (∑ r : R, w r * A r j) -
      (∑ h : H, price h * K h j) ≤
      budget - (∑ r : R, w r) -
      (∑ h : H, price h * minimum h) := by
  classical
  have hs : ∀ i : J, 0 ≤ cost i - (∑ r : R, w r * A r i) -
      (∑ h : H, price h * K h i) := by
    intro i
    have hi := dual i
    linarith
  have he : 0 ≤ ∑ h : H, price h * ((∑ i ∈ Y, K h i) - minimum h) :=
    Finset.sum_nonneg (fun h _ => mul_nonneg (nonnegPrice h) (sub_nonneg.mpr (hits h)))
  have hj' :
      cost j - (∑ r : R, w r * A r j) -
        (∑ h : H, price h * K h j) ≤
        ∑ i ∈ Y, (cost i - (∑ r : R, w r * A r i) -
          (∑ h : H, price h * K h i)) :=
    Finset.single_le_sum (fun i _ => hs i) hj
  have hp := originalMultiHitDualPayment A w cost K price minimum Y paid
  linarith

end PNPCostedFrontierClosure
