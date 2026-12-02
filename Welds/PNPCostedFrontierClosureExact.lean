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
