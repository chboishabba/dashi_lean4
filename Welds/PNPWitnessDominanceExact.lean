import Mathlib
import Welds.PNPFixedSourceGainExact

namespace PNPWitnessDominance

/-- A one-way witness lift suffices for replacing an OR alternative.
No complete semantic equality, inverse, or SAT oracle is necessary. -/
theorem dominatedAlternative {A B : Type} (P : A → Prop) (Q : B → Prop)
    (lift : B → A) (sound : ∀ b, Q b → P (lift b)) :
    ((∃ a, P a) ∨ (∃ b, Q b)) ↔ ∃ a, P a := by
  constructor
  · rintro (h | ⟨b,hb⟩)
    · exact h
    · exact ⟨lift b,sound b hb⟩
  · exact Or.inl

open PNPFixedSourceGain

/-- In the same named remaining coordinates, a subset clause of the
stronger source pays each clause of the weaker source. -/
theorem clauseDominance {n : Nat} (A B : CNF n)
    (sub : ∀ c ∈ A, ∃ d ∈ B, ∀ l ∈ d, l ∈ c)
    (x : Assignment n) (hx : Sat B x) : Sat A x := by
  intro c hc
  obtain ⟨d,hd,inc⟩ := sub c hc
  obtain ⟨l,hl,hv⟩ := hx d hd
  exact ⟨l,inc l hl,hv⟩

/-- Distinct prescribed suffix assignments are incomparable under
identity-coordinate witness transport. This is not a solver lower bound. -/
theorem singletonDominance {X : Type} (a b : X) :
    (∀ x, x = b → x = a) ↔ a = b := by
  constructor
  · intro h
    exact (h b rfl).symm
  · intro h x hx
    exact hx.trans h.symm

end PNPWitnessDominance
