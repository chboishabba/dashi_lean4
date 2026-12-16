import Mathlib

namespace PNPPaddingGainCensus

/-- Finite portfolio.  No claim that localizing a miss is cheap. -/
theorem portfolioGain {X G : Type} (n : Nat)
    (run : Fin n → Option X) (Good : G → Prop) (decode : G → Fin n)
    (localize : ∀ i, run i = none → ∃ g, Good g ∧ decode g = i) :
    (∃ i x, run i = some x) ∨
    (∃ p : Fin n → G, (∀ i, Good (p i)) ∧ Function.Injective p) := by
  classical
  by_cases h : ∃ i x, run i = some x
  · exact Or.inl h
  · have misses : ∀ i, run i = none := by
      intro i
      cases e : run i with
      | none => rfl
      | some x => exact False.elim (h ⟨i, x, e⟩)
    have choices : ∀ i, ∃ g, Good g ∧ decode g = i :=
      fun i => localize i (misses i)
    choose p hp hd using choices
    exact Or.inr ⟨p, hp, fun i j e => (hd i).symm.trans
      ((congrArg decode e).trans (hd j))⟩

/-- An injective family consumes at least n places in a finite census. -/
theorem censusBound {G : Type} [DecidableEq G] (n : Nat)
    (census : Finset G) (p : Fin n → G) (inj : Function.Injective p)
    (inside : ∀ i, p i ∈ census) : n ≤ census.card := by
  classical
  have sub : Finset.univ.image p ⊆ census := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact inside i
  have card : (Finset.univ.image p).card = n := by
    rw [Finset.card_image_of_injective _ inj]
    simp
  exact card ▸ Finset.card_le_card sub

/-- Sparse census forces a successful portfolio member. -/
theorem sparseForcesHit {X G : Type} [DecidableEq G] (n : Nat)
    (run : Fin n → Option X) (census : Finset G) (decode : G → Fin n)
    (localize : ∀ i, run i = none → ∃ g, g ∈ census ∧ decode g = i)
    (small : census.card < n) : ∃ i x, run i = some x := by
  rcases portfolioGain n run (fun g => g ∈ census) decode localize with h | h
  · exact h
  · obtain ⟨p, inside, inj⟩ := h
    exact False.elim (Nat.not_lt_of_ge (censusBound n census p inj inside) small)

end PNPPaddingGainCensus
