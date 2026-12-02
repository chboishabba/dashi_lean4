import Mathlib
import Welds.PNPMCSPPrefixPatchExact

namespace PNPTerminalPolynomialCover
open scoped BigOperators

/-- A square-free Boolean polynomial over F2, represented by its distinct
nonzero monomial supports. Input words are sets of original one positions. -/
def evalSupport {N : Nat} (P : Finset (Finset (Fin N)))
    (x : Finset (Fin N)) : ZMod 2 :=
  ∑ s ∈ P, if s ⊆ x then 1 else 0

/-- At a minimum-cardinality nonzero support, no other term can contribute.
This is the elementary Boolean monomial argument, not a new identity. -/
theorem minimumTerm {N : Nat} (P : Finset (Finset (Fin N)))
    (t : Finset (Fin N)) (ht : t ∈ P)
    (minimal : ∀ s ∈ P, t.card ≤ s.card) :
    evalSupport P t = 1 := by
  classical
  unfold evalSupport
  rw [Finset.sum_eq_single t]
  · simp
  · intro s hs hne
    have hn : ¬ s ⊆ t := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (minimal s hs))
    simp [hn]
  · intro h
    exact (h ht).elim

/-- Source-authorized annihilation of all nonrejecting words is sufficient.
The output word has at most the declared monomial degree many one positions.
Neither acquisition nor a time-derived degree bound is assumed proved. -/
theorem sparseReject {N d : Nat} (R : Finset (Fin N) → Bool)
    (P : Finset (Finset (Fin N))) (nonempty : P.Nonempty)
    (degree : ∀ s ∈ P, s.card ≤ d)
    (cover : ∀ x, R x = false → evalSupport P x = 0) :
    ∃ x, x.card ≤ d ∧ R x = true := by
  classical
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image P Finset.card nonempty
  refine ⟨t, degree t ht, ?_⟩
  have h := minimumTerm P t ht hmin
  cases e : R t with
  | true => rfl
  | false =>
    have hbad : (0 : ZMod 2) = 1 := (cover t e).symm.trans h
    exact False.elim (zero_ne_one hbad)

/-- A positive equal-width transition defeats every strict fractional
contraction claimed for that individual transition. -/
theorem equalWidthNoGain (w p : Nat) (hw : 0 < w) (hp : 0 < p) :
    ¬ p * w ≤ (p - 1) * w := by
  have h : p - 1 < p := by omega
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right h hw)

end PNPTerminalPolynomialCover
