import Synthesis.MillenniumHodgeDicksonOriginalPuncturedCoupledDeckFreeExact

/-!
Section42: the WHOLE original even-sign deck, not only the central
sixfold all-negative involution, acts on the actual coupled Q0 root
fibre.  We reuse the already-owned equivalences

  ActualRootFibre a y delta ≃ SignedFibre D delta
  EvenDeck F ≃ SignedFibre D delta  (based at s, delta != 0).

The actual root action is the conjugate of multiplication of signed
derivatives by the original even deck.  This proves the *full*
32-sheet source geometry after choosing an actual punctured point:
every other actual root is uniquely realized by an admissible
six-coordinate sign vector.  No new formal group, synthetic root
equation, independent series or choice of a different delta appears.

This is local punctured algebraic incidence, NOT global monodromy,
a proper projective Chow cycle or nonzero primitive Hodge pairing.
Native Lean/Lake acceptance is still required.
-/
namespace DASHI.Hodge.DicksonCoupled
open scoped BigOperators
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- Original even-sign vector multiplication transported through the
actual Q0 root/signed-derivative equivalence.  Every source constraint
in ActualRootFibre is preserved by construction. -/
def originalEvenDeckActsOnActualRoot
    (a y : Address → F) (δ : F)
    (e : EvenDeck F) (s : ActualRootFibre a y δ) :
    ActualRootFibre a y δ :=
  (actualRootFibreEquiv a y δ).symm
    ⟨(fun i => e.1 i * (actualRootFibreEquiv a y δ s).1 i), by
      constructor
      · intro i
        rw [mul_pow, e.2.1 i,
          (actualRootFibreEquiv a y δ s).2.1 i, one_mul]
      · rw [Finset.prod_mul_distrib, e.2.2,
          (actualRootFibreEquiv a y δ s).2.2, one_mul]⟩

/-- Pointwise exact source sign law: there is no unlicensed root
choice after the actual signed-derivative projection. -/
theorem original_even_deck_actual_root_signed_coordinates
    (a y : Address → F) (δ : F)
    (e : EvenDeck F) (s : ActualRootFibre a y δ) :
    (actualRootFibreEquiv a y δ
       (originalEvenDeckActsOnActualRoot a y δ e s)).1 =
      (fun i => e.1 i * (actualRootFibreEquiv a y δ s).1 i) := by
  exact congrArg Subtype.val
    ((actualRootFibreEquiv a y δ).apply_symm_apply _)

/-- Every other coupled root has a UNIQUE original even-sign deck
representative relative to a genuine punctured source root.
The previously established signed-fibre-deck equivalence supplies
the nontrivial uniqueness (including all six product constraints). -/
def originalActualRootEvenDeckEquiv
    (a y : Address → F) (δ : F)
    (s : ActualRootFibre a y δ) (hδ : δ ≠ 0) :
    EvenDeck F ≃ ActualRootFibre a y δ :=
  (signedFibreDeckEquiv ((actualRootFibreEquiv a y δ) s) hδ).trans
    (actualRootFibreEquiv a y δ).symm

/-- This actual source equivalence is injective: two distinct
admissible original even sign vectors cannot secretly collapse
to the same coupled-root point when δ != 0. -/
theorem original_actual_even_deck_faithful_on_puncture
    (a y : Address → F) (δ : F)
    (s : ActualRootFibre a y δ) (hδ : δ ≠ 0)
    (e₁ e₂ : EvenDeck F)
    (heq : (originalActualRootEvenDeckEquiv a y δ s hδ) e₁ =
      (originalActualRootEvenDeckEquiv a y δ s hδ) e₂) :
    e₁ = e₂ :=
  (originalActualRootEvenDeckEquiv a y δ s hδ).injective heq

/-- The exact orbit covers ALL actual roots with the original
signed product δ. This is source-local transitivity, not an
unproved global projective monodromy assertion. -/
theorem original_actual_even_deck_transitive_on_puncture
    (a y : Address → F) (δ : F)
    (s : ActualRootFibre a y δ) (hδ : δ ≠ 0)
    (t : ActualRootFibre a y δ) :
    ∃ e : EvenDeck F,
      (originalActualRootEvenDeckEquiv a y δ s hδ) e = t :=
  ⟨(originalActualRootEvenDeckEquiv a y δ s hδ).symm t,
    (originalActualRootEvenDeckEquiv a y δ s hδ).apply_symm_apply t⟩

end
end DASHI.Hodge.DicksonCoupled
