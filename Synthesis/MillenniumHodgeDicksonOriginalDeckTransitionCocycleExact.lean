import Synthesis.MillenniumHodgeDicksonOriginalEvenDeckFreeActionExact

/-! Actual root transition cocycle on the same punctured fibre.
This is the algebraic local transition law; projective chart transport
and descent across the branch divisor remain separate obligations. -/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section
variable {F : Type*} [Field F] [CharZero F]

def originalRootTransition (a y : Address → F) (δ : F)
    (hδ : δ ≠ 0) (s t : ActualRootFibre a y δ) : EvenDeck F :=
  (originalActualRootEvenDeckEquiv a y δ s hδ).symm t

theorem original_root_transition_coordinate
    (a y : Address → F) (δ : F) (hδ : δ ≠ 0)
    (s t : ActualRootFibre a y δ) (i : Address) :
    (originalRootTransition a y δ hδ s t).1 i =
      (actualRootFibreEquiv a y δ t).1 i /
      (actualRootFibreEquiv a y δ s).1 i := by
  rfl

theorem original_root_transition_reconstruct
    (a y : Address → F) (δ : F) (hδ : δ ≠ 0)
    (s t : ActualRootFibre a y δ) :
    originalEvenDeckActsOnActualRoot a y δ
      (originalRootTransition a y δ hδ s t) s = t := by
  apply (actualRootFibreEquiv a y δ).injective
  apply Subtype.ext
  funext i
  rw [original_even_deck_actual_root_signed_coordinates,
      original_root_transition_coordinate]
  exact div_mul_cancel₀ _ (signedFibre_nonzero
    (actualRootFibreEquiv a y δ s) hδ i)

theorem original_root_transition_identity
    (a y : Address → F) (δ : F) (hδ : δ ≠ 0)
    (s : ActualRootFibre a y δ) :
    originalRootTransition a y δ hδ s s = originalEvenDeckOne := by
  apply (original_even_deck_actual_action_fixed_iff_identity
    a y δ hδ _ s).mp
  exact original_root_transition_reconstruct a y δ hδ s s

theorem original_root_transition_cocycle
    (a y : Address → F) (δ : F) (hδ : δ ≠ 0)
    (s t u : ActualRootFibre a y δ) :
    originalEvenDeckMul (originalRootTransition a y δ hδ t u)
      (originalRootTransition a y δ hδ s t) =
      originalRootTransition a y δ hδ s u := by
  apply Subtype.ext
  funext i
  change (originalRootTransition a y δ hδ t u).1 i *
    (originalRootTransition a y δ hδ s t).1 i =
    (originalRootTransition a y δ hδ s u).1 i
  rw [original_root_transition_coordinate,
      original_root_transition_coordinate,
      original_root_transition_coordinate]
  have hs := signedFibre_nonzero (actualRootFibreEquiv a y δ s) hδ i
  have ht := signedFibre_nonzero (actualRootFibreEquiv a y δ t) hδ i
  field_simp

end
end DASHI.Hodge.DicksonCoupled
