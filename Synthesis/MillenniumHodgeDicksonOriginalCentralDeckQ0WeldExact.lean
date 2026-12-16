import Synthesis.MillenniumHodgeDicksonOriginalWholeEvenDeckOnActualRootExact

/-!
Section43: exact reconciliation of TWO already written original Hodge
constructions, without introducing an alternate root carrier:

(1) the Q0 polynomial partner on all six original root coordinates,
(2) the complete original even-sign derivative deck transported through
    actualRootFibreEquiv onto the SAME coupled root fibre.

Their central all-negative sign is literally the same operation ON
ActualRootFibre(a,y,delta). This removes an otherwise dangerous
ambiguity: source-matching at discriminant coordinates alone could
permit two unrelated actions on original roots.

The coupled sixfold product delta remains unchanged on both sides.
This is local deck compatibility, not a global projective Chow cycle.
Native Lean kernel execution and axiom inspection pending.
-/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section
variable {F : Type*} [Field F] [CharZero F]

/-- The original simultaneous six-root Q0 partner is precisely
multiplication by the CENTRAL even-sign deck, transported using the
actual original root↔signed-derivative equivalence. -/
theorem original_Q0_central_even_deck_agrees_on_actual_root
    (a y : Address → F) (δ : F)
    (s : ActualRootFibre a y δ) :
    originalEvenDeckActsOnActualRoot a y δ
        (originalAllSixNegativeEvenDeck (F := F)) s =
      originalQ0CoupledSixPartner a y δ s := by
  apply (actualRootFibreEquiv a y δ).injective
  apply Subtype.ext
  funext i
  rw [original_even_deck_actual_root_signed_coordinates]
  change (-1 : F) * dField (a i) (s.1 i) =
    dField (a i)
      (originalQ0AllSixPartner a s.1 i)
  rw [original_Q0_all_six_partner_derivative_flip]
  ring

/-- The full even-deck source action is nontrivial at every punctured
actual root, because its central member equals the already-proved
fixed-point-free Q0 partner. This witnesses nontriviality of the
ORIGINAL LOCAL deck, not nonzero primitive cohomology. -/
theorem original_central_even_deck_moves_every_punctured_root
    (a y : Address → F) (δ : F) (hδ : δ ≠ 0)
    (s : ActualRootFibre a y δ) :
    originalEvenDeckActsOnActualRoot a y δ
      (originalAllSixNegativeEvenDeck (F := F)) s ≠ s := by
  rw [original_Q0_central_even_deck_agrees_on_actual_root]
  exact original_Q0_coupled_partner_no_fixed_on_puncture a y δ hδ s

end
end DASHI.Hodge.DicksonCoupled
