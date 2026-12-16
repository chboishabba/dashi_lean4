import Synthesis.MillenniumHodgeDicksonOriginalEvenDeckActionLawExact

/-!
Section45: the ORIGINAL whole even-sign action is FREE on the
original punctured coupled sixfold root fibre.

The exact original delta != 0 forces every signed derivative
coordinate to be nonzero. If an even-sign e fixes an actual root,
e_i*d_i=d_i at every original address; cancelling the *nonzero
original derivative*, not a fitted numerical root, yields e_i=1.
Therefore the only stabilizer is the original even deck identity.

This pays the missing free action as a theorem about the actual
original action (not merely a separately defined based equivalence).
It is still LOCAL to punctured coupled incidence; original global
projective descent, proper Chow cycle, and primitive class pairing
remain unproved. Kernel check pending.
-/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section
variable {F : Type*} [Field F] [CharZero F]

theorem original_even_deck_actual_action_fixed_iff_identity
    (a y : Address → F) (δ : F) (hδ : δ ≠ 0)
    (e : EvenDeck F) (s : ActualRootFibre a y δ) :
    originalEvenDeckActsOnActualRoot a y δ e s = s ↔
      e = originalEvenDeckOne := by
  constructor
  · intro hf
    apply Subtype.ext
    funext i
    have hcoords := congrArg Subtype.val
      (congrArg (actualRootFibreEquiv a y δ) hf)
    have hi := congrFun
      ((original_even_deck_actual_root_signed_coordinates a y δ e s).symm.trans hcoords) i
    have hd : (actualRootFibreEquiv a y δ s).1 i ≠ 0 :=
      signedFibre_nonzero
        ((actualRootFibreEquiv a y δ) s) hδ i
    exact mul_right_cancel₀ hd (by simpa using hi)
  · intro he
    subst e
    exact original_even_deck_actual_root_one a y δ s

/-- Every NONIDENTITY source even-sign vector changes every point
of the true delta!=0 coupled root fibre; no signed branch can have
a nontrivial stabilizer without collapsing the original product. -/
theorem original_even_deck_no_fixed_for_nonidentity
    (a y : Address → F) (δ : F) (hδ : δ ≠ 0)
    (e : EvenDeck F) (he : e ≠ originalEvenDeckOne)
    (s : ActualRootFibre a y δ) :
    originalEvenDeckActsOnActualRoot a y δ e s ≠ s := by
  intro hf
  exact he ((original_even_deck_actual_action_fixed_iff_identity
    a y δ hδ e s).mp hf)

end
end DASHI.Hodge.DicksonCoupled
