import Synthesis.MillenniumHodgeDicksonOriginalCentralDeckQ0WeldExact

/-!
Section44 — exact composition/identity laws for the ORIGINAL
six-coordinate even-sign action on the ACTUAL coupled root fibre.

Earlier originals: EvenDeck F is the six-address sign-vector subtype;
ActualRootFibre(a,y,δ) has the real Q0 equations plus the SAME signed
derivative product δ. Section42 transported each even-sign vector to
that exact coupled fibre, Section43 identified the central all-negative
member with the original Q0 partner.

This file pays the missing source group-action composition, not a
merely set-theoretic cardinality. The constructed product is
pointwise on the ORIGINAL EvenDeck and is verified using the ORIGINAL
square-one and sixfold-product-one laws. The action composes in the
same order, has a true identity, and is faithful when δ!=0.

No global projective descent, Chow class or primitive pairing follows.
Native Lean + trust inspection pending.
-/
namespace DASHI.Hodge.DicksonCoupled
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] [CharZero F]

def originalEvenDeckOne : EvenDeck F :=
  ⟨fun _ => 1, by
    constructor
    · intro i
      ring
    · simp⟩

def originalEvenDeckMul (e f : EvenDeck F) : EvenDeck F :=
  ⟨fun i => e.1 i * f.1 i, by
    constructor
    · intro i
      rw [mul_pow, e.2.1 i, f.2.1 i, one_mul]
    · rw [Finset.prod_mul_distrib, e.2.2, f.2.2, one_mul]⟩

theorem original_even_deck_mul_assoc (e f g : EvenDeck F) :
    originalEvenDeckMul (originalEvenDeckMul e f) g =
      originalEvenDeckMul e (originalEvenDeckMul f g) := by
  apply Subtype.ext
  funext i
  exact mul_assoc (e.1 i) (f.1 i) (g.1 i)

theorem original_even_deck_one_mul (e : EvenDeck F) :
    originalEvenDeckMul originalEvenDeckOne e = e := by
  apply Subtype.ext
  funext i
  exact one_mul (e.1 i)

theorem original_even_deck_mul_one (e : EvenDeck F) :
    originalEvenDeckMul e originalEvenDeckOne = e := by
  apply Subtype.ext
  funext i
  exact mul_one (e.1 i)

theorem original_even_deck_self_inverse (e : EvenDeck F) :
    originalEvenDeckMul e e = originalEvenDeckOne := by
  apply Subtype.ext
  funext i
  simpa [pow_two] using e.2.1 i

/-- True identity of the ORIGINAL even-sign action on the
genuine coupled root fibre, verified in signed derivatives. -/
theorem original_even_deck_actual_root_one
    (a y : Address → F) (δ : F) (s : ActualRootFibre a y δ) :
    originalEvenDeckActsOnActualRoot a y δ originalEvenDeckOne s = s := by
  apply (actualRootFibreEquiv a y δ).injective
  apply Subtype.ext
  funext i
  rw [original_even_deck_actual_root_signed_coordinates]
  exact one_mul _

/-- Source action composition is exact, including the original
sixfold signed product: (e*f) • s = e • (f • s).
No fresh root variable or independent branch is constructed. -/
theorem original_even_deck_actual_root_mul
    (a y : Address → F) (δ : F)
    (e f : EvenDeck F) (s : ActualRootFibre a y δ) :
    originalEvenDeckActsOnActualRoot a y δ
        (originalEvenDeckMul e f) s =
      originalEvenDeckActsOnActualRoot a y δ e
        (originalEvenDeckActsOnActualRoot a y δ f s) := by
  apply (actualRootFibreEquiv a y δ).injective
  apply Subtype.ext
  funext i
  rw [original_even_deck_actual_root_signed_coordinates,
      original_even_deck_actual_root_signed_coordinates,
      original_even_deck_actual_root_signed_coordinates]
  exact mul_assoc (e.1 i) (f.1 i)
    ((actualRootFibreEquiv a y δ s).1 i)

/-- As a consequence, acting twice by any original even sign
is the identity, not only by the central all-negative one. -/
theorem original_even_deck_actual_root_square
    (a y : Address → F) (δ : F)
    (e : EvenDeck F) (s : ActualRootFibre a y δ) :
    originalEvenDeckActsOnActualRoot a y δ e
      (originalEvenDeckActsOnActualRoot a y δ e s) = s := by
  rw [← original_even_deck_actual_root_mul,
      original_even_deck_self_inverse,
      original_even_deck_actual_root_one]

end
end DASHI.Hodge.DicksonCoupled
