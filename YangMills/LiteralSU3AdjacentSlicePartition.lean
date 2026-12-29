import Mathlib
import YangMills.LiteralSU3SlabSameObjectWeld

/-!
# Adjacent-slice index and Haar-inversion infrastructure

The one-site torus is excluded explicitly: a classifier using x₀ = 0 and
x₀ = 1 requires 1 < L.  The index equivalence is therefore a named source
object, not an implicit coercion.

The product inversion theorem is fully constructive once the normalized
one-link SU(3) Haar inversion theorem is supplied.
-/

namespace RequestProject.YangMills

open MeasureTheory

abbrev AdjacentSlice0Index (L : ℕ) :=
  {p : FourDimensionalLinkIndex L //
    p.1 0 = 0 ∧ p.2 ≠ su2TimeDirection}

abbrev AdjacentSlice1Index (L : ℕ) :=
  {p : FourDimensionalLinkIndex L //
    p.1 0 = 1 ∧ p.2 ≠ su2TimeDirection}

abbrev AdjacentInteriorIndex (L : ℕ) :=
  {p : FourDimensionalLinkIndex L //
    p.1 0 = 0 ∧ p.2 = su2TimeDirection}

abbrev AdjacentExteriorIndex (L : ℕ) :=
  {p : FourDimensionalLinkIndex L //
    ¬ (p.1 0 = 0 ∧ p.2 ≠ su2TimeDirection) ∧
    ¬ (p.1 0 = 1 ∧ p.2 ≠ su2TimeDirection) ∧
    ¬ (p.1 0 = 0 ∧ p.2 = su2TimeDirection)}

structure AdjacentSliceIndexPartition (L : ℕ) where
  [hL : Fact (1 < L)]
  indexEquiv :
    AdjacentSlice0Index L ⊕
      AdjacentSlice1Index L ⊕
      AdjacentInteriorIndex L ⊕
      AdjacentExteriorIndex L ≃ FourDimensionalLinkIndex L

/-- The carrier-level lift of an index partition to SU(3) link fields. -/
noncomputable def adjacentSliceFieldEquiv
    {L : ℕ} (P : AdjacentSliceIndexPartition L) :
    ((AdjacentSlice0Index L → SU3Matrix) ×
      ((AdjacentSlice1Index L → SU3Matrix) ×
        ((AdjacentInteriorIndex L → SU3Matrix) ×
          (AdjacentExteriorIndex L → SU3Matrix))) ≃ᵐ
      (FourDimensionalLinkIndex L → SU3Matrix) := by
  let left :
      ((AdjacentSlice0Index L → SU3Matrix) ×
        ((AdjacentSlice1Index L → SU3Matrix) ×
          ((AdjacentInteriorIndex L → SU3Matrix) ×
            (AdjacentExteriorIndex L → SU3Matrix))) ≃ᵐ
        ((AdjacentSlice0Index L ⊕
          (AdjacentSlice1Index L ⊕
            (AdjacentInteriorIndex L ⊕ AdjacentExteriorIndex L))) → SU3Matrix) :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : AdjacentSlice0Index L ⊕
        (AdjacentSlice1Index L ⊕
          (AdjacentInteriorIndex L ⊕ AdjacentExteriorIndex L)) => SU3Matrix)).symm
  exact left.trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : FourDimensionalLinkIndex L => SU3Matrix)
      P.indexEquiv)

def coordinatewiseInverse
    {I : Type*} (f : I → SU3Matrix) : I → SU3Matrix :=
  fun i => (f i)⁻¹

theorem coordinatewiseInverse_involutive
    {I : Type*} (f : I → SU3Matrix) :
    coordinatewiseInverse (coordinatewiseInverse f) = f := by
  funext i
  simp [coordinatewiseInverse]

theorem coordinatewiseInverse_measurePreserving
    {I : Type*} [Fintype I] [MeasurableSpace I]
    (μ : Measure SU3Matrix)
    (hInv : MeasurePreserving (Inv.inv : SU3Matrix → SU3Matrix) μ μ) :
    MeasurePreserving (coordinatewiseInverse (I := I))
      (Measure.pi (fun _ : I => μ))
      (Measure.pi (fun _ : I => μ)) := by
  classical
  exact measurePreserving_pi (fun _ => μ) (fun _ => μ) (fun _ => hInv)

end RequestProject.YangMills
