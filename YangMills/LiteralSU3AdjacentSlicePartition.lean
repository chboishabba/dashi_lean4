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
    p.1 0 = -1 ∧ p.2 ≠ su2TimeDirection}

abbrev AdjacentInteriorIndex (L : ℕ) :=
  {p : FourDimensionalLinkIndex L //
    p.1 0 = -1 ∧ p.2 = su2TimeDirection}

abbrev AdjacentExteriorIndex (L : ℕ) :=
  {p : FourDimensionalLinkIndex L //
    ¬ (p.1 0 = 0 ∧ p.2 ≠ su2TimeDirection) ∧
    ¬ (p.1 0 = -1 ∧ p.2 ≠ su2TimeDirection) ∧
    ¬ (p.1 0 = -1 ∧ p.2 = su2TimeDirection)}

structure AdjacentSliceIndexPartition (L : ℕ) where
  [hL : Fact (1 < L)]
  indexEquiv :
    AdjacentSlice0Index L ⊕
      AdjacentSlice1Index L ⊕
      AdjacentInteriorIndex L ⊕
      AdjacentExteriorIndex L ≃ FourDimensionalLinkIndex L

theorem zmod_zero_ne_one_of_one_lt (L : ℕ) [Fact (1 < L)] :
    (0 : ZMod L) ≠ 1 := by
  letI : NeZero L := ⟨by omega⟩
  exact zero_ne_one

theorem zmod_zero_ne_neg_one_of_one_lt (L : ℕ) [Fact (1 < L)] :
    (0 : ZMod L) ≠ -1 := by
  intro h
  have h01 : (0 : ZMod L) = 1 := by
    simpa using congrArg Neg.neg h
  exact zmod_zero_ne_one_of_one_lt L h01

def adjacentSlabClassifier
    {L : ℕ} [Fact (1 < L)] :
    FourDimensionalLinkIndex L →
      AdjacentSlice0Index L ⊕
        (AdjacentSlice1Index L ⊕
          (AdjacentInteriorIndex L ⊕ AdjacentExteriorIndex L)) :=
  fun p =>
    if h0 : p.1 0 = 0 then
      if ht : p.2 = su2TimeDirection then
        Sum.inr (Sum.inr (Sum.inl ⟨p, h0, ht⟩))
      else
        Sum.inl ⟨p, h0, ht⟩
    else if hm : p.1 0 = -1 then
      if ht : p.2 = su2TimeDirection then
        Sum.inr (Sum.inr (Sum.inl ⟨p, hm, ht⟩))
      else
        Sum.inr (Sum.inl ⟨p, hm, ht⟩)
    else
      Sum.inr (Sum.inr (Sum.inr ⟨p, by
        constructor
        · intro h
          exact h0 h.1
        constructor
        · intro h
          exact hm h.1
        · intro h
          exact hm h.1⟩))

def adjacentSlabClassifierEquiv
    {L : ℕ} [Fact (1 < L)] :
    AdjacentSlice0Index L ⊕
      (AdjacentSlice1Index L ⊕
        (AdjacentInteriorIndex L ⊕ AdjacentExteriorIndex L)) ≃
      FourDimensionalLinkIndex L where
  toFun := fun s =>
    match s with
    | Sum.inl p => p.1
    | Sum.inr (Sum.inl p) => p.1
    | Sum.inr (Sum.inr (Sum.inl p)) => p.1
    | Sum.inr (Sum.inr (Sum.inr p)) => p.1
  invFun := adjacentSlabClassifier
  left_inv := by
    intro s
    rcases s with p | s
    · simp [adjacentSlabClassifier, p.2.1, p.2.2]
    · rcases s with p | s
      · have h0 : ¬ p.1 0 = 0 := by
          intro h
          exact zmod_zero_ne_neg_one_of_one_lt L
            (h.trans p.2.1.symm)
        simp [adjacentSlabClassifier, h0, p.2.1, p.2.2]
      · rcases s with p | p
        · simp [adjacentSlabClassifier, p.2.1, p.2.2]
        · have h0 : ¬ p.1 0 = 0 := by
            intro h
            by_cases ht : p.2 = su2TimeDirection
            · exact p.2.2.2 ⟨h, ht⟩
            · exact p.2.1 ⟨h, ht⟩
          by_cases hm : p.1 0 = -1
          · by_cases ht : p.2 = su2TimeDirection
            · simp [adjacentSlabClassifier, h0, hm, ht]
            · exact False.elim (p.2.2.1 ⟨hm, ht⟩)
          · simp [adjacentSlabClassifier, h0, hm, p.2]
  right_inv := by
    intro p
    by_cases h0 : p.1 0 = 0
    · by_cases ht : p.2 = su2TimeDirection
      · simp [adjacentSlabClassifier, h0, ht]
      · simp [adjacentSlabClassifier, h0, ht]
    · by_cases hm : p.1 0 = -1
      · by_cases ht : p.2 = su2TimeDirection
        · simp [adjacentSlabClassifier, h0, hm, ht]
        · simp [adjacentSlabClassifier, h0, hm, ht]
      · simp [adjacentSlabClassifier, h0, hm]

noncomputable def literalAdjacentSliceIndexPartition
    (L : ℕ) [Fact (1 < L)] :
    AdjacentSliceIndexPartition L where
  indexEquiv := adjacentSlabClassifierEquiv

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

noncomputable def literalAdjacentSliceFieldEquiv
    (L : ℕ) [Fact (1 < L)] :
    ((AdjacentSlice0Index L → SU3Matrix) ×
      ((AdjacentSlice1Index L → SU3Matrix) ×
        ((AdjacentInteriorIndex L → SU3Matrix) ×
          (AdjacentExteriorIndex L → SU3Matrix))) ≃ᵐ
      (FourDimensionalLinkIndex L → SU3Matrix) :=
  adjacentSliceFieldEquiv (literalAdjacentSliceIndexPartition L)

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

theorem literalSU3HaarInversionMeasurePreserving :
    MeasurePreserving (Inv.inv : SU3Matrix → SU3Matrix)
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix)
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix) :=
  su3OneLinkHaar_inv_measurePreserving

theorem literalSU3CoordinatewiseHaarInversionMeasurePreserving
    {I : Type*} [Fintype I] [MeasurableSpace I] :
    MeasurePreserving (coordinatewiseInverse (I := I))
      (Measure.pi (fun _ : I =>
        ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
          Measure SU3Matrix)))
      (Measure.pi (fun _ : I =>
        ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
          Measure SU3Matrix))) :=
  coordinatewiseInverse_measurePreserving
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
      Measure SU3Matrix)
    literalSU3HaarInversionMeasurePreserving

end RequestProject.YangMills
