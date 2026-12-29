[main d4a0e749] Generalize four-sector Wilson action bound
 1 file changed, 3 insertions(+), 1 deletion(-)
import Mathlib
import YangMills.LiteralSU3AdjacentSlicePartition
import YangMills.LiteralSU3SlabSameObjectWeld

/-!
# Four-sector adjacent-slab Wilson kernel

This is the correctly typed rectangular two-slice layer.  It keeps Slice0,
Slice1, Interior, and Exterior separate, and integrates both Interior and
Exterior.  It does not collapse the two endpoint carriers merely to fit the
older symmetric kernel record.
-/

namespace RequestProject.YangMills

open MeasureTheory

structure FourSectorSlabSource
    (Slice0 Slice1 Interior Exterior : Type*)
    [MeasurableSpace Slice0] [MeasurableSpace Slice1]
    [MeasurableSpace Interior] [MeasurableSpace Exterior] where
  slice0Measure : Measure Slice0
  slice1Measure : Measure Slice1
  interiorMeasure : Measure Interior
  exteriorMeasure : Measure Exterior
  interiorProbability : IsProbabilityMeasure interiorMeasure
  exteriorProbability : IsProbabilityMeasure exteriorMeasure
  action : Slice0 → Slice1 → Interior → Exterior → ℝ
  actionMeasurable :
    Measurable (fun p : Slice0 × Slice1 × Interior × Exterior =>
      action p.1 p.2.1 p.2.2.1 p.2.2.2)
  actionNonnegative : ∀ u₀ u₁ i e, 0 ≤ action u₀ u₁ i e
  actionBound : ℝ
  actionBoundNonnegative : 0 ≤ actionBound
  actionUpperBound : ∀ u₀ u₁ i e, action u₀ u₁ i e ≤ actionBound
  swap0 : Slice0 → Slice1
  swap1 : Slice1 → Slice0
  swapInterior : Interior → Interior
  swapExterior : Exterior → Exterior
  interiorExteriorMeasurePreserving :
    MeasurePreserving
      (fun p : Interior × Exterior =>
        (swapInterior p.1, swapExterior p.2))
      (interiorMeasure.prod exteriorMeasure)
      (interiorMeasure.prod exteriorMeasure)
  actionSwap :
    ∀ u₀ u₁ i e,
      action u₀ u₁ i e =
        action (swap1 u₁) (swap0 u₀) (swapInterior i) (swapExterior e)
  actionIntegrable :
    ∀ u₀ u₁,
      Integrable
        (fun p : Interior × Exterior =>
          Real.exp (-(action u₀ u₁ p.1 p.2)))
        (interiorMeasure.prod exteriorMeasure)

namespace FourSectorSlabSource

variable {Slice0 Slice1 Interior Exterior : Type*}
  [MeasurableSpace Slice0] [MeasurableSpace Slice1]
  [MeasurableSpace Interior] [MeasurableSpace Exterior]
  (S : FourSectorSlabSource Slice0 Slice1 Interior Exterior)

noncomputable def kernel (u₀ : Slice0) (u₁ : Slice1) : ℝ :=
  ∫ p : Interior × Exterior,
    Real.exp (-(S.action u₀ u₁ p.1 p.2))
    ∂(S.interiorMeasure.prod S.exteriorMeasure)

theorem kernel_nonnegative (u₀ : Slice0) (u₁ : Slice1) :
    0 ≤ S.kernel u₀ u₁ := by
  apply integral_nonneg
  intro p
  exact (Real.exp_pos _).le

theorem kernel_le_one (u₀ : Slice0) (u₁ : Slice1) :
    S.kernel u₀ u₁ ≤ 1 := by
  calc
    S.kernel u₀ u₁ ≤
        ∫ _ : Interior × Exterior, (1 : ℝ)
          ∂(S.interiorMeasure.prod S.exteriorMeasure) := by
      apply integral_mono_ae
      · exact (S.actionIntegrable u₀ u₁).norm
      · exact integrable_const
      · filter_upwards with p
        exact Real.exp_le_one_iff.mpr
          (S.actionNonnegative u₀ u₁ p.1 p.2)
    _ = 1 := by simp

theorem kernel_lower_bound (u₀ : Slice0) (u₁ : Slice1) :
    Real.exp (-1) ≤ S.kernel u₀ u₁ := by
  calc
    ∫ _ : Interior × Exterior, Real.exp (-1)
        ∂(S.interiorMeasure.prod S.exteriorMeasure)
        ≤ S.kernel u₀ u₁ := by
      apply integral_mono_ae
      · exact integrable_const
      · exact (S.actionIntegrable u₀ u₁).norm
      · filter_upwards with p
        exact Real.exp_le_exp.mpr
          (by linarith [S.actionUpperBound u₀ u₁ p.1 p.2])
    _ = Real.exp (-1) := by simp

theorem kernel_strictly_positive (u₀ : Slice0) (u₁ : Slice1) :
    0 < S.kernel u₀ u₁ :=
  lt_of_lt_of_le (Real.exp_pos _) (S.kernel_lower_bound u₀ u₁)

theorem kernel_slice_swap
    (u₀ : Slice0) (u₁ : Slice1) :
    S.kernel u₀ u₁ = S.kernel (S.swap1 u₁) (S.swap0 u₀) := by
  unfold kernel
  let f : Interior × Exterior → ℝ :=
    fun p => Real.exp (-(S.action (S.swap1 u₁) (S.swap0 u₀) p.1 p.2))
  have hpoint :
      (fun p : Interior × Exterior =>
        Real.exp (-(S.action u₀ u₁ p.1 p.2))) =
      (fun p : Interior × Exterior =>
        f (S.swapInterior p.1, S.swapExterior p.2)) := by
    funext p
    simp only [f]
    rw [S.actionSwap]
  rw [hpoint]
  symm
  exact S.interiorExteriorMeasurePreserving.integral_comp' f

end FourSectorSlabSource

abbrev LiteralSU3FourSectorSlice0 (L : ℕ) :=
  AdjacentSlice0Index L

abbrev LiteralSU3FourSectorSlice1 (L : ℕ) :=
  AdjacentSlice1Index L

abbrev LiteralSU3FourSectorInterior (L : ℕ) :=
  AdjacentInteriorIndex L

abbrev LiteralSU3FourSectorExterior (L : ℕ) :=
  AdjacentExteriorIndex L

noncomputable def literalSU3FourSectorAssemble
    {L : ℕ} [Fact (1 < L)] :
    (LiteralSU3FourSectorSlice0 L → SU3Matrix) ×
      ((LiteralSU3FourSectorSlice1 L → SU3Matrix) ×
        ((LiteralSU3FourSectorInterior L → SU3Matrix) ×
          (LiteralSU3FourSectorExterior L → SU3Matrix))) →
      (FourDimensionalLinkIndex L → SU3Matrix) :=
  literalAdjacentSliceFieldEquiv (L := L)

noncomputable def literalSU3FourSectorWilsonAction
    {L : ℕ} [Fact (1 < L)] (β : ℝ)
    (fields :
      (LiteralSU3FourSectorSlice0 L → SU3Matrix) ×
        ((LiteralSU3FourSectorSlice1 L → SU3Matrix) ×
          ((LiteralSU3FourSectorInterior L → SU3Matrix) ×
            (LiteralSU3FourSectorExterior L → SU3Matrix)))) : ℝ :=
  fourDimensionalClassAction L su3ClassCost
    (fourDimensionalUnflattenLinks (literalSU3FourSectorAssemble fields)) β

theorem literalSU3FourSectorWilsonAction_measurable
    {L : ℕ} [Fact (1 < L)] (β : ℝ) :
    Measurable (literalSU3FourSectorWilsonAction (L := L) β) := by
  fun_prop

theorem literalSU3FourSectorWilsonAction_bounds
    {L : ℕ} [Fact (1 < L)] (β : ℝ) (hβ : 0 ≤ β) (fields :
      (LiteralSU3FourSectorSlice0 L → SU3Matrix) ×
        ((LiteralSU3FourSectorSlice1 L → SU3Matrix) ×
          ((LiteralSU3FourSectorInterior L → SU3Matrix) ×
            (LiteralSU3FourSectorExterior L → SU3Matrix)))) :
    0 ≤ literalSU3FourSectorWilsonAction (L := L) β fields ∧
    literalSU3FourSectorWilsonAction (L := L) β fields ≤
      2 * β * ((fourDimensionalPlaquetteSet L).card : ℝ) := by
  exact four_dimensional_class_action_bounds
    L su3ClassCost su3_class_cost_bounds
    (fourDimensionalUnflattenLinks (literalSU3FourSectorAssemble fields)) β hβ

end RequestProject.YangMills
