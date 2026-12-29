import Mathlib
import YangMills.LiteralSU3FourSectorSlabKernel
import YangMills.LiteralSU3AdjacentSlicePartition

namespace RequestProject.YangMills

open MeasureTheory

structure RectangularHaarAdjacentSlabKernelData
    (Slice0 Slice1 Interior Exterior : Type*)
    [MeasurableSpace Slice0] [MeasurableSpace Slice1]
    [MeasurableSpace Interior] [MeasurableSpace Exterior] where
  slice0Measure : Measure Slice0
  slice1Measure : Measure Slice1
  interiorMeasure : Measure Interior
  exteriorMeasure : Measure Exterior
  slice0Probability : IsProbabilityMeasure slice0Measure
  slice1Probability : IsProbabilityMeasure slice1Measure
  interiorProbability : IsProbabilityMeasure interiorMeasure
  exteriorProbability : IsProbabilityMeasure exteriorMeasure
  sliceEquiv : Slice0 ≃ Slice1
  sliceEquivMeasurePreserving :
    MeasurePreserving sliceEquiv slice0Measure slice1Measure
  action : Slice0 → Slice1 → Interior → Exterior → ℝ
  actionMeasurable : Measurable (fun p : Slice0 × Slice1 × Interior × Exterior =>
    action p.1 p.2.1 p.2.2.1 p.2.2.2)
  actionNonnegative : ∀ u₀ u₁ i e, 0 ≤ action u₀ u₁ i e
  actionBound : ℝ
  actionBoundNonnegative : 0 ≤ actionBound
  actionUpperBound : ∀ u₀ u₁ i e, action u₀ u₁ i e ≤ actionBound
  swap0 : Slice0 → Slice1
  swap1 : Slice1 → Slice0
  swapInterior : Interior → Interior
  swapExterior : Exterior → Exterior
  fiberMeasurePreserving :
    MeasurePreserving
      (fun p : Interior × Exterior => (swapInterior p.1, swapExterior p.2))
      (interiorMeasure.prod exteriorMeasure)
      (interiorMeasure.prod exteriorMeasure)
  actionSwap : ∀ u₀ u₁ i e,
    action u₀ u₁ i e =
      action (swap1 u₁) (swap0 u₀) (swapInterior i) (swapExterior e)
  actionIntegrable : ∀ u₀ u₁,
    Integrable (fun p : Interior × Exterior =>
      Real.exp (-(action u₀ u₁ p.1 p.2)))
      (interiorMeasure.prod exteriorMeasure)

namespace RectangularHaarAdjacentSlabKernelData

variable {Slice0 Slice1 Interior Exterior : Type*}
  [MeasurableSpace Slice0] [MeasurableSpace Slice1]
  [MeasurableSpace Interior] [MeasurableSpace Exterior]
  (D : RectangularHaarAdjacentSlabKernelData Slice0 Slice1 Interior Exterior)

noncomputable def kernel (u₀ : Slice0) (u₁ : Slice1) : ℝ :=
  ∫ p : Interior × Exterior, Real.exp (-(D.action u₀ u₁ p.1 p.2))
    ∂(D.interiorMeasure.prod D.exteriorMeasure)

theorem kernel_nonnegative (u₀ : Slice0) (u₁ : Slice1) :
    0 ≤ D.kernel u₀ u₁ := by
  apply integral_nonneg
  intro p
  exact (Real.exp_pos _).le

theorem kernel_le_one (u₀ : Slice0) (u₁ : Slice1) :
    D.kernel u₀ u₁ ≤ 1 := by
  calc
    D.kernel u₀ u₁ ≤ ∫ _ : Interior × Exterior, (1 : ℝ)
        ∂(D.interiorMeasure.prod D.exteriorMeasure) := by
      apply integral_mono_ae
      · exact (D.actionIntegrable u₀ u₁).norm
      · exact integrable_const
      · filter_upwards with p
        exact Real.exp_le_one_iff.mpr (D.actionNonnegative u₀ u₁ p.1 p.2)
    _ = 1 := by simp

theorem kernel_strictly_positive (u₀ : Slice0) (u₁ : Slice1) :
    0 < D.kernel u₀ u₁ := by
  have h :
      Real.exp (-1) ≤ D.kernel u₀ u₁ := by
    calc
      ∫ _ : Interior × Exterior, Real.exp (-1)
          ∂(D.interiorMeasure.prod D.exteriorMeasure) ≤ D.kernel u₀ u₁ := by
        apply integral_mono_ae
        · exact integrable_const
        · exact (D.actionIntegrable u₀ u₁).norm
        · filter_upwards with p
          exact Real.exp_le_exp.mpr
            (by linarith [D.actionUpperBound u₀ u₁ p.1 p.2])
      _ = Real.exp (-1) := by simp
  exact lt_of_lt_of_le (Real.exp_pos _) h

theorem kernel_slice_swap (u₀ : Slice0) (u₁ : Slice1) :
    D.kernel u₀ u₁ = D.kernel (D.swap1 u₁) (D.swap0 u₀) := by
  unfold kernel
  let f : Interior × Exterior → ℝ :=
    fun p => Real.exp (-(D.action (D.swap1 u₁) (D.swap0 u₀) p.1 p.2))
  have hp :
      (fun p : Interior × Exterior =>
        Real.exp (-(D.action u₀ u₁ p.1 p.2))) =
      (fun p : Interior × Exterior =>
        f (D.swapInterior p.1, D.swapExterior p.2)) := by
    funext p
    simp only [f]
    rw [D.actionSwap]
  rw [hp]
  symm
  exact D.fiberMeasurePreserving.integral_comp' f

end RectangularHaarAdjacentSlabKernelData

abbrev LiteralSU3TwoSliceCarrier (L : ℕ) :=
  (AdjacentSlice0Index L → SU3Matrix) ×
    ((AdjacentSlice1Index L → SU3Matrix) ×
      ((AdjacentInteriorIndex L → SU3Matrix) ×
        (AdjacentExteriorIndex L → SU3Matrix)))

noncomputable def literalSU3TwoSliceAssemble
    {L : ℕ} [Fact (1 < L)] :
    LiteralSU3TwoSliceCarrier L →
      (FourDimensionalLinkIndex L → SU3Matrix) :=
  literalAdjacentSliceFieldEquiv (L := L)

noncomputable def literalSU3TwoSliceWilsonAction
    {L : ℕ} [Fact (1 < L)] (β : ℝ)
    (s : LiteralSU3TwoSliceCarrier L) : ℝ :=
  fourDimensionalClassAction L su3ClassCost
    (fourDimensionalUnflattenLinks (literalSU3TwoSliceAssemble s)) β

theorem literalSU3TwoSliceWilsonAction_measurable
    {L : ℕ} [Fact (1 < L)] (β : ℝ) :
    Measurable (literalSU3TwoSliceWilsonAction (L := L) β) := by
  fun_prop

theorem literalSU3TwoSliceWilsonAction_bounds
    {L : ℕ} [Fact (1 < L)] (β : ℝ) (hβ : 0 ≤ β)
    (s : LiteralSU3TwoSliceCarrier L) :
    0 ≤ literalSU3TwoSliceWilsonAction (L := L) β s ∧
    literalSU3TwoSliceWilsonAction (L := L) β s ≤
      2 * β * ((fourDimensionalPlaquetteSet L).card : ℝ) := by
  exact four_dimensional_class_action_bounds L su3ClassCost
    su3_class_cost_bounds
    (fourDimensionalUnflattenLinks (literalSU3TwoSliceAssemble s)) β hβ

theorem literalSU3TwoSliceWilsonAction_upperBound
    {L : ℕ} [Fact (1 < L)] (β : ℝ) (hβ : 0 ≤ β)
    (s : LiteralSU3TwoSliceCarrier L) :
    literalSU3TwoSliceWilsonAction (L := L) β s ≤
      2 * β * ((fourDimensionalPlaquetteSet L).card : ℝ) := by
  exact (literalSU3TwoSliceWilsonAction_bounds (L := L) β hβ s).2

/-!
The existing whole-link reflection is transported through the adjacent
coordinate equivalence.  This is the same-object reflection on the four-sector
carrier.  It is deliberately kept as a whole-carrier map: the coordinate
classifier does not by itself assert a fibrewise endpoint factorisation.
-/

noncomputable def literalSU3TwoSliceReflection
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] :
    LiteralSU3TwoSliceCarrier (2 * M) → LiteralSU3TwoSliceCarrier (2 * M) :=
  fun s =>
    (literalAdjacentSliceFieldEquiv (2 * M)).symm
      (fourDimensionalFlatEvenTimeReflectLinks
        (literalAdjacentSliceFieldEquiv (2 * M) s))

theorem literalSU3TwoSliceReflection_involutive
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)]
    (s : LiteralSU3TwoSliceCarrier (2 * M)) :
    literalSU3TwoSliceReflection M
        (literalSU3TwoSliceReflection M s) = s := by
  unfold literalSU3TwoSliceReflection
  rw [MeasurableEquiv.apply_symm_apply]
  have hR :
      fourDimensionalFlatEvenTimeReflectLinks
        (fourDimensionalFlatEvenTimeReflectLinks
          (literalAdjacentSliceFieldEquiv (2 * M) s)) =
        literalAdjacentSliceFieldEquiv (2 * M) s := by
    funext p
    simp [fourDimensionalFlatEvenTimeReflectLinks,
      fourDimensionalFlatTemporalInvert,
      fourDimensionalFlatReflectReindex,
      four_dimensional_even_time_reflect_link_index_involutive]
  rw [hR]
  exact (literalAdjacentSliceFieldEquiv (2 * M)).symm_apply_apply s

theorem literalSU3TwoSliceReflection_assembles
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)]
    (s : LiteralSU3TwoSliceCarrier (2 * M)) :
    fourDimensionalUnflattenLinks
        (literalSU3TwoSliceAssemble (L := 2 * M)
          (literalSU3TwoSliceReflection M s)) =
      fourDimensionalEvenTimeReflectLinks
        (fourDimensionalUnflattenLinks
          (literalSU3TwoSliceAssemble (L := 2 * M) s)) := by
  unfold literalSU3TwoSliceAssemble literalSU3TwoSliceReflection
  rw [MeasurableEquiv.apply_symm_apply]
  exact four_dimensional_flat_reflection_same_object
    (fourDimensionalUnflattenLinks (literalAdjacentSliceFieldEquiv (2 * M) s))

theorem literalSU3TwoSliceWilsonAction_reflection
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ)
    (s : LiteralSU3TwoSliceCarrier (2 * M)) :
    literalSU3TwoSliceWilsonAction (L := 2 * M) β
        (literalSU3TwoSliceReflection M s) =
      literalSU3TwoSliceWilsonAction (L := 2 * M) β s := by
  have hw := su3_wilson_weight_timeReflect_invariant
    M β (literalAdjacentSliceFieldEquiv (2 * M) s)
  have he :
      Real.exp (-(literalSU3TwoSliceWilsonAction (L := 2 * M) β
        (literalSU3TwoSliceReflection M s))) =
      Real.exp (-(literalSU3TwoSliceWilsonAction (L := 2 * M) β s)) := by
    simpa [literalSU3TwoSliceWilsonAction,
      literalSU3TwoSliceAssemble,
      literalSU3TwoSliceReflection] using hw
  linarith [Real.exp_injective he]

noncomputable def rectangularPartitionFunction
    {Slice0 Slice1 Interior Exterior : Type*}
    [MeasurableSpace Slice0] [MeasurableSpace Slice1]
    [MeasurableSpace Interior] [MeasurableSpace Exterior]
    (D : RectangularHaarAdjacentSlabKernelData Slice0 Slice1 Interior Exterior) : ℝ :=
  ∫ u₀, ∫ u₁, D.kernel u₀ u₁ ∂D.slice1Measure ∂D.slice0Measure

noncomputable def rectangularSliceMarginal
    {Slice0 Slice1 Interior Exterior : Type*}
    [MeasurableSpace Slice0] [MeasurableSpace Slice1]
    [MeasurableSpace Interior] [MeasurableSpace Exterior]
    (D : RectangularHaarAdjacentSlabKernelData Slice0 Slice1 Interior Exterior)
    (u₀ : Slice0) : ℝ :=
  (∫ u₁, D.kernel u₀ u₁ ∂D.slice1Measure) /
    rectangularPartitionFunction D

end RequestProject.YangMills
