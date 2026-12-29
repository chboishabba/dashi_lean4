import Mathlib

/-!
# Haar-integrated adjacent-slab kernel boundary

The kernel bounds and symmetry are proved for an explicit compact-measure
slab datum.  The datum is parameterised by the literal SU(3) slice/interior
carriers when instantiated; no surrogate finite carrier is substituted here.
The remaining source-native task is to construct the slab datum from the
periodic Wilson link decomposition.
-/

namespace RequestProject.YangMills

open MeasureTheory

structure HaarAdjacentSlabKernelData
    (Slice Interior : Type*)
    [MeasurableSpace Slice] [MeasurableSpace Interior] where
  sliceMeasure : Measure Slice
  interiorMeasure : Measure Interior
  interiorProbability : IsProbabilityMeasure interiorMeasure

  slabAction : Slice → Interior → Slice → ℝ
  slabActionMeasurable :
    Measurable (fun p : Slice × Interior × Slice =>
      slabAction p.1 p.2.1 p.2.2)

  slabActionNonnegative :
    ∀ u₀ uᵢ u₁, 0 ≤ slabAction u₀ uᵢ u₁

  slabActionUpperBound :
    ∀ u₀ uᵢ u₁, slabAction u₀ uᵢ u₁ ≤ 1

  interiorSwap : Interior → Interior
  interiorSwapMeasurable : Measurable interiorSwap
  interiorSwapMeasurePreserving :
    MeasurePreserving interiorSwap interiorMeasure interiorMeasure

  sliceSwapAction :
    ∀ u₀ uᵢ u₁,
      slabAction u₀ uᵢ u₁ =
        slabAction u₁ (interiorSwap uᵢ) u₀

  slabActionIntegrable :
    ∀ u₀ u₁,
      Integrable
        (fun uᵢ => Real.exp (-(slabAction u₀ uᵢ u₁)))
        interiorMeasure

namespace HaarAdjacentSlabKernelData

variable {Slice Interior : Type*}
  [MeasurableSpace Slice] [MeasurableSpace Interior]
  (D : HaarAdjacentSlabKernelData Slice Interior)

noncomputable def kernel (u₀ u₁ : Slice) : ℝ :=
  ∫ uᵢ, Real.exp (-(D.slabAction u₀ uᵢ u₁)) ∂D.interiorMeasure

theorem kernel_nonnegative (u₀ u₁ : Slice) :
    0 ≤ D.kernel u₀ u₁ := by
  apply integral_nonneg
  intro uᵢ
  exact Real.exp_pos _ |>.le

theorem kernel_le_one (u₀ u₁ : Slice) :
    D.kernel u₀ u₁ ≤ 1 := by
  calc
    D.kernel u₀ u₁
        ≤ ∫ _ : Interior, (1 : ℝ) ∂D.interiorMeasure := by
          apply integral_mono_ae
          · exact (D.slabActionIntegrable u₀ u₁).norm
          · exact integrable_const
          · filter_upwards with uᵢ
            exact Real.exp_le_one_iff.mpr
              (by linarith [D.slabActionNonnegative u₀ uᵢ u₁])
    _ = 1 := by simp

theorem kernel_lower_bound (u₀ u₁ : Slice) :
    Real.exp (-1) ≤ D.kernel u₀ u₁ := by
  calc
    ∫ _ : Interior, Real.exp (-1) ∂D.interiorMeasure
        ≤ D.kernel u₀ u₁ := by
          apply integral_mono_ae
          · exact integrable_const
          · exact (D.slabActionIntegrable u₀ u₁).norm
          · filter_upwards with uᵢ
            exact Real.exp_le_exp.mpr
              (by linarith [D.slabActionUpperBound u₀ uᵢ u₁])
    _ = Real.exp (-1) := by simp

theorem kernel_strictly_positive (u₀ u₁ : Slice) :
    0 < D.kernel u₀ u₁ := by
  exact lt_of_lt_of_le (Real.exp_pos _) (D.kernel_lower_bound u₀ u₁)

theorem kernel_slice_swap (u₀ u₁ : Slice) :
    D.kernel u₀ u₁ = D.kernel u₁ u₀ := by
  unfold kernel
  let e := D.interiorSwap
  have h :
      (fun uᵢ => Real.exp (-(D.slabAction u₀ uᵢ u₁))) =
      (fun uᵢ => Real.exp (-(D.slabAction u₁ (e uᵢ) u₀))) := by
    funext uᵢ
    rw [D.sliceSwapAction]
  rw [h]
  symm
  exact (D.interiorSwapMeasurePreserving.integral_comp_emb
    (D.slabActionIntegrable u₁ u₀).aestronglyMeasurable).symm

end HaarAdjacentSlabKernelData

end RequestProject.YangMills
