import Mathlib
import YangMills.LiteralSU3SlabKernel
import YangMills.LiteralSU3WilsonOSRP

/-!
# Literal SU(3) slab carrier weld

The carrier and measure here are the existing three-sector decomposition of the
literal periodic SU(3) link field.  The assembly map is the exact measurable
reindexing already used by the Wilson OS proof, and the action is the literal
Wilson class action evaluated after assembly.

This module does not identify the sector split with an adjacent-slice Markov
kernel.  That identification requires a separate coordinate-level
disintegration theorem and is retained as an explicit source boundary.
-/

namespace RequestProject.YangMills

open MeasureTheory

variable {n : ℕ} [NeZero n]

abbrev LiteralSU3SlabFields := SU3LinkSectorFields n

noncomputable def literalSU3SlabHaar :
    Measure (LiteralSU3SlabFields (n := n)) :=
  su3LinkSectorHaar n

noncomputable def literalSU3SlabAssemble :
    LiteralSU3SlabFields (n := n) →
      (FourDimensionalLinkIndex (2 * n) → SU3Matrix) :=
  su3LiteralSectorAssemble n

theorem literalSU3SlabAssemble_measurable :
    Measurable (literalSU3SlabAssemble (n := n)) :=
  su3_literal_sector_assemble_measurable n

theorem literalSU3SlabHaar_maps_to_flat_product :
    Measure.map (literalSU3SlabAssemble (n := n))
        (literalSU3SlabHaar (n := n)) =
      ((fourDimensionalFlatProductLinkHaar SU3Matrix (2 * n) :
        ProbabilityMeasure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) :
        Measure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) := by
  exact su3_link_sector_haar_split n

noncomputable def literalSU3SlabAssembleCurried :
    LiteralSU3SlabFields (n := n) →
      FourDimensionalGroupLinks SU3Matrix (2 * n) :=
  fun fields =>
    fourDimensionalUnflattenLinks (literalSU3SlabAssemble (n := n) fields)

theorem literalSU3SlabAssembleCurried_measurable :
    Measurable (literalSU3SlabAssembleCurried (n := n)) := by
  fun_prop

noncomputable def literalSU3WilsonSlabAction (β : ℝ)
    (fields : LiteralSU3SlabFields (n := n)) : ℝ :=
  fourDimensionalClassAction (2 * n) su3ClassCost
    (literalSU3SlabAssembleCurried (n := n) fields) β

theorem literalSU3WilsonSlabAction_measurable (β : ℝ) :
    Measurable (literalSU3WilsonSlabAction (n := n) β) := by
  exact (su3_four_dimensional_class_action_measurable (2 * n) β).comp
    (literalSU3SlabAssembleCurried_measurable (n := n))

theorem literalSU3WilsonSlabAction_bounds
    (β : ℝ) (hβ : 0 ≤ β)
    (fields : LiteralSU3SlabFields (n := n)) :
    0 ≤ literalSU3WilsonSlabAction (n := n) β fields ∧
    literalSU3WilsonSlabAction (n := n) β fields ≤
      2 * β * ((fourDimensionalPlaquetteSet (2 * n)).card : ℝ) := by
  exact four_dimensional_class_action_bounds
    (2 * n) su3ClassCost su3_class_cost_bounds
    (literalSU3SlabAssemble (n := n) fields) β hβ

theorem literalSU3WilsonSlabWeight_bounds
    (β : ℝ) (hβ : 0 ≤ β)
    (fields : LiteralSU3SlabFields (n := n)) :
    0 < Real.exp (-(literalSU3WilsonSlabAction (n := n) β fields)) ∧
    Real.exp (-(literalSU3WilsonSlabAction (n := n) β fields)) ≤ 1 := by
  have h := literalSU3WilsonSlabAction_bounds (n := n) β hβ fields
  constructor
  · exact Real.exp_pos _
  · exact Real.exp_le_one_iff.mpr (by linarith [h.1])

/-- The source-native coordinate bridge still required for a Markov kernel. -/
structure LiteralSU3AdjacentSlabSource where
  Slice : Type*
  Interior : Type*
  [sliceMeasurableSpace : MeasurableSpace Slice]
  [interiorMeasurableSpace : MeasurableSpace Interior]
  sliceMeasure : Measure Slice
  interiorMeasure : Measure Interior
  interiorProbability : IsProbabilityMeasure interiorMeasure
  decode :
    Slice → Interior → Slice → LiteralSU3SlabFields (n := n)
  decodeMeasurable :
    Measurable (fun p : Slice × Interior × Slice =>
      decode p.1 p.2.1 p.2.2)
  interiorSwap : Interior → Interior
  interiorSwapMeasurable : Measurable interiorSwap
  interiorSwapMeasurePreserving :
    MeasurePreserving interiorSwap interiorMeasure interiorMeasure
  decodeInteriorSwap :
    ∀ u₀ uᵢ u₁,
      decode u₀ uᵢ u₁ = decode u₁ (interiorSwap uᵢ) u₀
  actionIntegrable :
    ∀ β u₀ u₁,
      Integrable
        (fun uᵢ =>
          Real.exp (-(literalSU3WilsonSlabAction (n := n) β
            (decode u₀ uᵢ u₁))))
        interiorMeasure

/--
Once the actual adjacent-slice decode and its Haar-preserving interior
involution are supplied, this constructor produces the abstract kernel datum
without changing the Wilson carrier or action.
-/
noncomputable def literalSU3KernelData
    (S : LiteralSU3AdjacentSlabSource (n := n))
    (β : ℝ) (hβ : 0 ≤ β)
    (hUpper :
      ∀ u₀ uᵢ u₁,
        literalSU3WilsonSlabAction (n := n) β
          (S.decode u₀ uᵢ u₁) ≤ 1) :
    HaarAdjacentSlabKernelData S.Slice S.Interior where
  sliceMeasure := S.sliceMeasure
  interiorMeasure := S.interiorMeasure
  interiorProbability := S.interiorProbability
  slabAction := fun u₀ uᵢ u₁ =>
    literalSU3WilsonSlabAction (n := n) β (S.decode u₀ uᵢ u₁)
  slabActionMeasurable := by
    exact (literalSU3WilsonSlabAction_measurable (n := n) β).comp
      S.decodeMeasurable
  slabActionNonnegative := by
    intro u₀ uᵢ u₁
    exact (literalSU3WilsonSlabAction_bounds (n := n) β hβ
      (S.decode u₀ uᵢ u₁)).1
  slabActionUpperBound := hUpper
  interiorSwap := S.interiorSwap
  interiorSwapMeasurable := S.interiorSwapMeasurable
  interiorSwapMeasurePreserving := S.interiorSwapMeasurePreserving
  sliceSwapAction := by
    intro u₀ uᵢ u₁
    rw [S.decodeInteriorSwap]
  slabActionIntegrable := by
    intro u₀ u₁
    simpa using S.actionIntegrable β u₀ u₁

theorem literalSU3WilsonSlabAction_eq_of_reflection
    {swap : LiteralSU3SlabFields (n := n) → LiteralSU3SlabFields (n := n)}
    (β : ℝ)
    (hreflect : ∀ s,
      literalSU3SlabAssembleCurried (n := n) (swap s) =
        fourDimensionalEvenTimeReflectLinks
          (literalSU3SlabAssembleCurried (n := n) s))
    (s : LiteralSU3SlabFields (n := n)) :
    literalSU3WilsonSlabAction (n := n) β (swap s) =
      literalSU3WilsonSlabAction (n := n) β s := by
  have hw := su3_wilson_weight_timeReflect_invariant
    n β (literalSU3SlabAssemble (n := n) s)
  have hw' :
      Real.exp (-(literalSU3WilsonSlabAction (n := n) β (swap s))) =
        Real.exp (-(literalSU3WilsonSlabAction (n := n) β s)) := by
    simpa [literalSU3WilsonSlabAction, hreflect s] using hw
  have he := Real.exp_injective hw'
  linarith

end RequestProject.YangMills
