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

noncomputable def literalSU3SectorMeasurableEquiv :
    LiteralSU3SlabFields (n := n) ≃ᵐ
      (FourDimensionalLinkIndex (2 * n) → SU3Matrix) := by
  let P := SU2PositiveInteriorLinkIndex n
  let B := SU2BoundaryTemporalLinkIndex n
  let N := SU2NegativeInteriorLinkIndex n
  let μinner :
      (B → SU3Matrix) × (N → SU3Matrix) ≃ᵐ
        ((B ⊕ N) → SU3Matrix) :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : B ⊕ N => SU3Matrix)).symm
  let μouter :
      (P → SU3Matrix) × ((B ⊕ N) → SU3Matrix) ≃ᵐ
        ((P ⊕ (B ⊕ N)) → SU3Matrix) :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : P ⊕ (B ⊕ N) => SU3Matrix)).symm
  let μreindex :
      ((P ⊕ (B ⊕ N)) → SU3Matrix) ≃ᵐ
        (FourDimensionalLinkIndex (2 * n) → SU3Matrix) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : FourDimensionalLinkIndex (2 * n) => SU3Matrix)
      (su2LinkSectorSumEquiv n)
  let μmiddle :
      (P → SU3Matrix) × ((B → SU3Matrix) × (N → SU3Matrix)) ≃ᵐ
        (P → SU3Matrix) × ((B ⊕ N) → SU3Matrix) where
    toEquiv := Equiv.prodCongr (Equiv.refl _) μinner.toEquiv
    measurable_toFun := by
      fun_prop
    measurable_invFun := by
      fun_prop
  exact μmiddle.trans (μouter.trans μreindex)

theorem literalSU3SectorMeasurableEquiv_apply (s : LiteralSU3SlabFields (n := n)) :
    literalSU3SectorMeasurableEquiv (n := n) s =
      literalSU3SlabAssemble (n := n) s := by
  rfl

noncomputable def literalSU3SectorReflectionSwap :
    LiteralSU3SlabFields (n := n) → LiteralSU3SlabFields (n := n) :=
  fun s =>
    (literalSU3SectorMeasurableEquiv (n := n)).symm
      (fourDimensionalFlatEvenTimeReflectLinks
        (literalSU3SectorMeasurableEquiv (n := n) s))

theorem literalSU3SectorReflectionSwap_involutive
    (s : LiteralSU3SlabFields (n := n)) :
    literalSU3SectorReflectionSwap (n := n)
        (literalSU3SectorReflectionSwap (n := n) s) = s := by
  unfold literalSU3SectorReflectionSwap
  rw [MeasurableEquiv.apply_symm_apply]
  have hR :
      fourDimensionalFlatEvenTimeReflectLinks
        (fourDimensionalFlatEvenTimeReflectLinks
          (literalSU3SectorMeasurableEquiv (n := n) s)) =
        literalSU3SectorMeasurableEquiv (n := n) s := by
    funext p
    simp [fourDimensionalFlatEvenTimeReflectLinks,
      fourDimensionalFlatTemporalInvert,
      fourDimensionalFlatReflectReindex,
      four_dimensional_even_time_reflect_link_index_involutive]
  rw [hR]
  exact (literalSU3SectorMeasurableEquiv (n := n)).symm_apply_apply s

theorem literalSU3SectorReflectionSwap_assembles
    (s : LiteralSU3SlabFields (n := n)) :
    literalSU3SlabAssembleCurried (n := n)
        (literalSU3SectorReflectionSwap (n := n) s) =
      fourDimensionalEvenTimeReflectLinks
        (literalSU3SlabAssembleCurried (n := n) s) := by
  unfold literalSU3SlabAssembleCurried literalSU3SectorReflectionSwap
  rw [MeasurableEquiv.apply_symm_apply]
  exact four_dimensional_flat_reflection_same_object
    (fourDimensionalUnflattenLinks
      (literalSU3SectorMeasurableEquiv (n := n) s))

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

theorem literalSU3SectorReflectionSwap_measurePreserving :
    MeasurePreserving
      (literalSU3SectorReflectionSwap (n := n))
      (literalSU3SlabHaar (n := n))
      (literalSU3SlabHaar (n := n)) := by
  let E := literalSU3SectorMeasurableEquiv (n := n)
  let μ : Measure (LiteralSU3SlabFields (n := n)) :=
    literalSU3SlabHaar (n := n)
  let ν : Measure (FourDimensionalLinkIndex (2 * n) → SU3Matrix) :=
    ((fourDimensionalFlatProductLinkHaar SU3Matrix (2 * n) :
      ProbabilityMeasure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) :
      Measure (FourDimensionalLinkIndex (2 * n) → SU3Matrix))
  have hE : Measure.map E μ = ν := by
    simpa [E, μ, ν, literalSU3SectorMeasurableEquiv_apply] using
      (su3_link_sector_haar_split n)
  have hEinv : Measure.map E.symm ν = μ := by
    have h := congrArg (Measure.map E.symm) hE
    rw [Measure.map_map] at h
    · simpa [μ, E] using h
    · exact E.symm.measurable.aemeasurable
    · exact E.measurable.aemeasurable
  have hR :
      Measure.map (@fourDimensionalFlatEvenTimeReflectLinks SU3Matrix _ n) ν = ν :=
    four_dimensional_flat_product_haar_reflection_invariant SU3Matrix n
  refine ⟨?_, ?_⟩
  · unfold literalSU3SectorReflectionSwap
    exact (E.symm.measurable.comp
      ((by fun_prop : Measurable
        (@fourDimensionalFlatEvenTimeReflectLinks SU3Matrix _ n)).comp E.measurable))
  · unfold literalSU3SectorReflectionSwap
    rw [show (fun s => E.symm
      (fourDimensionalFlatEvenTimeReflectLinks (E s))) =
      E.symm ∘ (@fourDimensionalFlatEvenTimeReflectLinks SU3Matrix _ n) ∘ E by
        funext s; rfl]
    rw [Measure.map_map]
    · rw [Measure.map_map]
      · rw [hE, hR, hEinv]
      · exact E.measurable.aemeasurable
      · exact (by fun_prop : Measurable
          (@fourDimensionalFlatEvenTimeReflectLinks SU3Matrix _ n)).aemeasurable
    · exact E.symm.measurable.aemeasurable
    · exact E.measurable.aemeasurable

theorem literalSU3SectorReflectionSwap_action
    (β : ℝ) (s : LiteralSU3SlabFields (n := n)) :
    literalSU3WilsonSlabAction (n := n) β
        (literalSU3SectorReflectionSwap (n := n) s) =
      literalSU3WilsonSlabAction (n := n) β s :=
  literalSU3WilsonSlabAction_eq_of_reflection
    β (literalSU3SectorReflectionSwap_assembles (n := n)) s

end RequestProject.YangMills
