import Mathlib
import YangMills.LiteralSU3TwoSliceDisintegration

namespace RequestProject.YangMills

open MeasureTheory

abbrev LiteralRectSlice0 (M : ℕ) := AdjacentSlice0Index (2 * M)
abbrev LiteralRectSlice1 (M : ℕ) := AdjacentSlice1Index (2 * M)
abbrev LiteralRectInterior (M : ℕ) := AdjacentInteriorIndex (2 * M)
abbrev LiteralRectExterior (M : ℕ) := AdjacentExteriorIndex (2 * M)

abbrev LiteralRectField0 (M : ℕ) := LiteralRectSlice0 M → SU3Matrix
abbrev LiteralRectField1 (M : ℕ) := LiteralRectSlice1 M → SU3Matrix
abbrev LiteralRectFieldI (M : ℕ) := LiteralRectInterior M → SU3Matrix
abbrev LiteralRectFieldE (M : ℕ) := LiteralRectExterior M → SU3Matrix

noncomputable def literalRectHaar : Measure SU3Matrix :=
  ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
    Measure SU3Matrix)

noncomputable def literalRectPiHaar {I : Type*} [MeasurableSpace I]
    (μ : Measure SU3Matrix) : Measure (I → SU3Matrix) :=
  Measure.pi (fun _ : I => μ)

axiom literalRectSliceEquiv (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectField0 M ≃ LiteralRectField1 M

axiom literalRectSliceEquivMeasurePreserving (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] :
    MeasurePreserving (literalRectSliceEquiv M)
      (literalRectPiHaar literalRectHaar)
      (literalRectPiHaar literalRectHaar)

axiom literalRectSwap0 (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectField0 M → LiteralRectField1 M

axiom literalRectSwap1 (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectField1 M → LiteralRectField0 M

axiom literalRectSwapInterior (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectFieldI M → LiteralRectFieldI M

axiom literalRectSwapExterior (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectFieldE M → LiteralRectFieldE M

axiom literalRectInteriorMeasurePreserving (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] :
    MeasurePreserving (literalRectSwapInterior M)
      (literalRectPiHaar literalRectHaar)
      (literalRectPiHaar literalRectHaar)

axiom literalRectExteriorMeasurePreserving (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] :
    MeasurePreserving (literalRectSwapExterior M)
      (literalRectPiHaar literalRectHaar)
      (literalRectPiHaar literalRectHaar)

axiom literalRectFiberMeasurePreserving (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] :
    MeasurePreserving
      (fun p : LiteralRectFieldI M × LiteralRectFieldE M =>
        (literalRectSwapInterior M p.1, literalRectSwapExterior M p.2))
      ((literalRectPiHaar literalRectHaar).prod
        (literalRectPiHaar literalRectHaar))
      ((literalRectPiHaar literalRectHaar).prod
        (literalRectPiHaar literalRectHaar))

axiom literalRectReflectionFiberDecomposition
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)]
    (u₀ : LiteralRectField0 M) (u₁ : LiteralRectField1 M)
    (i : LiteralRectFieldI M) (e : LiteralRectFieldE M) :
    literalSU3TwoSliceReflection M (u₀, (u₁, (i, e))) =
      (literalRectSwap1 M u₁,
        (literalRectSwap0 M u₀,
          (literalRectSwapInterior M i, literalRectSwapExterior M e)))

axiom literalRectActionSwap
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ)
    (u₀ : LiteralRectField0 M) (u₁ : LiteralRectField1 M)
    (i : LiteralRectFieldI M) (e : LiteralRectFieldE M) :
    literalSU3TwoSliceWilsonAction (L := 2 * M) β
      (u₀, (u₁, (i, e))) =
    literalSU3TwoSliceWilsonAction (L := 2 * M) β
      (literalRectSwap1 M u₁,
        (literalRectSwap0 M u₀,
          (literalRectSwapInterior M i, literalRectSwapExterior M e)))

axiom literalRectActionIntegrable
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ)
    (hβ : 0 ≤ β) (u₀ : LiteralRectField0 M) (u₁ : LiteralRectField1 M) :
    Integrable
      (fun p : LiteralRectFieldI M × LiteralRectFieldE M =>
        Real.exp (-(literalSU3TwoSliceWilsonAction (L := 2 * M) β
          (u₀, (u₁, (p.1, p.2))))))
      ((literalRectPiHaar literalRectHaar).prod
        (literalRectPiHaar literalRectHaar))

noncomputable def literalRectangularSlabKernel
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β) :
    RectangularHaarAdjacentSlabKernelData
      (LiteralRectField0 M) (LiteralRectField1 M)
      (LiteralRectFieldI M) (LiteralRectFieldE M) where
  slice0Measure := literalRectPiHaar literalRectHaar
  slice1Measure := literalRectPiHaar literalRectHaar
  interiorMeasure := literalRectPiHaar literalRectHaar
  exteriorMeasure := literalRectPiHaar literalRectHaar
  slice0Probability := by infer_instance
  slice1Probability := by infer_instance
  interiorProbability := by infer_instance
  exteriorProbability := by infer_instance
  sliceEquiv := literalRectSliceEquiv M
  sliceEquivMeasurePreserving := literalRectSliceEquivMeasurePreserving M
  action := fun u₀ u₁ i e =>
    literalSU3TwoSliceWilsonAction (L := 2 * M) β (u₀, (u₁, (i, e)))
  actionMeasurable := by
    simpa [literalSU3TwoSliceWilsonAction] using
      (literalSU3TwoSliceWilsonAction_measurable
        (L := 2 * M) β)
  actionNonnegative := by
    intro u₀ u₁ i e
    exact (literalSU3TwoSliceWilsonAction_bounds
      (L := 2 * M) β hβ (u₀, (u₁, (i, e)))).1
  actionBound := 2 * β * ((fourDimensionalPlaquetteSet (2 * M)).card : ℝ)
  actionBoundNonnegative := by
    positivity
  actionUpperBound := by
    intro u₀ u₁ i e
    exact (literalSU3TwoSliceWilsonAction_bounds
      (L := 2 * M) β hβ (u₀, (u₁, (i, e)))).2
  swap0 := literalRectSwap0 M
  swap1 := literalRectSwap1 M
  swapInterior := literalRectSwapInterior M
  swapExterior := literalRectSwapExterior M
  fiberMeasurePreserving := literalRectFiberMeasurePreserving M
  actionSwap := by
    intro u₀ u₁ i e
    exact literalRectActionSwap M β u₀ u₁ i e
  actionIntegrable := by
    intro u₀ u₁
    exact literalRectActionIntegrable M β hβ u₀ u₁

end RequestProject.YangMills
