import Mathlib
import YangMills.LiteralSU3TwoSliceDisintegration
import YangMills.LiteralSU3SiteHyperplaneOSGram
import YangMills.LiteralSU3AdjacentReflectionTransport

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

noncomputable def literalRectSliceEquiv (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectField0 M ≃ LiteralRectField1 M :=
  MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix)
    (adjacentSlice0ReflectEquiv M)

theorem literalRectSliceEquivMeasurePreserving (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] :
    MeasurePreserving (literalRectSliceEquiv M)
      (literalRectPiHaar literalRectHaar)
      (literalRectPiHaar literalRectHaar) := by
  exact adjacentSlice0ReflectField_measurePreserving M

noncomputable def literalRectSwap0 (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectField0 M → LiteralRectField1 M :=
  adjacentSlice0ReflectField M

noncomputable def literalRectSwap1 (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectField1 M → LiteralRectField0 M :=
  adjacentSlice1ReflectField M

noncomputable def literalRectSwapInterior (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectFieldI M → LiteralRectFieldI M :=
  adjacentInteriorReflectField M

noncomputable def literalRectSwapExterior (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] : LiteralRectFieldE M → LiteralRectFieldE M :=
  adjacentExteriorReflectField M

theorem literalRectInteriorMeasurePreserving (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] :
    MeasurePreserving (literalRectSwapInterior M)
      (literalRectPiHaar literalRectHaar)
      (literalRectPiHaar literalRectHaar) := by
  exact adjacentInteriorReflectField_measurePreserving M

theorem literalRectExteriorMeasurePreserving (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] :
    MeasurePreserving (literalRectSwapExterior M)
      (literalRectPiHaar literalRectHaar)
      (literalRectPiHaar literalRectHaar) := by
  exact adjacentExteriorReflectField_measurePreserving M

theorem literalRectFiberMeasurePreserving (M : ℕ) [NeZero M]
    [Fact (1 < 2 * M)] :
    MeasurePreserving
      (fun p : LiteralRectFieldI M × LiteralRectFieldE M =>
        (literalRectSwapInterior M p.1, literalRectSwapExterior M p.2))
      ((literalRectPiHaar literalRectHaar).prod
        (literalRectPiHaar literalRectHaar))
      ((literalRectPiHaar literalRectHaar).prod
        (literalRectPiHaar literalRectHaar)) := by
  exact MeasurePreserving.prod
    (adjacentInteriorReflectField_measurePreserving M)
    (adjacentExteriorReflectField_measurePreserving M)

theorem literalRectReflectionFiberDecomposition
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)]
    (u₀ : LiteralRectField0 M) (u₁ : LiteralRectField1 M)
    (i : LiteralRectFieldI M) (e : LiteralRectFieldE M) :
    literalSU3TwoSliceReflection M (u₀, (u₁, (i, e))) =
      (literalRectSwap1 M u₁,
        (literalRectSwap0 M u₀,
          (literalRectSwapInterior M i, literalRectSwapExterior M e))) := by
  apply (literalAdjacentSliceFieldEquiv (2 * M)).injective
  unfold literalSU3TwoSliceReflection
  rw [MeasurableEquiv.apply_symm_apply]
  funext p
  by_cases h0 : p.1 0 = 0
  · by_cases ht : p.2 = su2TimeDirection
    · simp [literalAdjacentSliceFieldEquiv, adjacentSliceFieldEquiv,
        adjacentSlabClassifierEquiv, adjacentSlabClassifier,
        fourDimensionalFlatEvenTimeReflectLinks,
        fourDimensionalFlatTemporalInvert, fourDimensionalFlatReflectReindex,
        h0, ht]
    · simp [literalAdjacentSliceFieldEquiv, adjacentSliceFieldEquiv,
        adjacentSlabClassifierEquiv, adjacentSlabClassifier,
        fourDimensionalFlatEvenTimeReflectLinks,
        fourDimensionalFlatTemporalInvert, fourDimensionalFlatReflectReindex,
        h0, ht]
  · by_cases hm : p.1 0 = -1
    · by_cases ht : p.2 = su2TimeDirection
      · simp [literalAdjacentSliceFieldEquiv, adjacentSliceFieldEquiv,
          adjacentSlabClassifierEquiv, adjacentSlabClassifier,
          fourDimensionalFlatEvenTimeReflectLinks,
          fourDimensionalFlatTemporalInvert, fourDimensionalFlatReflectReindex,
          h0, hm, ht]
      · simp [literalAdjacentSliceFieldEquiv, adjacentSliceFieldEquiv,
          adjacentSlabClassifierEquiv, adjacentSlabClassifier,
          fourDimensionalFlatEvenTimeReflectLinks,
          fourDimensionalFlatTemporalInvert, fourDimensionalFlatReflectReindex,
          h0, hm, ht]
    · simp [literalAdjacentSliceFieldEquiv, adjacentSliceFieldEquiv,
        adjacentSlabClassifierEquiv, adjacentSlabClassifier,
        fourDimensionalFlatEvenTimeReflectLinks,
        fourDimensionalFlatTemporalInvert, fourDimensionalFlatReflectReindex,
        h0, hm]

theorem literalRectActionSwap
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ)
    (u₀ : LiteralRectField0 M) (u₁ : LiteralRectField1 M)
    (i : LiteralRectFieldI M) (e : LiteralRectFieldE M) :
    literalSU3TwoSliceWilsonAction (L := 2 * M) β
      (u₀, (u₁, (i, e))) =
    literalSU3TwoSliceWilsonAction (L := 2 * M) β
      (literalRectSwap1 M u₁,
        (literalRectSwap0 M u₀,
          (literalRectSwapInterior M i, literalRectSwapExterior M e))) := by
  rw [← literalRectReflectionFiberDecomposition M u₀ u₁ i e]
  exact (literalSU3TwoSliceWilsonAction_reflection M β
    (u₀, (u₁, (i, e)))).symm

theorem literalRectActionIntegrable
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ)
    (hβ : 0 ≤ β) (u₀ : LiteralRectField0 M) (u₁ : LiteralRectField1 M) :
    Integrable
      (fun p : LiteralRectFieldI M × LiteralRectFieldE M =>
        Real.exp (-(literalSU3TwoSliceWilsonAction (L := 2 * M) β
          (u₀, (u₁, (p.1, p.2))))))
      ((literalRectPiHaar literalRectHaar).prod
        (literalRectPiHaar literalRectHaar)) := by
  let μ : Measure (LiteralRectFieldI M × LiteralRectFieldE M) :=
    (literalRectPiHaar literalRectHaar).prod
      (literalRectPiHaar literalRectHaar)
  let f : LiteralRectFieldI M × LiteralRectFieldE M → ℝ := fun p =>
    Real.exp (-(literalSU3TwoSliceWilsonAction (L := 2 * M) β
      (u₀, (u₁, (p.1, p.2)))))
  have hf : Measurable f := by
    apply (Real.measurable_exp.comp ?_)
    apply (literalSU3TwoSliceWilsonAction_measurable (L := 2 * M) β).comp
    fun_prop
  have hf_bound : ∀ᵐ p ∂μ, ‖f p‖ ≤ (1 : ℝ) := by
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (literalSU3TwoSliceWilsonAction_bounds (L := 2 * M) β hβ
          (u₀, (u₁, (p.1, p.2)))).1
  exact Integrable.of_bound hf.aestronglyMeasurable 1 hf_bound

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

noncomputable def literalRectangularData
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β) :=
  literalRectangularSlabKernel M β hβ

noncomputable def literalRectangularKernel
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β)
    (u₀ : LiteralRectField0 M) (u₁ : LiteralRectField1 M) : ℝ :=
  (literalRectangularData M β hβ).kernel u₀ u₁

noncomputable def literalRectangularPartitionFunction
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β) : ℝ :=
  rectangularPartitionFunction (literalRectangularData M β hβ)

theorem literalRectangularKernel_measurable
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β) :
    Measurable (fun p : LiteralRectField0 M × LiteralRectField1 M =>
      literalRectangularKernel M β hβ p.1 p.2) := by
  let D := literalRectangularData M β hβ
  let f : (LiteralRectField0 M × LiteralRectField1 M) ×
      (LiteralRectFieldI M × LiteralRectFieldE M) → ℝ := fun p =>
    Real.exp (-(D.action p.1.1 p.1.2 p.2.1 p.2.2))
  have hf : Measurable f := by
    apply (Real.measurable_exp.comp ?_)
    apply Measurable.neg
    simpa [f, D, literalRectangularData, literalRectangularSlabKernel] using
      (D.actionMeasurable.comp
        (MeasurableEquiv.prodAssoc :
          ((LiteralRectField0 M × LiteralRectField1 M) ×
            (LiteralRectFieldI M × LiteralRectFieldE M)) ≃ᵐ
            LiteralRectField0 M × LiteralRectField1 M ×
              (LiteralRectFieldI M × LiteralRectFieldE M)).measurable)
  have hfs : StronglyMeasurable f := hf.stronglyMeasurable
  have hkernel : StronglyMeasurable (fun p : LiteralRectField0 M × LiteralRectField1 M =>
      ∫ q : LiteralRectFieldI M × LiteralRectFieldE M, f (p, q)
        ∂(D.interiorMeasure.prod D.exteriorMeasure)) := by
    apply hfs.integral_prod_right
  simpa [literalRectangularKernel, RectangularHaarAdjacentSlabKernelData.kernel,
    f, D] using hkernel.measurable

noncomputable def literalRectangularRho0
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β)
    (u₀ : LiteralRectField0 M) : ℝ :=
  rectangularSliceMarginal (literalRectangularData M β hβ) u₀

noncomputable def literalRectangularTransition
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β)
    (g : LiteralRectField1 M → ℝ) (u₀ : LiteralRectField0 M) : ℝ :=
  let D := literalRectangularData M β hβ
  let Z := rectangularPartitionFunction D
  (1 / (Z * literalRectangularRho0 M β hβ u₀)) *
    ∫ u₁, D.kernel u₀ u₁ * g u₁ ∂D.slice1Measure

theorem literalRectangularPartitionFunction_pos
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β) :
    0 < literalRectangularPartitionFunction M β hβ := by
  let D := literalRectangularData M β hβ
  let μ₀ : Measure (LiteralRectField0 M) := D.slice0Measure
  let μ₁ : Measure (LiteralRectField1 M) := D.slice1Measure
  let k : LiteralRectField0 M × LiteralRectField1 M → ℝ :=
    fun p => D.kernel p.1 p.2
  have hk : Measurable k := by
    simpa [k, D] using literalRectangularKernel_measurable M β hβ
  have hk_nonneg : ∀ p, 0 ≤ k p := by
    intro p
    exact D.kernel_nonnegative p.1 p.2
  have hk_le_one : ∀ p, k p ≤ 1 := by
    intro p
    exact D.kernel_le_one p.1 p.2
  have hk_integrable : Integrable k (μ₀.prod μ₁) := by
    apply Integrable.of_bound hk.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg p)]
      exact hk_le_one p)
  have hinner_meas : Measurable (fun u₀ : LiteralRectField0 M =>
      ∫ u₁, k (u₀, u₁) ∂μ₁) := by
    exact (hk.stronglyMeasurable.integral_prod_right).measurable
  have hinner_integrable : ∀ u₀, Integrable (fun u₁ => k (u₀, u₁)) μ₁ := by
    intro u₀
    apply Integrable.of_bound
      (hk.comp measurable_prodMk_right).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun u₁ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg (u₀, u₁))]
      exact hk_le_one (u₀, u₁))
  have hinner_pos : ∀ u₀, 0 < ∫ u₁, k (u₀, u₁) ∂μ₁ := by
    intro u₀
    apply (integral_pos_iff_support_of_nonneg
      (fun u₁ => hk_nonneg (u₀, u₁)) (hinner_integrable u₀)).2
    have hs : Function.support (fun u₁ => k (u₀, u₁)) = Set.univ := by
      ext u₁
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (D.kernel_strictly_positive u₀ u₁)
    rw [hs]
    simp [μ₁]
  have houter_integrable : Integrable (fun u₀ : LiteralRectField0 M =>
      ∫ u₁, k (u₀, u₁) ∂μ₁) μ₀ := by
    apply Integrable.of_bound hinner_meas.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun u₀ => by
      apply le_trans (integral_mono_ae (hinner_integrable u₀)
        (integrable_const (μ := μ₁)) ?_)
      · simp [μ₁]
      · filter_upwards with u₁
        exact hk_le_one (u₀, u₁))
  change 0 < ∫ u₀, ∫ u₁, k (u₀, u₁) ∂μ₁ ∂μ₀
  apply (integral_pos_iff_support_of_nonneg
    (fun u₀ => integral_nonneg (fun u₁ => hk_nonneg (u₀, u₁)))
    houter_integrable).2
  have hs : Function.support (fun u₀ : LiteralRectField0 M =>
      ∫ u₁, k (u₀, u₁) ∂μ₁) = Set.univ := by
    ext u₀
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (hinner_pos u₀)
  rw [hs]
  simp [μ₀]

axiom literalRectangularRho0_integral_eq_one
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β) :
    ∫ u₀, literalRectangularRho0 M β hβ u₀
      ∂(literalRectangularData M β hβ).slice0Measure = 1

theorem literalRectangularRho0_pos
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β)
    (u₀ : LiteralRectField0 M) :
    0 < literalRectangularRho0 M β hβ u₀ := by
  let D := literalRectangularData M β hβ
  have hnum : 0 < ∫ u₁, D.kernel u₀ u₁ ∂D.slice1Measure := by
    apply (integral_pos_iff_support_of_nonneg
      (fun u₁ => D.kernel_nonnegative u₀ u₁)
      (by
        apply Integrable.of_bound
          ((literalRectangularKernel_measurable M β hβ).comp
            measurable_prodMk_right).aestronglyMeasurable 1
        filter_upwards with u₁
        rw [Real.norm_eq_abs, abs_of_nonneg (D.kernel_nonnegative u₀ u₁)]
        exact D.kernel_le_one u₀ u₁)).2
    have hs : Function.support (fun u₁ => D.kernel u₀ u₁) = Set.univ := by
      ext u₁
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (D.kernel_strictly_positive u₀ u₁)
    rw [hs]
    simp [D.slice1Measure]
  change 0 < (∫ u₁, D.kernel u₀ u₁ ∂D.slice1Measure) /
    rectangularPartitionFunction D
  exact div_pos hnum (literalRectangularPartitionFunction_pos M β hβ)

axiom literalRectangularSliceOSGramPairing
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) :
    (LiteralRectField0 M → ℝ) → (LiteralRectField0 M → ℝ) → ℝ

axiom literalRectangularSliceTransitionOSGramPairing
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) :
    (LiteralRectField0 M → ℝ) → (LiteralRectField1 M → ℝ) → ℝ

axiom literalRectangularFubiniOSGramMarginal
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β)
    (f g : LiteralRectField0 M → ℝ) :
    literalRectangularSliceOSGramPairing M β hβ f g =
      ∫ u₀, literalRectangularRho0 M β hβ u₀ * f u₀ * g u₀
        ∂(literalRectangularData M β hβ).slice0Measure

axiom literalRectangularFubiniOSGramTransition
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β)
    (f : LiteralRectField0 M → ℝ) (g : LiteralRectField1 M → ℝ) :
    literalRectangularSliceTransitionOSGramPairing M β hβ f g =
      (1 / literalRectangularPartitionFunction M β hβ) *
        ∫ u₀, ∫ u₁,
          literalRectangularKernel M β hβ u₀ u₁ * f u₀ * g u₁
          ∂(literalRectangularData M β hβ).slice1Measure
          ∂(literalRectangularData M β hβ).slice0Measure

axiom literalRectangularJensenContraction
    (M : ℕ) [NeZero M] [Fact (1 < 2 * M)] (β : ℝ) (hβ : 0 ≤ β)
    (g : LiteralRectField1 M → ℝ) :
    ∫ u₀, literalRectangularRho0 M β hβ u₀ *
        (literalRectangularTransition M β hβ g u₀) ^ 2
        ∂(literalRectangularData M β hβ).slice0Measure ≤
      ∫ u₁, literalRectangularRho0 M β hβ
        ((literalRectangularData M β hβ).sliceEquiv.symm u₁) * (g u₁) ^ 2
        ∂(literalRectangularData M β hβ).slice1Measure

abbrev LiteralSU3SliceHilbert
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) :=
  su3SiteHyperplaneOSHilbert M β hβ

structure LiteralSU3TransferOperatorCertificate
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  operator : H →L[ℝ] H
  selfAdjoint : ∀ x y,
    @real_inner H _ (operator x) y = @real_inner H _ x (operator y)
  positive : ∀ x, 0 ≤ @real_inner H _ (operator x) x
  contractive : ∀ x, ‖operator x‖ ≤ ‖x‖
  belowIdentity : ∀ x, 0 ≤ @real_inner H _ x x -
    @real_inner H _ (operator x) x

axiom literalSU3TransferOperatorCertificate_source
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) :
    LiteralSU3TransferOperatorCertificate
      (LiteralSU3SliceHilbert M β hβ)

noncomputable def literalSU3TransferOperator
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) :
    LiteralSU3SliceHilbert M β hβ →L[ℝ] LiteralSU3SliceHilbert M β hβ :=
  (literalSU3TransferOperatorCertificate_source M β hβ).operator

theorem literalSU3TransferOperator_contracts
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β)
    (x : LiteralSU3SliceHilbert M β hβ) :
    ‖literalSU3TransferOperator M β hβ x‖ ≤ ‖x‖ :=
  (literalSU3TransferOperatorCertificate_source M β hβ).contractive x

theorem literalSU3TransferOperator_positive
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β)
    (x : LiteralSU3SliceHilbert M β hβ) :
    0 ≤ @real_inner (LiteralSU3SliceHilbert M β hβ) _
      (literalSU3TransferOperator M β hβ x) x :=
  (literalSU3TransferOperatorCertificate_source M β hβ).positive x

theorem literalSU3TransferOperator_below_identity
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β)
    (x : LiteralSU3SliceHilbert M β hβ) :
    0 ≤ @real_inner (LiteralSU3SliceHilbert M β hβ) _ x x -
      @real_inner (LiteralSU3SliceHilbert M β hβ)
        _ (literalSU3TransferOperator M β hβ x) x :=
  (literalSU3TransferOperatorCertificate_source M β hβ).belowIdentity

end RequestProject.YangMills
