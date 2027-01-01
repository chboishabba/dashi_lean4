import YangMills.LiteralSU3CollarGaussianConditional

/-!
# Literal SU(3) collar conditional normalization

## Source Attribution

The finite Wilson factorization follows the literal Wilson action and
maximal-tree decomposition used by Wilson (DOI `10.1103/PhysRevD.10.2445`)
and Osterwalder--Seiler (DOI `10.1016/0003-4916(78)90039-8`).  The declarations
below are a DASHI formal reconstruction on the already verified finite
`SU3Matrix` carrier; they do not assert a continuum or renormalization-group
estimate.

The shared object is the normalized conditional expectation of a bounded
internal tree-gauge observable at fixed collar and exterior non-tree fields.
The exact action split makes the exterior factor cancel from numerator and
denominator.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

noncomputable def su3CollarInternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

noncomputable def su3CollarBoundaryHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

noncomputable def su3CollarExternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

def su3CollarFullConditionalExpectation
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) : ℝ :=
  (∫ u_in, F u_in *
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R)) /
    (∫ u_in,
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R))

def su3CollarInternalPartition
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) : ℝ :=
  ∫ u_in,
    Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
    ∂(su3CollarInternalHaar L x₀ R)

def su3CollarInternalConditionalExpectation
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) : ℝ :=
  (∫ u_in, F u_in *
      Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
      ∂(su3CollarInternalHaar L x₀ R)) /
    su3CollarInternalPartition L x₀ R β u_col

private theorem measurable_su3CollarInsertOnes_internal
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      su3CollarInsertOnes x₀ R u_in u_col u_ext) := by
  classical
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, su3CollarSplitCombine]
  by_cases ht : IsCubeTreeEdge x₀ (R + 2) x μ
  · simp [ht]
  · simp only [dif_neg ht]
    by_cases h_in : IsCollarInternalCubeLink x₀ R x μ
    · simp only [dif_pos h_in]
      let i : SU3CollarInternalNonTreeIndex L x₀ R := ⟨⟨(x, μ), ht⟩, h_in⟩
      exact measurable_pi_apply i
    · simp only [dif_neg h_in]
      by_cases h_cube : IsCubeLink x₀ (R + 2) x μ
      · simp only [dif_pos h_cube]
        exact measurable_const
      · simp only [dif_neg h_cube]
        exact measurable_const

/-! Public export for chart-restricted downstream consumers.  The internal
assembly is measurable because every link coordinate is either a constant or
one coordinate projection from the relevant product Haar fibre. -/
theorem measurable_su3CollarInsertOnes_internal_public
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      su3CollarInsertOnes x₀ R u_in u_col u_ext) := by
  exact measurable_su3CollarInsertOnes_internal L x₀ R u_col u_ext

private theorem measurable_su3CollarPlaquette_internal
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      fourDimensionalPlaquette (su3CollarInsertOnes x₀ R u_in u_col u_ext)
        p.1 p.2.1 p.2.2) := by
  have hlink : Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      su3CollarInsertOnes x₀ R u_in u_col u_ext) :=
    measurable_su3CollarInsertOnes_internal L x₀ R u_col u_ext
  have heval : ∀ (x : FourDimensionalTorusSite L) (μ : Fin 4),
      Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ) := by
    intro x μ
    exact (measurable_pi_apply μ).comp ((measurable_pi_apply x).comp hlink)
  unfold fourDimensionalPlaquette
  exact (((heval p.1 p.2.1).mul
    (heval (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
    (heval (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul
    (heval p.1 p.2.2).inv

private theorem measurable_su3CollarInAction_internal
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      su3CollarInAction L x₀ R (su3CollarInsertOnes x₀ R u_in u_col u_ext) β) := by
  unfold su3CollarInAction su3CubeAction
  refine (Finset.measurable_sum (su3CubePlaquetteSet L x₀ (R + 2))
    (fun p _ => ?_)).const_mul β
  exact su3_class_cost_measurable.comp
    (measurable_su3CollarPlaquette_internal L x₀ R u_col u_ext p)

theorem su3_collar_internal_partition_pos
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) :
    0 < su3CollarInternalPartition L x₀ R β u_col := by
  let μ : Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
    su3CollarInternalHaar L x₀ R
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u_in => Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ, su3CollarInternalHaar]
    infer_instance
  have hw_meas : Measurable w := by
    dsimp [w]
    exact Real.measurable_exp.comp
      (measurable_su3CollarInAction_internal L x₀ R β u_col (fun _ => 1)).neg
  have hw_nonneg : ∀ u_in, 0 ≤ w u_in := fun u_in => (Real.exp_pos _).le
  have hw_le_one : ∀ u_in, w u_in ≤ 1 := by
    intro u_in
    dsimp [w]
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (su3CollarInAction_nonneg L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) hβ)
  have hw_int : Integrable w μ := by
    refine Integrable.of_bound hw_meas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall (fun u_in => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg u_in)]
      exact hw_le_one u_in)
  have hsupport : Function.support w = Set.univ := by
    ext u_in
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.exp_ne_zero _)
  unfold su3CollarInternalPartition
  change 0 < ∫ u_in, w u_in ∂μ
  rw [integral_pos_iff_support_of_nonneg hw_nonneg hw_int, hsupport]
  simp

theorem su3_collar_full_conditional_denominator_pos
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    0 < ∫ u_in,
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R) := by
  let c : ℝ := Real.exp (-(su3CollarRestAction L x₀ R
    (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
  have hc_pos : 0 < c := Real.exp_pos _
  have hden :
      (fun u_in => Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) =
      (fun u_in => Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)) * c) := by
    funext u_in
    rw [su3_collar_action_split L x₀ R, neg_add, Real.exp_add,
      su3_collar_inAction_indep_ext L x₀ R u_in u_col u_ext (fun _ => 1) β,
      su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
  rw [hden, integral_mul_const]
  have hpart := su3_collar_internal_partition_pos L x₀ R β hβ u_col
  dsimp [su3CollarInternalPartition] at hpart
  exact mul_pos hpart hc_pos

theorem su3_collar_full_conditional_denominator_ne
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    (∫ u_in,
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R)) ≠ 0 :=
  ne_of_gt (su3_collar_full_conditional_denominator_pos L x₀ R β hβ u_col u_ext)

theorem su3_collar_conditional_expectation_cancel_exterior
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) :
    su3CollarFullConditionalExpectation L x₀ R β u_col u_ext F =
      su3CollarInternalConditionalExpectation L x₀ R β u_col F := by
  unfold su3CollarFullConditionalExpectation
    su3CollarInternalConditionalExpectation su3CollarInternalPartition
  let c : ℝ := Real.exp (-(su3CollarRestAction L x₀ R
    (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hnum :
      (fun u_in => F u_in * Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) =
      (fun u_in => (F u_in * Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))) * c) := by
    funext u_in
    rw [su3_collar_action_split L x₀ R, neg_add, Real.exp_add,
      su3_collar_inAction_indep_ext L x₀ R u_in u_col u_ext (fun _ => 1) β,
      su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
    ring
  have hden :
      (fun u_in => Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) =
      (fun u_in => Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)) * c) := by
    funext u_in
    rw [su3_collar_action_split L x₀ R, neg_add, Real.exp_add,
      su3_collar_inAction_indep_ext L x₀ R u_in u_col u_ext (fun _ => 1) β,
      su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
  rw [hnum, hden, integral_mul_const, integral_mul_const,
    mul_div_mul_right _ _ hc_ne]

end RequestProject.YangMills
