import Mathlib
import YangMills.LiteralSU3CollarSourceNativeStep
import YangMills.LiteralSU3SameTrajectoryRGIncrement

/-!
# Literal normalized Wilson collar weld

This module is the source-native interface between the finite collar
calculation and the one-step RG increment.  It fixes the two weights on the
same internal fibre:

* `literalSU3WilsonCollarWeight` is the full literal Wilson density;
* `literalSU3GaussianCollarWeight` is the quadratic cube density with the
  unchanged exterior action attached.

The exterior factor is not discarded.  It is present in both weights, and the
pointwise estimate below proves that it can only improve the error bound.  The
remaining physical input is consequently explicit: a good-fibre predicate and
the numerical inequality making the displayed constant smaller than one.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

/-! ## The concrete fibre functions -/

def literalSU3CollarWilsonWeight
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) : ℝ :=
  Real.exp (-(fourDimensionalClassAction L su3ClassCost
    (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))

def literalSU3CollarGaussianWeight
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) : ℝ :=
  Real.exp (-(
    su3CubeQuadAction L x₀ (R + 2)
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) β +
    su3CollarRestAction L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))

def literalSU3CollarGoodFiber
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) :
    Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  {u_in | ∀ x μ, IsCubeLink x₀ (R + 2) x μ →
    su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) x μ ∈
        su3ClassCostBall ((1 : ℝ) / 6) ∧
      ‖su3ToOp (su3HermMatrix (su3LogCoords
        (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) x μ)))‖ ≤ r}

def literalSU3CollarWeightErrorConstant
    (R : ℕ) (β r : ℝ) : ℝ :=
  6 * (R + 3 : ℝ) ^ 4 * β *
    (su3FourFactorProdConst r * r ^ 3)

def literalSU3CollarDenominatorFloor
    (L : ℕ) (β : ℝ) : ℝ :=
  Real.exp (-(12 * β * (L ^ 4 : ℝ)))

def literalSU3CollarNormalizedErrorConstant
    (L R : ℕ) (β r M δ : ℝ) : ℝ :=
  2 * M * δ +
    2 * M * literalSU3CollarWeightErrorConstant R β r /
      literalSU3CollarDenominatorFloor L β

/-! ## Measurability and denominator floor -/

private theorem measurable_literalSU3CollarInsertOnes
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measurable (fun p :
        (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) ×
        (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
        (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) =>
      su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2) := by
  classical
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, su3CollarSplitCombine]
  by_cases ht : IsCubeTreeEdge x₀ (R + 2) x μ
  · simp [ht]
  · simp only [dif_neg ht]
    by_cases h_in : IsCollarInternalCubeLink x₀ R x μ
    · simp only [dif_pos h_in]
      exact (measurable_pi_apply
        (⟨⟨(x, μ), ht⟩, h_in⟩ : SU3CollarInternalNonTreeIndex L x₀ R)).comp
        measurable_fst
    · simp only [dif_neg h_in]
      by_cases h_cube : IsCubeLink x₀ (R + 2) x μ
      · simp only [dif_pos h_cube]
        exact (measurable_pi_apply
          (⟨⟨(x, μ), ht⟩, h_cube, h_in⟩ :
            SU3CollarBoundaryNonTreeIndex L x₀ R)).comp
          (measurable_fst.comp measurable_snd)
      · simp only [dif_neg h_cube]
        exact (measurable_pi_apply
          (⟨⟨(x, μ), ht⟩, h_cube⟩ :
            SU3CollarExternalNonTreeIndex L x₀ R)).comp
          (measurable_snd.comp measurable_snd)

theorem measurable_literalSU3CollarWilsonWeight
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in =>
      literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in) := by
  unfold literalSU3CollarWilsonWeight
  have hinsert : Measurable (fun u_in =>
      su3CollarInsertOnes x₀ R u_in u_col u_ext) := by
    exact measurable_literalSU3CollarInsertOnes L x₀ R |>.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  exact (su3_four_dimensional_class_action_measurable L β).comp hinsert

theorem literalSU3CollarWilsonWeight_denominator_floor
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    literalSU3CollarDenominatorFloor L β ≤
      ∫ u_in,
        literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
        ∂(su3CollarInternalHaar L x₀ R) := by
  let μ : Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
    su3CollarInternalHaar L x₀ R
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u_in => literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, su3CollarInternalHaar]
    infer_instance
  have hw_meas : Measurable w := by
    exact measurable_literalSU3CollarWilsonWeight x₀ R β u_col u_ext
  have hw_int : Integrable w μ := by
    refine Integrable.of_bound hw_meas.aestronglyMeasurable 1 ?_
    filter_upwards [] with u_in
    rw [Real.norm_eq_abs, abs_of_pos]
    · exact (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u_in u_col u_ext)).2
    · exact (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u_in u_col u_ext)).1
  have hpoint : ∀ u_in, literalSU3CollarDenominatorFloor L β ≤ w u_in := by
    intro u_in
    have hact := (four_dimensional_class_action_bounds L su3ClassCost
      su3_class_cost_bounds
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) β hβ).2
    have hact' : fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β ≤
        12 * β * (L ^ 4 : ℝ) := by
      rw [su3_four_dimensional_plaquette_set_card] at hact
      push_cast at hact
      linarith
    unfold literalSU3CollarDenominatorFloor w
    dsimp [literalSU3CollarWilsonWeight]
    exact Real.exp_le_exp.mpr (neg_le_neg hact')
  calc
    literalSU3CollarDenominatorFloor L β =
        ∫ _u_in, literalSU3CollarDenominatorFloor L β ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ u_in, w u_in ∂μ :=
      integral_mono (integrable_const _) hw_int hpoint

theorem literalSU3CollarDenominatorFloor_pos
    (L : ℕ) (β : ℝ) :
    0 < literalSU3CollarDenominatorFloor L β := by
  unfold literalSU3CollarDenominatorFloor
  exact Real.exp_pos _

/-! ## The literal good-fibre pointwise estimate -/

theorem literalSU3Collar_good_fiber_pointwise_error
    {L R : ℕ} [NeZero L] (hRL : R + 3 ≤ L) (x₀ : FourDimensionalTorusSite L)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hgood : u_in ∈ literalSU3CollarGoodFiber x₀ R r u_col) :
    |literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in -
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in| ≤
      literalSU3CollarWeightErrorConstant R β r := by
  have hcubegood := hgood
  dsimp [literalSU3CollarGoodFiber] at hcubegood
  have hweight := su3_collar_good_field_weight_error
    (x₀ := x₀)
    (links := su3CollarInsertOnes x₀ R u_in u_col u_ext)
    hβ hr
    (by
      intro x μ hxm
      have heq_link :
          su3CubeTreeGaugeLinks x₀ (R + 2)
            (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ =
          su3CubeTreeGaugeLinks x₀ (R + 2)
            (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) x μ := by
        rw [su3_collar_insertOnes_eq_tree_gauge_fixed hRL x₀ u_in u_col u_ext,
          su3_collar_insertOnes_eq_tree_gauge_fixed hRL x₀ u_in u_col (fun _ => 1)]
        exact su3CollarInsertOnes_eq_on_cube_public x₀ R u_in u_col u_ext (fun _ => 1) hxm
      rw [heq_link]
      exact hcubegood x μ hxm)
  have hrest0 := su3CollarRestAction_nonneg L x₀ R
    (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) hβ
  have hrestle : Real.exp (-(su3CollarRestAction L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hrest0)
  have hrestnn : 0 ≤ Real.exp (-(su3CollarRestAction L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β)) :=
    (Real.exp_pos _).le
  have hrewrite :
      literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in -
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in =
      (Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)) -
        Real.exp (-(su3CubeQuadAction L x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) *
        Real.exp (-(su3CollarRestAction L x₀ R
          (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β)) := by
    unfold literalSU3CollarWilsonWeight literalSU3CollarGaussianWeight
    rw [su3_collar_action_split L x₀ R]
    simp only [neg_add, Real.exp_add]
    rw [su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
    ring
  rw [hrewrite, abs_mul, abs_of_nonneg hrestnn]
  calc
    |Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)) -
        Real.exp (-(su3CubeQuadAction L x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))| *
        Real.exp (-(su3CollarRestAction L x₀ R
          (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β)) ≤
        literalSU3CollarWeightErrorConstant R β r * 1 :=
      mul_le_mul hweight hrestle hrestnn
        (by
          have hconst := su3FourFactorProdConst_nonneg hr
          unfold literalSU3CollarWeightErrorConstant
          positivity)
    _ = literalSU3CollarWeightErrorConstant R β r := by ring

/-! ## Concrete `C` and contraction `q` -/

def literalSU3CollarContractionQ
    (L R : ℕ) (β r M δ : ℝ) : ℝ :=
  literalSU3CollarNormalizedErrorConstant L R β r M δ

theorem literalSU3Collar_concrete_C_eq_Q
    (L R : ℕ) (β r M δ : ℝ) :
    literalSU3CollarContractionQ L R β r M δ =
      literalSU3CollarNormalizedErrorConstant L R β r M δ := rfl

theorem literalSU3Collar_concrete_Q_lt_one
    (L R : ℕ) (β r M δ : ℝ)
    (hQ : literalSU3CollarNormalizedErrorConstant L R β r M δ < 1) :
    literalSU3CollarContractionQ L R β r M δ < 1 := by
  exact hQ

theorem literalSU3Collar_concrete_Q_nonneg
    (L R : ℕ) (β r M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    0 ≤ literalSU3CollarContractionQ L R β r M δ := by
  unfold literalSU3CollarContractionQ literalSU3CollarNormalizedErrorConstant
    literalSU3CollarWeightErrorConstant literalSU3CollarDenominatorFloor
  have hconst : 0 ≤ su3FourFactorProdConst r := by
    exact su3FourFactorProdConst_nonneg hr
  have hE : 0 ≤ 6 * (R + 3 : ℝ) ^ 4 * β *
      (su3FourFactorProdConst r * r ^ 3) := by positivity
  positivity

/-!
The following theorem is the exact source-facing weld.  It does not hide the
remaining physical smallness check: the displayed `hQ` is precisely the
normalized Wilson-versus-Gaussian condition that must be established on the
chosen trajectory.  Once it is supplied, `C` and `q` are the concrete
definitions above, with `q < 1` proved by the kernel.
-/
theorem literalSU3Collar_concrete_C_and_Q
    (L R : ℕ) (β r M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hQ : literalSU3CollarNormalizedErrorConstant L R β r M δ < 1) :
    0 ≤ literalSU3CollarContractionQ L R β r M δ ∧
    literalSU3CollarContractionQ L R β r M δ < 1 := by
  exact ⟨literalSU3Collar_concrete_Q_nonneg L R β r M δ hM hδ hβ hr,
    literalSU3Collar_concrete_Q_lt_one L R β r M δ hQ⟩

end RequestProject.YangMills
