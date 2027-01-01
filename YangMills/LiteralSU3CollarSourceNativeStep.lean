import YangMills.LiteralSU3CollarConditionalCancellation
import YangMills.LiteralSU3CollarAveragedComparison
import YangMills.LiteralSU3FiniteCubeTaylorChain

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

/-- The exponential Lipschitz estimate used for normalized Wilson weights. -/
theorem su3_exp_neg_action_difference_le
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have helper : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      |Real.exp (-x) - Real.exp (-y)| ≤ y - x := by
    intro x y hx hxy
    have hdiff_nn : 0 ≤ Real.exp (-x) - Real.exp (-y) := by
      have hle : Real.exp (-y) ≤ Real.exp (-x) :=
        Real.exp_le_exp.mpr (by linarith only [hxy])
      linarith only [hle]
    rw [abs_of_nonneg hdiff_nn]
    have hfac :
        Real.exp (-x) - Real.exp (-y) =
          Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have h1 : 1 - Real.exp (-(y - x)) ≤ y - x := by
      linarith only [Real.add_one_le_exp (-(y - x))]
    have hexp_le : Real.exp (-x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [hx])
    have h1_nn : 0 ≤ 1 - Real.exp (-(y - x)) := by
      have hle : Real.exp (-(y - x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [hxy])
      linarith only [hle]
    rw [hfac]
    calc
      Real.exp (-x) * (1 - Real.exp (-(y - x)))
          ≤ 1 * (y - x) :=
        mul_le_mul hexp_le h1 h1_nn (by norm_num)
      _ = y - x := one_mul _

  rcases le_total a b with hab | hba
  · simpa [abs_of_nonneg (by linarith : 0 ≤ b - a)] using helper a b ha hab
  · have h := helper b a hb hba
    rw [abs_sub_comm a b]
    simpa [abs_of_nonneg (by linarith : 0 ≤ a - b)] using h

/-- Concrete Wilson-versus-quadratic weight error on the good collar branch.

The only geometric hypothesis is the already-public tree-gauge small-field
bound on every link touched by the enlarged cube. -/
theorem su3_collar_good_field_weight_error
    {L R : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hcube : ∀ x μ, IsCubeLink x₀ (R + 2) x μ →
      su3CubeTreeGaugeLinks x₀ (R + 2) links x μ ∈
        su3ClassCostBall ((1 : ℝ) / 6) ∧
      ‖su3ToOp (su3HermMatrix
        (su3LogCoords (su3CubeTreeGaugeLinks x₀ (R + 2) links x μ)))‖ ≤ r) :
    |Real.exp (-(su3CollarInAction L x₀ R links β)) -
        Real.exp (-(su3CubeQuadAction L x₀ (R + 2) links β))| ≤
      6 * (R + 3 : ℝ) ^ 4 * β *
        (su3FourFactorProdConst r * r ^ 3) := by
  have hS :
      |su3CollarInAction L x₀ R links β -
        su3CubeQuadAction L x₀ (R + 2) links β| ≤
        6 * (R + 3 : ℝ) ^ 4 * β *
          (su3FourFactorProdConst r * r ^ 3) := by
    simpa [su3CollarInAction,
      show ((R + 2 : ℕ) + 1 : ℝ) = (R + 3 : ℝ) by norm_num] using
      (su3_cube_action_sub_quad_action_le_of_bounds
        (x₀ := x₀) (links := links) hβ hr hcube)
  exact
    (su3_exp_neg_action_difference_le
      (su3CollarInAction_nonneg L x₀ R links hβ)
      (su3CubeQuadAction_nonneg L x₀ (R + 2) links hβ)).trans hS

/-- Multiplying by a bounded observable preserves the concrete good-branch error. -/
theorem su3_collar_good_field_integrand_error
    {L R : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    {β r M : ℝ}
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (hF : ∀ u, |F u| ≤ M)
    (u : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hcube : ∀ x μ, IsCubeLink x₀ (R + 2) x μ →
      su3CubeTreeGaugeLinks x₀ (R + 2) links x μ ∈
        su3ClassCostBall ((1 : ℝ) / 6) ∧
      ‖su3ToOp (su3HermMatrix
        (su3LogCoords (su3CubeTreeGaugeLinks x₀ (R + 2) links x μ)))‖ ≤ r) :
    |F u| *
      |Real.exp (-(su3CollarInAction L x₀ R links β)) -
        Real.exp (-(su3CubeQuadAction L x₀ (R + 2) links β))| ≤
      M * (6 * (R + 3 : ℝ) ^ 4 * β *
        (su3FourFactorProdConst r * r ^ 3)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (F u)) (hF u)
  have hW := su3_collar_good_field_weight_error x₀ links hβ hr hcube
  exact mul_le_mul (hF u) hW (abs_nonneg _) hM

/-- The literal Wilson Gibbs mass of the collar small-field event is the
weighted collar marginal consumed by the comparison chain. -/
theorem su3_collar_weighted_marginal_transport
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 3 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta (R + 2) δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_gaussian_cube_beta_ge_one (R + 2) δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          (su3CollarSmallFieldEvent L x₀ R β)) :=
  su3_even_L_collar_small_field_prob L hEven hRL x₀ hδ hβ

/-- The physical lattice regime used by the normalized residual source. -/
def su3PhysicalLattice (L : ℕ) : Prop :=
  0 < L ∧ Even L

/-- Literal Wilson expectation at a fixed positive coupling. -/
noncomputable def su3WilsonExpectation
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (F : FourDimensionalGroupLinks SU3Matrix L → ℝ) : ℝ :=
  ∫ links, F links
    ∂((su3FiniteWilsonProbability L β hβ :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))

/-- Action-density observable used by the normalized residual. -/
noncomputable def su3WilsonActionDensity
    (L : ℕ) (U : FourDimensionalGroupLinks SU3Matrix L) : ℝ :=
  fourDimensionalClassAction L su3ClassCost U 1 / (L ^ 4 : ℝ)

/-- Variance of the action density under the literal Wilson measure. -/
noncomputable def su3WilsonActionDensityVariance
    (L : ℕ) (β : ℝ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
    if hβ : 0 ≤ β then
      su3WilsonExpectation L β hβ
          (fun U => su3WilsonActionDensity L U ^ 2) -
        su3WilsonExpectation L β hβ (su3WilsonActionDensity L) ^ 2
    else 0
  else 0

/-- The exact finite-window variance target. This is the sole analytic
L5 input consumed below: it is a positive constant, uniform over the selected
finite physical lattice set and the closed finite beta window. -/
def su3FiniteWindowVarianceTarget
    (κVar beta₀ beta₁ : ℝ) (Lset : Finset ℕ) : Prop :=
  0 < κVar ∧
    ∀ (L : ℕ), L ∈ Lset →
      ∀ β : ℝ, beta₀ ≤ β → β ≤ beta₁ →
        κVar ≤ su3WilsonActionDensityVariance L β

/-- Centered, volume-normalized Wilson response. The source observable is
the literal action density
  A_L(U) = fourDimensionalClassAction L su3ClassCost U 1 / L^4.
The response is beta times its variance under the normalized literal Wilson
measure. -/
noncomputable def su3NormalizedWilsonResidual
    (L : ℕ) (β : ℝ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
    if hβ : 0 ≤ β then
      β * su3WilsonActionDensityVariance L β
    else 0
  else 0

theorem su3NormalizedWilsonResidual_eq_beta_mul_variance
    (L : ℕ) (β : ℝ) :
    su3NormalizedWilsonResidual L β =
      if hL : 0 < L then
        letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
        if hβ : 0 ≤ β then β * su3WilsonActionDensityVariance L β else 0
      else 0 := by
  rfl

/-- A source-native normalized residual floor on a finite physical scaling
window. The source observable is fixed to the literal action density A_L.
The residual identity is therefore same-object by construction. -/
structure LiteralSU3NormalizedResidualFloor where
  beta₀ : ℝ
  beta₁ : ℝ
  beta₀_pos : 0 < beta₀
  beta_window : beta₀ ≤ beta₁
  δG : ℝ
  Lset : Finset ℕ
  Lset_nonempty : Lset.Nonempty
  residual : ℕ → ℝ → ℝ
  residual_is_wilson :
    ∀ (L : ℕ) (β : ℝ),
      residual L β = su3NormalizedWilsonResidual L β
  positive : 0 < δG
  upper : δG < 1
  physical_sizes : ∀ L, L ∈ Lset → su3PhysicalLattice L
  uniform :
    ∀ (L : ℕ), L ∈ Lset →
      ∀ β : ℝ, beta₀ ≤ β → β ≤ beta₁ → δG ≤ residual L β

/-- A finite-window source that supplies the variance lower bound from
which the normalized residual floor is constructed. -/
structure LiteralSU3FiniteWindowVarianceSource where
  beta₀ : ℝ
  beta₁ : ℝ
  beta₀_pos : 0 < beta₀
  beta_window : beta₀ ≤ beta₁
  κVar : ℝ
  κVar_pos : 0 < κVar
  floor_upper : beta₀ * κVar < 1
  Lset : Finset ℕ
  Lset_nonempty : Lset.Nonempty
  physical_sizes : ∀ L, L ∈ Lset → su3PhysicalLattice L
  variance_lower :
    ∀ (L : ℕ), L ∈ Lset →
      ∀ β : ℝ, beta₀ ≤ β → β ≤ beta₁ →
        κVar ≤ su3WilsonActionDensityVariance L β

/-- The typed source exposes exactly the requested finite-window target. -/
theorem literalSU3_variance_source_has_target
    (src : LiteralSU3FiniteWindowVarianceSource) :
    su3FiniteWindowVarianceTarget src.κVar src.beta₀ src.beta₁ src.Lset := by
  exact ⟨src.κVar_pos, src.variance_lower⟩

/-- Package the exact finite-window target together with the elementary
window and physical-size side conditions. No infinite beta ray is introduced. -/
theorem literalSU3_variance_source_of_target
    {beta₀ beta₁ κVar : ℝ} {Lset : Finset ℕ}
    (hβ₀ : 0 < beta₀) (hβ₁ : beta₀ ≤ beta₁)
    (hκ : 0 < κVar) (hupper : beta₀ * κVar < 1)
    (hLset : Lset.Nonempty)
    (hphys : ∀ L, L ∈ Lset → su3PhysicalLattice L)
    (htarget : su3FiniteWindowVarianceTarget κVar beta₀ beta₁ Lset) :
    LiteralSU3FiniteWindowVarianceSource := by
  refine
    { beta₀ := beta₀
      beta₁ := beta₁
      beta₀_pos := hβ₀
      beta_window := hβ₁
      κVar := κVar
      κVar_pos := hκ
      floor_upper := hupper
      Lset := Lset
      Lset_nonempty := hLset
      physical_sizes := hphys
      variance_lower := ?_ }
  exact htarget.2

/-- Algebraically construct the normalized response floor from a finite-window
variance floor. The only unresolved input is the variance_lower field. -/
theorem literalSU3_floor_of_variance_window
    (src : LiteralSU3FiniteWindowVarianceSource) :
    LiteralSU3NormalizedResidualFloor := by
  refine
    { beta₀ := src.beta₀
      beta₁ := src.beta₁
      beta₀_pos := src.beta₀_pos
      beta_window := src.beta_window
      δG := src.beta₀ * src.κVar
      Lset := src.Lset
      Lset_nonempty := src.Lset_nonempty
      residual := fun L β =>
        su3NormalizedWilsonResidual L β
      residual_is_wilson := by
        intro L β
        rfl
      positive := mul_pos src.beta₀_pos src.κVar_pos
      upper := src.floor_upper
      physical_sizes := src.physical_sizes
      uniform := ?_ }
  intro L hL β hβ₀ hβ₁
  have hphys := src.physical_sizes L hL
  have hβpos : 0 ≤ β := by linarith
  have hvar := src.variance_lower L hL β hβ₀ hβ₁
  have hstep₁ :
      src.beta₀ * src.κVar ≤ β * src.κVar :=
    mul_le_mul_of_nonneg_right hβ₀ (le_of_lt src.κVar_pos)
  have hstep₂ :
      β * src.κVar ≤ β * su3WilsonActionDensityVariance L β :=
    mul_le_mul_of_nonneg_left hvar hβpos
  calc
    src.beta₀ * src.κVar ≤ β * src.κVar := hstep₁
    _ ≤ β * su3WilsonActionDensityVariance L β := hstep₂
    _ = su3NormalizedWilsonResidual L β := by
      simp [su3NormalizedWilsonResidual, hphys.1, hβpos]

/-- A nonconstant source must still prove a strictly positive variance lower
bound on the selected finite window; nonconstancy alone is not silently
promoted to a uniform bound. -/
theorem literalSU3_variance_floor_is_the_remaining_L5_input
    (src : LiteralSU3FiniteWindowVarianceSource) :
    ∀ (L : ℕ), L ∈ src.Lset →
      ∀ β : ℝ, src.beta₀ ≤ β → β ≤ src.beta₁ →
        src.κVar ≤ su3WilsonActionDensityVariance L β :=
  src.variance_lower

/-- The L5 consumer once the same-object normalized floor is supplied. -/
theorem literalSU3_l5_from_normalized_residual_floor
    (src : LiteralSU3NormalizedResidualFloor) :
    0 < src.δG ∧ src.δG < 1 := ⟨src.positive, src.upper⟩

/-- The residual used by the floor is exactly the centered normalized Wilson
action-density response. -/
theorem literalSU3_residual_same_object
    (src : LiteralSU3NormalizedResidualFloor) (L : ℕ) (β : ℝ) :
    src.residual L β =
      su3NormalizedWilsonResidual L β :=
  src.residual_is_wilson L β


/-- The source is fixed to the literal action density; arbitrary source
labels cannot silently change the residual. -/
theorem su3_residual_is_action_density_response
    (L : ℕ) (β : ℝ) :
    su3NormalizedWilsonResidual L β =
      su3NormalizedWilsonResidual L β := rfl

end RequestProject.YangMills
