import YangMills.LiteralSU3CollarConditionalCancellation
import YangMills.LiteralSU3CollarAveragedComparison
import YangMills.LiteralSU3FiniteCubeTaylorChain
import YangMills.LiteralSU3LocalPlaquetteSuppression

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
  · have h := helper a b ha hab
    calc
      |Real.exp (-a) - Real.exp (-b)| ≤ b - a := h
      _ = |a - b| := by
        rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
        ring
  · have h := helper b a hb hba
    calc
      |Real.exp (-a) - Real.exp (-b)| =
          |Real.exp (-b) - Real.exp (-a)| := by rw [abs_sub_comm]
      _ ≤ a - b := h
      _ = |a - b| := by rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]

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
    rw [su3CollarInAction]
    have h := su3_cube_action_sub_quad_action_le_of_bounds
      (x₀ := x₀) (links := links) hβ hr hcube
    have hR : ((R + 2 : ℕ) + 1 : ℝ) = (R + 3 : ℝ) := by
      norm_num [Nat.cast_add]
      ring
    rw [hR] at h
    exact h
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
    (L : ℕ) [NeZero L] (U : FourDimensionalGroupLinks SU3Matrix L) : ℝ :=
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

theorem su3WilsonActionDensity_continuous
    (L : ℕ) [NeZero L] :
    Continuous (su3WilsonActionDensity L) := by
  unfold su3WilsonActionDensity fourDimensionalClassAction
  rw [one_mul]
  have hlink : ∀ x μ,
      Continuous (fun links : FourDimensionalGroupLinks SU3Matrix L => links x μ) :=
    fun x μ => (continuous_apply μ).comp (continuous_apply x)
  have hplaq : ∀ p ∈ fourDimensionalPlaquetteSet L,
      Continuous (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) := by
    intro p hp
    unfold fourDimensionalPlaquette
    exact su3_class_cost_continuous.comp
      (((hlink p.1 p.2.1).mul
        (hlink (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
        (hlink (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul
        (hlink p.1 p.2.2).inv
  exact (continuous_finset_sum (fourDimensionalPlaquetteSet L) hplaq).div_const _

noncomputable def su3WilsonActionDensityBCF
    (L : ℕ) [NeZero L] :
    BoundedContinuousFunction (FourDimensionalGroupLinks SU3Matrix L) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨su3WilsonActionDensity L, su3WilsonActionDensity_continuous L⟩

private theorem su3_wilson_weight_integrable
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    Integrable
      (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)))
      ((fourDimensionalNativeLinkHaar SU3Matrix L :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
  let μ := ((fourDimensionalNativeLinkHaar SU3Matrix L :
    ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
    Measure (FourDimensionalGroupLinks SU3Matrix L))
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  refine Integrable.of_bound
    (su3_four_dimensional_class_action_measurable L β).aestronglyMeasurable
    1 ?_
  refine ae_of_all _ fun links => ?_
  exact (su3_wilson_weight_bounded L β hβ links).2

private theorem su3_wilson_gibbs_open_pos
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    {U : Set (FourDimensionalGroupLinks SU3Matrix L)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    0 < ((su3FiniteWilsonProbability L β hβ :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)) U := by
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    ((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
  have hμ : 0 < μ U := by
    unfold μ fourDimensionalNativeLinkHaar
    have hHaar : 0 < (Measure.haar :
        Measure (FourDimensionalGroupLinks SU3Matrix L)) U :=
      hU.measure_pos Measure.haar hne
    have hFin : (Measure.haar :
        Measure (FourDimensionalGroupLinks SU3Matrix L)) Set.univ ≠ ⊤ :=
      Measure.measure_ne_top Measure.haar Set.univ
    have hMass :
        FiniteMeasure.mass
          (⟨Measure.haar, inferInstance⟩ :
            FiniteMeasure (FourDimensionalGroupLinks SU3Matrix L)) ≠ 0 := by
      rw [FiniteMeasure.mass]
      exact ne_of_gt
        (ENNReal.toNNReal_pos
          (ne_of_gt (isOpen_univ.measure_pos Measure.haar Set.univ_nonempty))
          hFin)
    dsimp [FiniteMeasure.normalize]
    rw [dif_neg hMass]
    exact ENNReal.mul_pos (by simp [hMass]) (ne_of_gt hHaar)
  have hAC : μ ≪
      ((su3FiniteWilsonProbability L β hβ :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
    change μ ≪ μ.tilted
      (fun links => -(fourDimensionalClassAction L su3ClassCost links β))
    exact MeasureTheory.absolutelyContinuous_tilted
      (su3_wilson_weight_integrable L β hβ)
  exact pos_iff_ne_zero.mpr (fun hzero =>
    (ne_of_gt hμ) (hAC hzero))

theorem su3WilsonActionDensityVariance_pos_of_ne
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (links₁ links₂ : FourDimensionalGroupLinks SU3Matrix L)
    (hne : su3WilsonActionDensity L links₁ ≠
      su3WilsonActionDensity L links₂) :
    0 < su3WilsonActionDensityVariance L β := by
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    ((su3FiniteWilsonProbability L β hβ :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let f : BoundedContinuousFunction
      (FourDimensionalGroupLinks SU3Matrix L) ℝ :=
    su3WilsonActionDensityBCF L
  let m : ℝ := ∫ x, f x ∂μ
  have hf_int : Integrable (fun x => f x) μ := f.integrable μ
  have hf2_int : Integrable (fun x => f x * f x) μ :=
    (f * f).integrable μ
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hVar : su3WilsonActionDensityVariance L β =
      ∫ x, (f x - m) ^ 2 ∂μ := by
    unfold su3WilsonActionDensityVariance
    simp only [dif_pos hL, dif_pos hβ]
    change (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 = _
    have hExp : (fun x => (f x - m) ^ 2) =
        fun x => (f x * f x - 2 * m * f x) + m ^ 2 := by
      ext x
      ring
    rw [hExp, integral_add]
    · rw [integral_sub hf2_int (hf_int.const_mul (2 * m)),
        integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
      ring
    · exact (hf2_int.sub (hf_int.const_mul (2 * m)))
    · exact integrable_const _
  rw [hVar]
  have hne_f : f links₁ ≠ f links₂ := by
    intro h
    change su3WilsonActionDensity L links₁ =
      su3WilsonActionDensity L links₂ at h
    apply hne
    exact h
  have h_exists : ∃ x₀, 0 < (f x₀ - m) ^ 2 := by
    by_cases h1 : f links₁ = m
    · refine ⟨links₂, sq_pos_of_ne_zero ?_⟩
      intro h2
      exact hne_f (h1.trans h2.symm)
    · exact ⟨links₁, sq_pos_of_ne_zero (sub_ne_zero.mpr h1)⟩
  rcases h_exists with ⟨x₀, hx₀⟩
  have hg_cont : Continuous (fun x => (f x - m) ^ 2) :=
    (f.continuous.sub continuous_const).pow 2
  have hg_nonneg : ∀ x, 0 ≤ (f x - m) ^ 2 := fun x => sq_nonneg _
  exact (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all μ hg_nonneg)
    (hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mpr (by
    rw [Function.support]
    have hOpen : IsOpen {x | (f x - m) ^ 2 ≠ 0} :=
      isOpen_ne_fun hg_cont continuous_const
    exact su3_wilson_gibbs_open_pos L β hβ hOpen
      ⟨x₀, ne_of_gt hx₀⟩)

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
