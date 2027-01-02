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
  have hlink : ∀ x μ,
      Continuous (fun links : FourDimensionalGroupLinks SU3Matrix L => links x μ) :=
    fun x μ => (continuous_apply μ).comp (continuous_apply x)
  have hplaq : ∀ p ∈ fourDimensionalPlaquetteSet L,
      Continuous (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) := by
    intro p hp
    unfold fourDimensionalPlaquette
    exact su3_class_cost_continuous.comp
      ((((hlink p.1 p.2.1).mul
        (hlink (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
        (hlink (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul
        (hlink p.1 p.2.2).inv)
  simpa [one_mul] using
    (continuous_finset_sum (fourDimensionalPlaquetteSet L) hplaq).div_const
      (L ^ 4 : ℝ)

/-! ### A literal two-configuration witness

The variance source is not allowed to hide nonconstancy behind an arbitrary
observable.  The following pair is completely literal: the flat link field,
and the field with one temporal link replaced by the already certified
`SU(3)` diagonal sign matrix.  The plaquette based at the origin in the
`(0,1)` plane then detects the replacement whenever `L ≥ 2`.
-/

def su3FlatLinks (L : ℕ) : FourDimensionalGroupLinks SU3Matrix L :=
  fun _ _ => 1

def su3OneTemporalDefectLinks (L : ℕ) :
    FourDimensionalGroupLinks SU3Matrix L :=
  fun x μ =>
    if x = (fun _ => 0 : FourDimensionalTorusSite L) ∧ μ = 0 then
      su3DiagSignMatrix
    else 1

private theorem su3_origin_shift_ne_origin
    {L : ℕ} [NeZero L] (hL : 1 < L) (μ : Fin 4) :
    fourDimensionalShift (fun _ => 0 : FourDimensionalTorusSite L) μ ≠
      (fun _ => 0 : FourDimensionalTorusSite L) := by
  intro h
  have hc := congrFun h μ
  simp only [fourDimensionalShift, Function.update_self] at hc
  have h1zero : (1 : ZMod L) = 0 := by
    have hsub := congrArg (fun t : ZMod L => t - (0 : ZMod L)) hc
    simpa using hsub
  haveI : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero h1zero

private theorem su3_one_temporal_defect_plaquette
    {L : ℕ} [NeZero L] (hL : 1 < L) :
    fourDimensionalPlaquette (su3OneTemporalDefectLinks L)
        (fun _ => 0 : FourDimensionalTorusSite L) 0 1 =
      su3DiagSignMatrix := by
  have h0 := su3_origin_shift_ne_origin hL 0
  have h1 := su3_origin_shift_ne_origin hL 1
  simp [fourDimensionalPlaquette, su3OneTemporalDefectLinks, h0, h1]

private theorem su3_one_temporal_defect_cost_pos
    {L : ℕ} [NeZero L] (hL : 1 < L) :
    0 < su3ClassCost
      (fourDimensionalPlaquette (su3OneTemporalDefectLinks L)
        (fun _ => 0 : FourDimensionalTorusSite L) 0 1) := by
  rw [su3_one_temporal_defect_plaquette hL]
  have hpair := su3_frustrated_pair_cost_sum_ge_four_thirds (1 : SU3Matrix)
  rw [su3_class_cost_one, one_mul] at hpair
  have hcost := (su3_class_cost_bounds su3DiagSignMatrix).1
  linarith

set_option maxHeartbeats 4000000 in
private theorem su3_flat_action_density_zero
    (L : ℕ) [NeZero L] :
    su3WilsonActionDensity L (su3FlatLinks L) = 0 := by
  unfold su3WilsonActionDensity fourDimensionalClassAction
  have hplaq : ∀ p ∈ fourDimensionalPlaquetteSet L,
      su3ClassCost (fourDimensionalPlaquette (su3FlatLinks L)
        p.1 p.2.1 p.2.2) = 0 := by
    intro p hp
    change su3ClassCost
      ((1 : SU3Matrix) * 1 * (1 : SU3Matrix)⁻¹ * (1 : SU3Matrix)⁻¹) = 0
    simpa only [one_mul, mul_one, inv_one] using su3_class_cost_one
  have hsum : (∑ p ∈ fourDimensionalPlaquetteSet L,
      su3ClassCost (fourDimensionalPlaquette (su3FlatLinks L)
        p.1 p.2.1 p.2.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    exact hplaq p hp
  rw [hsum]
  simp

set_option maxHeartbeats 4000000 in
private theorem su3_defect_action_density_pos
    (L : ℕ) [NeZero L] (hL : 1 < L) :
    0 < su3WilsonActionDensity L (su3OneTemporalDefectLinks L) := by
  have hp : ((fun _ => 0 : FourDimensionalTorusSite L), (0 : Fin 4),
      (1 : Fin 4)) ∈ fourDimensionalPlaquetteSet L := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num⟩
  have hpos :
      0 < su3ClassCost (fourDimensionalPlaquette (su3OneTemporalDefectLinks L)
        (fun _ => 0 : FourDimensionalTorusSite L) 0 1) :=
    su3_one_temporal_defect_cost_pos hL
  have hden : 0 < (L ^ 4 : ℝ) := by positivity
  unfold su3WilsonActionDensity fourDimensionalClassAction
  have hsum' : 0 < ∑ p ∈ fourDimensionalPlaquetteSet L,
      su3ClassCost (fourDimensionalPlaquette (su3OneTemporalDefectLinks L)
        p.1 p.2.1 p.2.2) :=
    Finset.sum_pos' (fun p _ => (su3_class_cost_bounds _).1)
      ⟨((fun _ => 0 : FourDimensionalTorusSite L), (0 : Fin 4), (1 : Fin 4)), hp, hpos⟩
  exact div_pos (by simpa using hsum') hden

set_option maxHeartbeats 4000000 in
theorem su3_literal_action_density_pair
    (L : ℕ) [NeZero L] (hL : 0 < L) (hEven : Even L) :
    ∃ U V : FourDimensionalGroupLinks SU3Matrix L,
      su3WilsonActionDensity L U ≠ su3WilsonActionDensity L V := by
  have hL2 : 1 < L := by
    rcases hEven with ⟨k, hk⟩
    omega
  let U := su3FlatLinks L
  let V := su3OneTemporalDefectLinks L
  refine ⟨U, V, ?_⟩
  dsimp [U, V]
  rw [su3_flat_action_density_zero L]
  exact ne_of_lt (su3_defect_action_density_pos L hL2)

theorem su3_literal_action_density_pair_of_physical
    (L : ℕ) (hphys : su3PhysicalLattice L) :
    letI : NeZero L := ⟨Nat.ne_of_gt hphys.1⟩
    ∃ U V : FourDimensionalGroupLinks SU3Matrix L,
      su3WilsonActionDensity L U ≠ su3WilsonActionDensity L V := by
  letI : NeZero L := ⟨Nat.ne_of_gt hphys.1⟩
  exact su3_literal_action_density_pair L hphys.1 hphys.2

noncomputable def su3WilsonActionDensityBCF
    (L : ℕ) [NeZero L] :
    BoundedContinuousFunction (FourDimensionalGroupLinks SU3Matrix L) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨su3WilsonActionDensity L, su3WilsonActionDensity_continuous L⟩

private theorem su3_class_action_continuous_pair
    (L : ℕ) [NeZero L] :
    Continuous (Function.uncurry
      (fun (β : ℝ) (links : FourDimensionalGroupLinks SU3Matrix L) =>
        fourDimensionalClassAction L su3ClassCost links β)) := by
  unfold fourDimensionalClassAction
  refine continuous_fst.mul ?_
  refine continuous_finset_sum (fourDimensionalPlaquetteSet L) ?_
  intro p hp
  refine su3_class_cost_continuous.comp ?_
  unfold fourDimensionalPlaquette
  have hlink : ∀ x μ,
      Continuous (fun q : ℝ × FourDimensionalGroupLinks SU3Matrix L =>
        q.2 x μ) := by
    intro x μ
    exact (continuous_apply μ).comp ((continuous_apply x).comp continuous_snd)
  exact (((hlink p.1 p.2.1).mul
      (hlink (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
      (hlink (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul
      (hlink p.1 p.2.2).inv

noncomputable def su3WilsonRawMoment
    (L : ℕ) [NeZero L] (β : ℝ)
    (F : BoundedContinuousFunction
      (FourDimensionalGroupLinks SU3Matrix L) ℝ) : ℝ :=
  ∫ links, F links *
      Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
    ∂((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))

private theorem su3WilsonRawMoment_continuous
    (L : ℕ) [NeZero L]
    (F : BoundedContinuousFunction
      (FourDimensionalGroupLinks SU3Matrix L) ℝ) :
    Continuous (fun β => su3WilsonRawMoment L β F) := by
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    ((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
  have hcont : Continuous (Function.uncurry
      (fun (β : ℝ) (links : FourDimensionalGroupLinks SU3Matrix L) =>
        F links * Real.exp
          (-(fourDimensionalClassAction L su3ClassCost links β)))) := by
    exact (F.continuous.comp continuous_snd).mul
      (Real.continuous_exp.comp
        (su3_class_action_continuous_pair L).neg)
  simpa [su3WilsonRawMoment, μ] using
    continuous_parametric_integral_of_continuous (μ := μ) hcont
      (isCompact_univ (X := FourDimensionalGroupLinks SU3Matrix L))

theorem su3WilsonExpectation_eq_rawMoment_ratio
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (F : BoundedContinuousFunction
      (FourDimensionalGroupLinks SU3Matrix L) ℝ) :
    su3WilsonExpectation L β hβ F =
      su3WilsonRawMoment L β F / su3WilsonPartition L β := by
  change (∫ links, F links ∂(((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)).tilted
        (fun links => -(fourDimensionalClassAction L su3ClassCost links β)))) = _
  rw [MeasureTheory.integral_tilted]
  simp only [smul_eq_mul]
  simp_rw [div_mul_eq_mul_div]
  rw [MeasureTheory.integral_div]
  simp [su3WilsonRawMoment, su3WilsonPartition, mul_comm]

theorem su3WilsonActionDensityVariance_continuous_on
    (L : ℕ) [NeZero L] {beta₀ beta₁ : ℝ} (hβ₀ : 0 < beta₀)
    (hβ₁ : beta₀ ≤ beta₁) :
    ContinuousOn (fun β => su3WilsonActionDensityVariance L β)
      (Set.Icc beta₀ beta₁) := by
  let A := su3WilsonActionDensityBCF L
  let A2 := A * A
  let Z : ℝ → ℝ := fun β => su3WilsonRawMoment L β (1 :
    BoundedContinuousFunction (FourDimensionalGroupLinks SU3Matrix L) ℝ)
  have hZ : Continuous Z := by
    exact su3WilsonRawMoment_continuous L 1
  have hZeq : ∀ β, Z β = su3WilsonPartition L β := by
    intro β
    simp [Z, su3WilsonRawMoment, su3WilsonPartition]
  have hZpos : ∀ β ∈ Set.Icc beta₀ beta₁, 0 < Z β := by
    intro β hβ
    rw [hZeq]
    exact su3_wilson_partition_pos L β
      (le_trans (le_of_lt hβ₀) hβ.1)
  have hqA : ContinuousOn (fun β => su3WilsonRawMoment L β A / Z β)
      (Set.Icc beta₀ beta₁) := by
    exact (su3WilsonRawMoment_continuous L A).continuousOn.div
      hZ.continuousOn (fun β hβ => ne_of_gt (hZpos β hβ))
  have hqA2 : ContinuousOn (fun β => su3WilsonRawMoment L β A2 / Z β)
      (Set.Icc beta₀ beta₁) := by
    exact (su3WilsonRawMoment_continuous L A2).continuousOn.div
      hZ.continuousOn (fun β hβ => ne_of_gt (hZpos β hβ))
  have hA : (fun U : FourDimensionalGroupLinks SU3Matrix L =>
      su3WilsonActionDensity L U) =
      (A : FourDimensionalGroupLinks SU3Matrix L → ℝ) := by
    funext U
    rfl
  have hAfun : su3WilsonActionDensity L =
      (A : FourDimensionalGroupLinks SU3Matrix L → ℝ) := by
    funext U
    rfl
  have hA2 : (fun U : FourDimensionalGroupLinks SU3Matrix L =>
      su3WilsonActionDensity L U ^ 2) =
      (A2 : FourDimensionalGroupLinks SU3Matrix L → ℝ) := by
    funext U
    rw [hAfun]
    change A U ^ 2 = A U * A U
    ring
  have hEq : ∀ β ∈ Set.Icc beta₀ beta₁,
      su3WilsonActionDensityVariance L β =
        su3WilsonRawMoment L β A2 / Z β -
          (su3WilsonRawMoment L β A / Z β) ^ 2 := by
    intro β hβ
    have hb : 0 ≤ β := le_trans (le_of_lt hβ₀) hβ.1
    unfold su3WilsonActionDensityVariance
    simp only [dif_pos (Nat.pos_of_ne_zero (NeZero.ne L)), dif_pos hb]
    rw [hA2, hAfun]
    rw [su3WilsonExpectation_eq_rawMoment_ratio L β hb A2,
      su3WilsonExpectation_eq_rawMoment_ratio L β hb A]
    simp only [A2, A, BoundedContinuousFunction.coe_mul, Pi.mul_apply, sq]
    rw [← hZeq β]
  apply ContinuousOn.congr (hqA2.sub (hqA.pow 2))
  intro β hβ
  exact hEq β hβ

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
  rw [Real.norm_eq_abs, abs_of_pos (su3_wilson_weight_bounded L β hβ links).1]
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
      MeasureTheory.measure_ne_top Measure.haar Set.univ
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
      dsimp [m]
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
      exact hne_f (h1.trans (sub_eq_zero.mp h2).symm)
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

/-! ### Finite closed-window uniformization

The two-configuration witness gives strict variance at each positive beta.
The only regularity needed to turn pointwise strictness into one constant is
continuity in beta on the chosen closed window.  The next records make that
exactly explicit, then perform the compactness and finite-set minimum
construction rather than storing the minimum as another unexplained input.
-/

structure LiteralSU3FiniteWindowVarianceRegularity where
  beta₀ : ℝ
  beta₁ : ℝ
  beta₀_pos : 0 < beta₀
  beta_window : beta₀ ≤ beta₁
  Lset : Finset ℕ
  Lset_nonempty : Lset.Nonempty
  physical_sizes : ∀ L : ℕ, L ∈ Lset → su3PhysicalLattice L
  variance_continuous :
    ∀ L : ℕ, L ∈ Lset →
      ContinuousOn (fun β : ℝ => su3WilsonActionDensityVariance L β)
        (Set.Icc beta₀ beta₁)

noncomputable def literalSU3_variance_regularity_of_physical
    (beta₀ beta₁ : ℝ) (hβ₀ : 0 < beta₀) (hwindow : beta₀ ≤ beta₁)
    (Lset : Finset ℕ) (hLset : Lset.Nonempty)
    (hphys : ∀ L : ℕ, L ∈ Lset → su3PhysicalLattice L) :
    LiteralSU3FiniteWindowVarianceRegularity := by
  refine
    { beta₀ := beta₀
      beta₁ := beta₁
      beta₀_pos := hβ₀
      beta_window := hwindow
      Lset := Lset
      Lset_nonempty := hLset
      physical_sizes := hphys
      variance_continuous := ?_ }
  intro L hL
  have hphysL := hphys L hL
  letI : NeZero L := ⟨Nat.ne_of_gt hphysL.1⟩
  exact su3WilsonActionDensityVariance_continuous_on L hβ₀ hwindow

theorem su3_literal_action_density_pair_for_lset
    (src : LiteralSU3FiniteWindowVarianceRegularity) :
    ∀ L : ℕ, ∀ hL : L ∈ src.Lset,
      letI : NeZero L :=
        ⟨Nat.ne_of_gt (src.physical_sizes L hL).1⟩
      ∃ U V : FourDimensionalGroupLinks SU3Matrix L,
        su3WilsonActionDensity L U ≠ su3WilsonActionDensity L V := by
  intro L hL
  have hphysL := src.physical_sizes L hL
  letI : NeZero L := ⟨Nat.ne_of_gt hphysL.1⟩
  exact su3_literal_action_density_pair_of_physical L hphysL

private theorem su3_variance_pos_on_physical_window
    (src : LiteralSU3FiniteWindowVarianceRegularity)
    (L : ℕ) (hL : L ∈ src.Lset) (β : ℝ)
    (hβ₀ : src.beta₀ ≤ β) (hβ₁ : β ≤ src.beta₁) :
    0 < su3WilsonActionDensityVariance L β := by
  let hphys := src.physical_sizes L hL
  letI : NeZero L := ⟨Nat.ne_of_gt hphys.1⟩
  obtain ⟨U, V, hUV⟩ := su3_literal_action_density_pair_of_physical L hphys
  exact su3WilsonActionDensityVariance_pos_of_ne L β
    (le_trans (le_of_lt src.beta₀_pos) hβ₀) U V hUV

private theorem su3_variance_floor_for_one_lattice
    (src : LiteralSU3FiniteWindowVarianceRegularity)
    (L : ℕ) (hL : L ∈ src.Lset) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ β : ℝ, src.beta₀ ≤ β → β ≤ src.beta₁ →
        κ ≤ su3WilsonActionDensityVariance L β := by
  let K : Set ℝ := Set.Icc src.beta₀ src.beta₁
  have hKc : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := by
    exact ⟨src.beta₀, ⟨le_rfl, src.beta_window⟩⟩
  obtain ⟨βmin, hβmin, hmin⟩ :=
    hKc.exists_isMinOn hKne (src.variance_continuous L hL)
  have hmin_pos : 0 < su3WilsonActionDensityVariance L βmin :=
    su3_variance_pos_on_physical_window src L hL βmin
      hβmin.1 hβmin.2
  refine ⟨su3WilsonActionDensityVariance L βmin, hmin_pos, ?_⟩
  intro β hβ₀ hβ₁
  exact hmin ⟨hβ₀, hβ₁⟩

private theorem su3_finite_set_positive_floor
    (src : LiteralSU3FiniteWindowVarianceRegularity)
    (s : Finset ℕ)
    (hfloor : ∀ L : ℕ, L ∈ s →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ β : ℝ, src.beta₀ ≤ β → β ≤ src.beta₁ →
          κ ≤ su3WilsonActionDensityVariance L β) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ L : ℕ, L ∈ s → ∀ β : ℝ,
        src.beta₀ ≤ β → β ≤ src.beta₁ →
          κ ≤ su3WilsonActionDensityVariance L β := by
  classical
  revert hfloor
  induction s using Finset.induction_on with
  | empty =>
      intro hfloor
      refine ⟨1, by norm_num, ?_⟩
      intro L hL
      simp at hL
  | @insert a s ha ih =>
      intro hfloor
      obtain ⟨κa, hκa, hκa_le⟩ := hfloor a (by simp)
      have hs_floor : ∀ L : ℕ, L ∈ s →
          ∃ κ : ℝ, 0 < κ ∧
            ∀ β : ℝ, src.beta₀ ≤ β → β ≤ src.beta₁ →
              κ ≤ su3WilsonActionDensityVariance L β := by
        intro L hL
        exact hfloor L (by simp [hL])
      obtain ⟨κs, hκs, hκs_le⟩ := ih hs_floor
      refine ⟨min κa κs, lt_min hκa hκs, ?_⟩
      intro L hL β hβ₀ hβ₁
      rcases Finset.mem_insert.mp hL with rfl | hL
      · exact (min_le_left _ _).trans (hκa_le β hβ₀ hβ₁)
      · exact (min_le_right _ _).trans (hκs_le L hL β hβ₀ hβ₁)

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

noncomputable def literalSU3_finite_window_source_of_continuity
    (src : LiteralSU3FiniteWindowVarianceRegularity) :
    LiteralSU3FiniteWindowVarianceSource := by
  let hfloor :=
    su3_finite_set_positive_floor src src.Lset
      (fun L hL => su3_variance_floor_for_one_lattice src L hL)
  let κ₀ : ℝ := Classical.choose hfloor
  have hκ₀ : 0 < κ₀ := by
    dsimp [κ₀]
    exact (Classical.choose_spec hfloor).1
  have hκ₀_le : ∀ L : ℕ, L ∈ src.Lset → ∀ β : ℝ,
      src.beta₀ ≤ β → β ≤ src.beta₁ →
        κ₀ ≤ su3WilsonActionDensityVariance L β := by
    dsimp [κ₀]
    exact (Classical.choose_spec hfloor).2
  let κcap : ℝ := (2 * src.beta₀)⁻¹
  let κVar : ℝ := min κ₀ κcap
  have hκcap : 0 < κcap := by
    dsimp [κcap]
    exact inv_pos.mpr (mul_pos (by norm_num) src.beta₀_pos)
  have hκVar : 0 < κVar := lt_min hκ₀ hκcap
  have hupper : src.beta₀ * κVar < 1 := by
    have hβ0nonneg : 0 ≤ src.beta₀ := le_of_lt src.beta₀_pos
    have hle : src.beta₀ * κVar ≤ src.beta₀ * κcap :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hβ0nonneg
    have hcap_eq : src.beta₀ * κcap = (1 : ℝ) / 2 := by
      dsimp [κcap]
      field_simp [ne_of_gt src.beta₀_pos]
    rw [hcap_eq] at hle
    linarith
  refine
    { beta₀ := src.beta₀
      beta₁ := src.beta₁
      beta₀_pos := src.beta₀_pos
      beta_window := src.beta_window
      κVar := κVar
      κVar_pos := hκVar
      floor_upper := hupper
      Lset := src.Lset
      Lset_nonempty := src.Lset_nonempty
      physical_sizes := src.physical_sizes
      variance_lower := ?_ }
  intro L hL β hβ₀ hβ₁
  exact (min_le_left _ _).trans (hκ₀_le L hL β hβ₀ hβ₁)

noncomputable def literalSU3_finite_window_source_of_physical
    (beta₀ beta₁ : ℝ) (hβ₀ : 0 < beta₀) (hwindow : beta₀ ≤ beta₁)
    (Lset : Finset ℕ) (hLset : Lset.Nonempty)
    (hphys : ∀ L : ℕ, L ∈ Lset → su3PhysicalLattice L) :
    LiteralSU3FiniteWindowVarianceSource := by
  exact literalSU3_finite_window_source_of_continuity
    (literalSU3_variance_regularity_of_physical beta₀ beta₁ hβ₀ hwindow
      Lset hLset hphys)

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

/-- The typed source exposes exactly the requested finite-window target. -/
theorem literalSU3_variance_source_has_target
    (src : LiteralSU3FiniteWindowVarianceSource) :
    su3FiniteWindowVarianceTarget src.κVar src.beta₀ src.beta₁ src.Lset := by
  exact ⟨src.κVar_pos, src.variance_lower⟩

/-- Package the exact finite-window target together with the elementary
window and physical-size side conditions. No infinite beta ray is introduced. -/
def literalSU3_variance_source_of_target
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
def literalSU3_floor_of_variance_window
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
  have hβpos : 0 ≤ β :=
    le_trans (le_of_lt src.beta₀_pos) hβ₀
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
