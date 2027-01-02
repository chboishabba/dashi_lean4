import Mathlib
import YangMills.LiteralSU3FourPillarSublemmas

/-!
# Same-object welds for the four SU(3) pillar sub-lemmas

The records here attach the generic finite theorems to their upstream
producers.  Every field is source-native: a Wilson coefficient, a dense-core
operator extension, or the tree/remainder expansion must be supplied by the
corresponding physical construction.
-/

noncomputable section

namespace RequestProject.YangMills

/-! ## D1: extraction source to UV induction source -/

structure LiteralSU3WeakCouplingUVWeldSource where
  beta : ℕ → ℝ
  beta0 betaStar b₀ qStar : ℝ
  beta0_ge_star : betaStar ≤ beta0
  betaStar_pos : 0 < betaStar
  b₀_nonneg : 0 ≤ b₀
  remainder : ℕ → ℝ
  beta_step : ∀ m, beta (m + 1) = beta m - b₀ + remainder m
  beta_nonneg : ∀ m, 0 ≤ beta m
  beta_ge_star : ∀ m, betaStar ≤ beta m
  extraction : ℕ → LiteralSU3CoarsePlaquetteExtractionSource
  scale : ℕ → LiteralSU3WeakCouplingErrorScaleSource
  extraction_error : ∀ m,
    (extraction m).normalizedCollarError ≤
      (scale m).normalizedError (beta m)
  remainder_eq : ∀ m, remainder m = (extraction m).remainder
  Cproj : ℝ
  Cerror : ℝ
  Cproj_nonneg : 0 ≤ Cproj
  Cerror_nonneg : 0 ≤ Cerror
  Cproj_bound : ∀ m, (extraction m).Cproj ≤ Cproj
  Cerror_bound : ∀ m, (scale m).Cerror ≤ Cerror
  drift_budget : 2 * Cproj * Cerror ≤ b₀ * betaStar
  q : ℕ → ℝ
  qStar_nonneg : 0 ≤ qStar
  qStar_lt_one : qStar < 1
  q_bound : ∀ m, betaStar ≤ beta m → q m ≤ qStar

def LiteralSU3WeakCouplingUVWeldSource.toUVSource
    (source : LiteralSU3WeakCouplingUVWeldSource) :
    LiteralSU3UVBetaKPSource :=
  { beta := source.beta
    beta0 := source.beta0
    betaStar := source.betaStar
    b₀ := source.b₀
    C := 2 * source.Cproj * source.Cerror
    qStar := source.qStar
    beta0_ge_star := source.beta0_ge_star
    betaStar_pos := source.betaStar_pos
    b₀_nonneg := source.b₀_nonneg
    C_nonneg :=
      mul_nonneg (mul_nonneg (by norm_num) source.Cproj_nonneg)
        source.Cerror_nonneg
    remainder := source.remainder
    beta_step := source.beta_step
    remainder_bound := by
      intro m
      have h := (source.extraction m).remainder_bound_of_error_scale
        (source.scale m) (source.beta_ge_star m)
        (source.extraction_error m)
      rw [source.remainder_eq m] at h
      have hcoef : 2 * (source.extraction m).Cproj *
          (source.scale m).Cerror ≤
          2 * source.Cproj * source.Cerror := by
        calc
          2 * (source.extraction m).Cproj * (source.scale m).Cerror ≤
              2 * source.Cproj * (source.scale m).Cerror := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (source.Cproj_bound m) (by norm_num))
              ((source.scale m).Cerror_nonneg)
          _ ≤ 2 * source.Cproj * source.Cerror := by
            exact mul_le_mul_of_nonneg_left (source.Cerror_bound m)
              (by positivity)
      exact h.trans (div_le_div_of_nonneg_right hcoef
        (le_of_lt (lt_of_lt_of_le source.betaStar_pos
          (source.beta_ge_star m))))
    drift_budget := source.drift_budget
    q := source.q
    qStar_nonneg := source.qStar_nonneg
    qStar_lt_one := source.qStar_lt_one
    q_bound := source.q_bound }

theorem uv_multiscale_of_weakCouplingExtraction
    (source : LiteralSU3WeakCouplingUVWeldSource) (mStar : ℕ)
    (hbudget : source.betaStar ≤
      source.beta0 - 2 * source.b₀ * (mStar : ℝ)) :
    ∀ m ≤ mStar,
      source.betaStar ≤ source.beta m ∧
        source.beta0 - 2 * source.b₀ * (m : ℝ) ≤ source.beta m ∧
          source.q m ≤ source.qStar := by
  exact uv_multiscale_beta_and_kp_induction source.toUVSource mStar hbudget

/-! ## E1: literal bounded Wilson plaquette sums -/

structure LiteralSU3WilsonPlaquetteSumSource
    (Ω I : Type*) [MeasurableSpace Ω] [Fintype I] where
  coefficients : I → ℝ
  plaquette : I → Ω → SU3Matrix
  measurable_plaquette : ∀ i, Measurable (plaquette i)

def LiteralSU3WilsonPlaquetteSumSource.observable
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (source : LiteralSU3WilsonPlaquetteSumSource Ω I) (x : Ω) : ℝ :=
  ∑ i, source.coefficients i *
    literalSU3CoarsePlaquetteObservable (source.plaquette i x)

def LiteralSU3WilsonPlaquetteSumSource.coefficientMass
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (source : LiteralSU3WilsonPlaquetteSumSource Ω I) : ℝ :=
  2 * ∑ i, |source.coefficients i|

theorem LiteralSU3WilsonPlaquetteSumSource.observable_measurable
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (source : LiteralSU3WilsonPlaquetteSumSource Ω I) :
    Measurable source.observable := by
  unfold LiteralSU3WilsonPlaquetteSumSource.observable
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.mul
      (su3_class_cost_measurable.comp (source.measurable_plaquette i)))

theorem LiteralSU3WilsonPlaquetteSumSource.observable_abs_le
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (source : LiteralSU3WilsonPlaquetteSumSource Ω I) (x : Ω) :
    |source.observable x| ≤ source.coefficientMass := by
  unfold LiteralSU3WilsonPlaquetteSumSource.observable
    LiteralSU3WilsonPlaquetteSumSource.coefficientMass
  calc
    |∑ i, source.coefficients i *
        literalSU3CoarsePlaquetteObservable (source.plaquette i x)| ≤
        ∑ i, |source.coefficients i *
          literalSU3CoarsePlaquetteObservable (source.plaquette i x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * |source.coefficients i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      calc
        |source.coefficients i| *
            |literalSU3CoarsePlaquetteObservable (source.plaquette i x)| ≤
            |source.coefficients i| * 2 := by
              exact mul_le_mul_of_nonneg_left
                (literalSU3CoarsePlaquetteObservable_abs_le_two _)
                (abs_nonneg _)
        _ = 2 * |source.coefficients i| := by ring
    _ = 2 * ∑ i, |source.coefficients i| := by
      rw [Finset.mul_sum]

theorem literalSU3Wilson_uniform_plaquette_moments
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (source : LiteralSU3WilsonPlaquetteSumSource Ω I) :
    (∫ x, (source.observable x) ^ 2 ∂μ) ≤
        source.coefficientMass ^ 2 ∧
      (∫ x, (source.observable x) ^ 4 ∂μ) ≤
        source.coefficientMass ^ 4 := by
  exact uniform_moments_of_uniform_clustering μ source.observable
    source.observable_measurable source.coefficientMass (by positivity)
    source.observable_abs_le

/-! ## D2: explicit dense-core extension boundary -/

structure LiteralSU3TwoPointDecayExtensionSource (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  T : H →L[ℝ] H
  m₀ a : ℝ
  m₀_nonneg : 0 ≤ m₀
  a_nonneg : 0 ≤ a
  denseCore : Set H
  denseCore_dense : Dense denseCore
  twoPointDecay : ∀ ψ ∈ denseCore, ∀ n : ℕ,
    |⟪ψ, (T ^ n) ψ⟫_ℝ| ≤
      ‖ψ‖ * ‖ψ‖ * Real.exp (-m₀ * (n : ℝ) * a)
  selfAdjoint_inner : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ
  positive_inner : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ

theorem core_bound_of_twoPointDecay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3TwoPointDecayExtensionSource H)
    {ψ : H} (hψ : ψ ∈ source.denseCore) :
    ‖source.T ψ‖ ≤ Real.exp (-source.m₀ * source.a) * ‖ψ‖ := by
  have hdecay := source.twoPointDecay ψ hψ 2
  have hnorm :
      ‖source.T ψ‖ ^ 2 = ⟪ψ, (source.T ^ 2) ψ⟫_ℝ := by
    calc
      ‖source.T ψ‖ ^ 2 = ⟪source.T ψ, source.T ψ⟫_ℝ :=
        (real_inner_self_eq_norm_sq (source.T ψ)).symm
      _ = ⟪ψ, source.T (source.T ψ)⟫_ℝ :=
        source.selfAdjoint_inner ψ (source.T ψ)
      _ = ⟪ψ, (source.T ^ 2) ψ⟫_ℝ := by
        simp [pow_two]
  have hsq :
      ‖source.T ψ‖ ^ 2 ≤
        (Real.exp (-source.m₀ * source.a) * ‖ψ‖) ^ 2 := by
    calc
      ‖source.T ψ‖ ^ 2 = ⟪ψ, (source.T ^ 2) ψ⟫_ℝ := hnorm
      _ ≤ |⟪ψ, (source.T ^ 2) ψ⟫_ℝ| := le_abs_self _
      _ ≤ ‖ψ‖ * ‖ψ‖ *
          Real.exp (-source.m₀ * (2 : ℝ) * source.a) := hdecay
      _ = ‖ψ‖ ^ 2 * Real.exp
          ((-source.m₀ * source.a) + (-source.m₀ * source.a)) := by
        rw [show -source.m₀ * (2 : ℝ) * source.a =
          (-source.m₀ * source.a) + (-source.m₀ * source.a) by ring]
        ring
      _ = (Real.exp (-source.m₀ * source.a) * ‖ψ‖) ^ 2 := by
        rw [Real.exp_add]
        ring
  have hleft : 0 ≤ ‖source.T ψ‖ := norm_nonneg _
  have hright : 0 ≤ Real.exp (-source.m₀ * source.a) * ‖ψ‖ :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (norm_nonneg _)
  nlinarith

theorem dense_core_bound_extends
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3TwoPointDecayExtensionSource H)
    (hcore : ∀ ψ ∈ source.denseCore,
      ‖source.T ψ‖ ≤ Real.exp (-source.m₀ * source.a) * ‖ψ‖) :
    ∀ ψ : H, ‖source.T ψ‖ ≤ Real.exp (-source.m₀ * source.a) * ‖ψ‖ := by
  let C : Set H :=
    {ψ | ‖source.T ψ‖ ≤ Real.exp (-source.m₀ * source.a) * ‖ψ‖}
  have hclosed : IsClosed C := by
    apply isClosed_le
    · exact source.T.continuous.norm
    · exact continuous_const.mul continuous_norm
  have hclosure : closure source.denseCore ⊆ C := by
    apply hclosed.closure_subset
    intro ψ hψ
    exact hcore ψ hψ
  intro ψ
  have hψ : ψ ∈ closure source.denseCore := by
    rw [source.denseCore_dense.closure_eq]
    exact Set.mem_univ ψ
  exact hclosure hψ

theorem opNorm_le_exp_of_twoPoint_exp_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3TwoPointDecayExtensionSource H) :
    ‖source.T‖ ≤ Real.exp (-source.m₀ * source.a) := by
  have hcore : ∀ ψ ∈ source.denseCore,
      ‖source.T ψ‖ ≤ Real.exp (-source.m₀ * source.a) * ‖ψ‖ := by
    intro ψ hψ
    exact core_bound_of_twoPointDecay source hψ
  have hext := dense_core_bound_extends source hcore
  exact transfer_spectral_radius_le_exp_neg_gap_of_clustering source.T
    source.m₀ source.a source.m₀_nonneg source.a_nonneg
    hext

/-! ## N1: structure-constant coefficient weld -/

structure LiteralSU3StructureConstantWitness where
  f123 : ℝ
  f123_eq_one : f123 = 1

def LiteralSU3StructureConstantWitness.c₄
    (source : LiteralSU3StructureConstantWitness) : ℝ :=
  source.f123 ^ 2

theorem su3_tree_fourPoint_c4_pos
    (source : LiteralSU3StructureConstantWitness) :
    0 < source.c₄ := by
  unfold LiteralSU3StructureConstantWitness.c₄
  rw [source.f123_eq_one]
  norm_num

def LiteralSU3StructureConstantWitness.toFourPointSource
    (source : LiteralSU3StructureConstantWitness)
    (C₅ betaStar : ℝ) (tree remainder : ℝ → ℝ)
    (hC₅ : 0 ≤ C₅) (hβ : 0 < betaStar)
    (htree : ∀ β, betaStar ≤ β →
      source.c₄ / β ≤ |tree β|)
    (hrem : ∀ β, betaStar ≤ β →
      |remainder β| ≤ C₅ / (β * Real.sqrt β)) :
    LiteralSU3FourPointAsymptoticSource :=
  { c₄ := source.c₄
    C₅ := C₅
    betaStar := betaStar
    c₄_pos := su3_tree_fourPoint_c4_pos source
    C₅_nonneg := hC₅
    betaStar_pos := hβ
    tree := tree
    remainder := remainder
    tree_lower := htree
    remainder_bound := hrem }

theorem su3_tree_fourPoint_lower_bound
    (source : LiteralSU3StructureConstantWitness)
    (C₅ betaStar : ℝ) (tree remainder : ℝ → ℝ)
    (hC₅ : 0 ≤ C₅) (hβ : 0 < betaStar)
    (htree : ∀ β, betaStar ≤ β →
      source.c₄ / β ≤ |tree β|)
    (hrem : ∀ β, betaStar ≤ β →
      |remainder β| ≤ C₅ / (β * Real.sqrt β))
    {β : ℝ}
    (hlarge : max betaStar ((2 * C₅ / source.c₄) ^ 2) ≤ β) :
    source.c₄ / (2 * β) ≤ |tree β + remainder β| ∧
      0 < source.c₄ / (2 * β) := by
  exact weak_coupling_four_point_cumulant_asymptotic
    (source.toFourPointSource C₅ betaStar tree remainder hC₅ hβ htree hrem)
    hlarge

def literalSU3FourPillarWeldsClayPromotion : Bool := false

theorem literalSU3FourPillarWeldsClayPromotion_false :
    literalSU3FourPillarWeldsClayPromotion = false := rfl

end RequestProject.YangMills
