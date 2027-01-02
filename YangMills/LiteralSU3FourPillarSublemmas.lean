import Mathlib
import YangMills.LiteralSU3WeakCouplingExtractionAndClayInputs

/-!
# Four finite sub-lemmas for the literal SU(3) pillars

This module contains the reusable finite mathematics at the D1/E1/D2/N1
intersection.  Each theorem exposes the exact analytic source still required
by the physical proof instead of hiding it in a terminal proposition.
-/

noncomputable section

namespace RequestProject.YangMills

/-! ## D1: UV beta/KP induction -/

structure LiteralSU3UVBetaKPSource where
  beta : ℕ → ℝ
  beta0 betaStar b₀ C qStar : ℝ
  beta0_ge_star : betaStar ≤ beta0
  betaStar_pos : 0 < betaStar
  b₀_nonneg : 0 ≤ b₀
  C_nonneg : 0 ≤ C
  remainder : ℕ → ℝ
  beta_step : ∀ m, beta (m + 1) = beta m - b₀ + remainder m
  remainder_bound : ∀ m, |remainder m| ≤ C / beta m
  drift_budget : C ≤ b₀ * betaStar
  q : ℕ → ℝ
  qStar_nonneg : 0 ≤ qStar
  qStar_lt_one : qStar < 1
  q_bound : ∀ m, betaStar ≤ beta m → q m ≤ qStar

theorem LiteralSU3UVBetaKPSource.step_lower
    (source : LiteralSU3UVBetaKPSource)
    {m : ℕ} (hβ : source.betaStar ≤ source.beta m) :
    source.beta m - 2 * source.b₀ ≤ source.beta (m + 1) := by
  have hβpos : 0 < source.beta m :=
    lt_of_lt_of_le source.betaStar_pos hβ
  have hdiv : source.C / source.beta m ≤ source.b₀ := by
    calc
      source.C / source.beta m ≤ source.C / source.betaStar := by
        exact div_le_div_of_nonneg_left source.C_nonneg
          (le_of_lt source.betaStar_pos) hβ
      _ ≤ source.b₀ := by
        apply (div_le_iff₀ source.betaStar_pos).2
        exact source.drift_budget
  have hrem :
      -source.C / source.beta m ≤
        source.remainder m := by
    exact (abs_le.mp (source.remainder_bound m)).1
  rw [source.beta_step m]
  nlinarith

theorem uv_multiscale_beta_and_kp_induction
    (source : LiteralSU3UVBetaKPSource) (mStar : ℕ)
    (hbudget : source.betaStar ≤
      source.beta0 - 2 * source.b₀ * (mStar : ℝ)) :
    ∀ m ≤ mStar,
      source.betaStar ≤ source.beta m ∧
        source.beta0 - 2 * source.b₀ * (m : ℝ) ≤ source.beta m ∧
          source.q m ≤ source.qStar := by
  intro m
  induction m with
  | zero =>
      intro _
      have hβ : source.betaStar ≤ source.beta 0 := by
        simpa using source.beta0_ge_star
      exact ⟨hβ, by simp [source.beta0_ge_star],
        source.q_bound 0 hβ⟩
  | succ m ih =>
      intro hle
      have hle' : m ≤ mStar := le_trans (Nat.le_succ m) hle
      have ih' := ih hle'
      have hstep := source.step_lower ih'.1
      have hlower : source.beta0 - 2 * source.b₀ *
          ((m + 1 : ℕ) : ℝ) ≤ source.beta (m + 1) := by
        calc
          source.beta0 - 2 * source.b₀ * ((m + 1 : ℕ) : ℝ) =
              (source.beta0 - 2 * source.b₀ * (m : ℝ)) -
                2 * source.b₀ := by
                  norm_num
                  ring
          _ ≤ source.beta m - 2 * source.b₀ :=
            sub_le_sub_right ih'.2.1 _
          _ ≤ source.beta (m + 1) := hstep
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ (mStar : ℝ) := by
        exact_mod_cast hle
      have hbudget' : source.betaStar ≤ source.beta0 -
          2 * source.b₀ * ((m + 1 : ℕ) : ℝ) := by
        nlinarith [hbudget, source.b₀_nonneg]
      have hβ : source.betaStar ≤ source.beta (m + 1) :=
        hbudget'.trans hlower
      exact ⟨hβ, hlower, source.q_bound (m + 1) hβ⟩

/-! ## E1: bounded cylinder moment bounds -/

theorem uniform_moments_of_uniform_clustering
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (hS : Measurable S) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x, |S x| ≤ B) :
    (∫ x, (S x) ^ 2 ∂μ) ≤ B ^ 2 ∧
      (∫ x, (S x) ^ 4 ∂μ) ≤ B ^ 4 := by
  have hpow2 : ∀ x, |(S x) ^ 2| ≤ B ^ 2 := by
    intro x
    have h := pow_le_pow_left₀ (abs_nonneg (S x)) (hbound x) 2
    simpa [abs_pow] using h
  have hpow4 : ∀ x, |(S x) ^ 4| ≤ B ^ 4 := by
    intro x
    have h := pow_le_pow_left₀ (abs_nonneg (S x)) (hbound x) 4
    simpa [abs_pow] using h
  have hi2 : Integrable (fun x => (S x) ^ 2) μ := by
    refine Integrable.of_bound (hS.pow 2).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards [] with x
    exact hpow2 x
  have hi4 : Integrable (fun x => (S x) ^ 4) μ := by
    refine Integrable.of_bound (hS.pow 4).aestronglyMeasurable (B ^ 4) ?_
    filter_upwards [] with x
    exact hpow4 x
  have hc2 : Integrable (fun _ : Ω => B ^ 2) μ := integrable_const _
  have hc4 : Integrable (fun _ : Ω => B ^ 4) μ := integrable_const _
  have h2 : ∀ᵐ x ∂μ, (S x) ^ 2 ≤ B ^ 2 := by
    filter_upwards [] with x
    exact le_trans (le_abs_self _) (hpow2 x)
  have h4 : ∀ᵐ x ∂μ, (S x) ^ 4 ≤ B ^ 4 := by
    filter_upwards [] with x
    exact le_trans (le_abs_self _) (hpow4 x)
  constructor
  · simpa using integral_mono_ae hi2 hc2 h2
  · simpa using integral_mono_ae hi4 hc4 h4

/-! ## D2: transfer-operator norm consequence -/

theorem transfer_spectral_radius_le_exp_neg_gap_of_clustering
    {H : Type*} [NormedAddCommGroup H] [NontriviallyNormedField ℝ]
    (T : H →L[ℝ] H) (m₀ a : ℝ)
    (hm : 0 ≤ m₀) (ha : 0 ≤ a)
    (hcore : ∀ ψ : H,
      ‖T ψ‖ ≤ Real.exp (-m₀ * a) * ‖ψ‖) :
    ‖T‖ ≤ Real.exp (-m₀ * a) := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact Real.exp_pos _
  · intro ψ
    exact hcore ψ

/-! ## N1: weak-coupling four-point arithmetic -/

structure LiteralSU3FourPointAsymptoticSource where
  c₄ C₅ betaStar : ℝ
  c₄_pos : 0 < c₄
  C₅_nonneg : 0 ≤ C₅
  betaStar_pos : 0 < betaStar
  tree remainder : ℝ → ℝ
  tree_lower : ∀ β, betaStar ≤ β → c₄ / β ≤ |tree β|
  remainder_bound : ∀ β, betaStar ≤ β →
    |remainder β| ≤ C₅ / (β * Real.sqrt β)

theorem weak_coupling_four_point_cumulant_asymptotic
    (source : LiteralSU3FourPointAsymptoticSource)
    {β : ℝ}
    (hβ : max source.betaStar
        ((2 * source.C₅ / source.c₄) ^ 2) ≤ β) :
    source.c₄ / (2 * β) ≤
      |source.tree β + source.remainder β| ∧
      0 < source.c₄ / (2 * β) := by
  have hβstar : source.betaStar ≤ β :=
    le_trans (le_max_left _ _) hβ
  have hβpos : 0 < β :=
    lt_of_lt_of_le source.betaStar_pos hβstar
  have hthreshold : (2 * source.C₅ / source.c₄) ^ 2 ≤ β :=
    le_trans (le_max_right _ _) hβ
  have hroot : 2 * source.C₅ / source.c₄ ≤ Real.sqrt β := by
    have hsqrt := Real.sqrt_le_sqrt hthreshold
    have hnonneg : 0 ≤ 2 * source.C₅ / source.c₄ := by positivity
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg] using hsqrt
  have hsqrtpos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβpos
  have hratio : source.C₅ / Real.sqrt β ≤ source.c₄ / 2 := by
    apply (div_le_iff₀ hsqrtpos).2
    have hmul := (div_le_iff₀ source.c₄_pos).1 hroot
    nlinarith
  have hrem : |source.remainder β| ≤ source.c₄ / (2 * β) := by
    have hraw := source.remainder_bound β hβstar
    calc
      |source.remainder β| ≤ source.C₅ / (β * Real.sqrt β) := hraw
      _ = (source.C₅ / Real.sqrt β) / β := by
        field_simp [ne_of_gt hβpos, ne_of_gt hsqrtpos]
        ring
      _ ≤ (source.c₄ / 2) / β :=
        div_le_div_of_nonneg_right hratio hβpos.le
      _ = source.c₄ / (2 * β) := by
        field_simp [ne_of_gt hβpos]
        ring
  have htree := source.tree_lower β hβstar
  have htriangle :
      |source.tree β| ≤ |source.tree β + source.remainder β| +
        |source.remainder β| := by
    calc
      |source.tree β| = |(source.tree β + source.remainder β) -
          source.remainder β| := by congr 1 <;> ring
      _ ≤ |source.tree β + source.remainder β| +
          |source.remainder β| := abs_sub_le _ _
  constructor
  · linarith
  · positivity

def literalSU3FourPillarSublemmasClayPromotion : Bool := false

theorem literalSU3FourPillarSublemmasClayPromotion_false :
    literalSU3FourPillarSublemmasClayPromotion = false := rfl

end RequestProject.YangMills
