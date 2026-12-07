import Synthesis.MillenniumBSDOriginalSignedMellinMomentOrientationWeldExact
import Synthesis.MillenniumBSDOriginalTwoCrossingAllDegreeSignPropagationExact

/-! Integrate the exact signed polynomial against a real signed density,
on a measure space with the actual crossing coordinate. Integrability
and strict positive measure are explicit analytic hypotheses, not
claims about the selected modular L-function. -/
namespace DASHI.BSD.SignedCrossing
open MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

def sourceMoment (μ : Measure Ω) (x f : Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ t, f t * (x t)^n ∂μ

theorem sourceMoment_defect_integral (μ : Measure Ω)
    (x f : Ω → ℝ) (a b : ℝ) (n : ℕ)
    (hi : ∀ j : ℕ, Integrable (fun t => f t * (x t)^j) μ) :
    originalCrossingMomentDefect a b (sourceMoment μ x f) n =
      ∫ t, f t * signedPolynomial a b (x t) n ∂μ := by
  have h0 := hi 0
  have h1 := (hi (n+1)).const_mul (h a b (n+1))
  have h2 := (hi (n+2)).const_mul (h a b n)
  have h3 := h0.const_mul ((a*b)^(n+1))
  have he : (fun t => f t * signedPolynomial a b (x t) n) =
      (fun t => h a b n * (f t * (x t)^(n+2)) -
        h a b (n+1) * (f t * (x t)^(n+1)) +
        (a*b)^(n+1) * (f t * (x t)^0)) := by
    funext t
    unfold signedPolynomial
    simp only [pow_zero, mul_one]
    ring
  rw [he, integral_add (h2.sub h1) h3, integral_sub h2 h1]
  simp only [integral_const_mul, originalCrossingMomentDefect, sourceMoment]

theorem sourceMoment_defect_nonnegative (μ : Measure Ω)
    (x f : Ω → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ᵐ t ∂μ, 0 ≤ x t)
    (hs : ∀ᵐ t ∂μ, 0 ≤ f t * (x t-a) * (x t-b))
    (hi : ∀ j : ℕ, Integrable (fun t => f t * (x t)^j) μ)
    (n : ℕ) :
    0 ≤ originalCrossingMomentDefect a b (sourceMoment μ x f) n := by
  rw [sourceMoment_defect_integral μ x f a b n hi]
  apply integral_nonneg_of_ae
  filter_upwards [hx, hs] with t hxt hst
  exact density_times_signedPolynomial_nonneg ha hb hxt
    (by convert hst using 1 <;> ring) n

/-- Strictness is supplied by positive measure of the original signed
crossing geometry, not by a pointwise witness on a null set. -/
theorem sourceMoment_defect_positive (μ : Measure Ω)
    (x f : Ω → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ᵐ t ∂μ, 0 ≤ x t)
    (hs : ∀ᵐ t ∂μ, 0 ≤ f t * (x t-a) * (x t-b))
    (hpos : μ {t | 0 < f t * (x t-a) * (x t-b)} ≠ 0)
    (hi : ∀ j : ℕ, Integrable (fun t => f t * (x t)^j) μ)
    (n : ℕ) :
    0 < originalCrossingMomentDefect a b (sourceMoment μ x f) n := by
  let g : Ω → ℝ := fun t => f t * signedPolynomial a b (x t) n
  have he : g = (fun t => h a b n * (f t * (x t)^(n+2)) -
        h a b (n+1) * (f t * (x t)^(n+1)) +
        (a*b)^(n+1) * (f t * (x t)^0)) := by
    funext t
    dsimp [g, signedPolynomial]
    ring
  have hg : Integrable g μ := by
    rw [he]
    exact (((hi (n+2)).const_mul (h a b n)).sub
      ((hi (n+1)).const_mul (h a b (n+1)))).add
      ((hi 0).const_mul ((a*b)^(n+1)))
  have hgn : 0 ≤ᵐ[μ] g := by
    filter_upwards [hx, hs] with t ht hst
    exact density_times_signedPolynomial_nonneg ha hb ht
      (by convert hst using 1 <;> ring) n
  -- Every positive source crossing stays positive on the a.e. positive
  -- coordinate cone, so a null support would contradict hpos.
  have hgp : 0 < μ (Function.support g) := by
    by_contra hn
    have hz : μ (Function.support g) = 0 :=
      (nonpos_iff_eq_zero.mp (le_of_not_gt hn))
    have hzero : ∀ᵐ t ∂μ, g t = 0 := by
      rw [ae_iff]
      simpa only [Function.support, Set.setOf_not, not_not] using hz
    have hfalse : ∀ᵐ t ∂μ, ¬ 0 < f t * (x t-a) * (x t-b) := by
      filter_upwards [hx, hzero] with t ht hgt
      intro hst
      have hp := density_times_signedPolynomial_pos ha hb ht
        (by convert hst using 1 <;> ring) n
      exact (ne_of_gt hp) hgt
    apply hpos
    rw [ae_iff] at hfalse
    simpa only [Set.setOf_not, not_not] using hfalse
  rw [sourceMoment_defect_integral μ x f a b n hi]
  exact (integral_pos_iff_support_of_nonneg_ae hgn hg).2 hgp

/-- Consume the strict measure geometry with the original all-degree
sign propagation, retaining the identical moment integral. -/
theorem sourceMoment_all_higher_positive (μ : Measure Ω)
    (x f : Ω → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ᵐ t ∂μ, 0 ≤ x t)
    (hs : ∀ᵐ t ∂μ, 0 ≤ f t * (x t-a) * (x t-b))
    (hpos : μ {t | 0 < f t * (x t-a) * (x t-b)} ≠ 0)
    (hi : ∀ j : ℕ, Integrable (fun t => f t * (x t)^j) μ)
    (hzero : sourceMoment μ x f 0 = 0)
    (hfirst : 0 ≤ sourceMoment μ x f 1) :
    ∀ n : ℕ, 0 < sourceMoment μ x f (n+2) := by
  apply original_two_crossing_all_higher_moments_positive a b
    (sourceMoment μ x f) ha hb hzero hfirst
  intro n
  exact sourceMoment_defect_positive μ x f a b ha hb hx hs hpos hi n

/-- A second-moment zero cannot coexist with the supplied strict
crossing geometry and nonnegative first moment. No L-jet identity
is inferred from this conditional measure theorem. -/
theorem sourceMoment_second_zero_obstruction (μ : Measure Ω)
    (x f : Ω → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ᵐ t ∂μ, 0 ≤ x t)
    (hs : ∀ᵐ t ∂μ, 0 ≤ f t * (x t-a) * (x t-b))
    (hpos : μ {t | 0 < f t * (x t-a) * (x t-b)} ≠ 0)
    (hi : ∀ j : ℕ, Integrable (fun t => f t * (x t)^j) μ)
    (hzero : sourceMoment μ x f 0 = 0)
    (hsecond : sourceMoment μ x f 2 = 0) :
    sourceMoment μ x f 1 < 0 := by
  by_contra hn
  have hp := sourceMoment_all_higher_positive μ x f a b ha hb hx hs
    hpos hi hzero (le_of_not_gt hn) 0
  simpa [hsecond] using hp

end
end DASHI.BSD.SignedCrossing
