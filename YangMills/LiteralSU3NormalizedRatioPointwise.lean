import YangMills.LiteralSU3CollarSourceNativeStep

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

/-- Probability-measure ratio transport from a pointwise Wilson weight error.
This is the normalized part of the good-collar comparison and is independent
of the particular SU(3) coordinate realization. -/
theorem normalized_integral_ratio_of_pointwise_error_source
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (F w q : X → ℝ) {M ε : ℝ}
    (hM : 0 ≤ M)
    (hF : ∀ x, |F x| ≤ M)
    (hpoint : ∀ x, |w x - q x| ≤ ε)
    (hFw : Integrable (fun x => F x * w x) μ)
    (hFq : Integrable (fun x => F x * q x) μ)
    (hw : Integrable w μ) (hq : Integrable q μ)
    (hZw : 0 < ∫ x, w x ∂μ)
    (hZq : 0 < ∫ x, q x ∂μ)
    (hNq :
      |(∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤ M) :
    |(∫ x, F x * w x ∂μ) / (∫ x, w x ∂μ) -
        (∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤
      (M * ε) / (∫ x, w x ∂μ) +
        M * (ε / (∫ x, w x ∂μ)) := by
  have hdiffF : Integrable (fun x => F x * w x - F x * q x) μ :=
    hFw.sub hFq
  have hdiffFabs : Integrable (fun x => |F x * w x - F x * q x|) μ :=
    hdiffF.norm
  have hpointF : ∀ x, |F x * w x - F x * q x| ≤ M * ε := by
    intro x
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hF x) (hpoint x) (abs_nonneg _) hM
  have hNumAbs :
      |∫ x, F x * w x ∂μ - ∫ x, F x * q x ∂μ| ≤ M * ε := by
    have h0 :
        |∫ x, (F x * w x - F x * q x) ∂μ| ≤
          ∫ x, |F x * w x - F x * q x| ∂μ :=
      abs_integral_le_integral_abs _
    have h1 :
        ∫ x, |F x * w x - F x * q x| ∂μ ≤ M * ε := by
      calc
        ∫ x, |F x * w x - F x * q x| ∂μ ≤
            ∫ _x : X, M * ε ∂μ :=
          integral_mono hdiffFabs (integrable_const _) (Filter.Eventually.of_forall hpointF)
        _ = M * ε := by
          rw [integral_const, probReal_univ, one_smul]
    rw [← integral_sub hFw hFq] at h0
    exact h0.trans h1
  have hdiff : Integrable (fun x => w x - q x) μ := hw.sub hq
  have hdiffabs : Integrable (fun x => |w x - q x|) μ := hdiff.norm
  have hDenAbs :
      |(∫ x, q x ∂μ) - ∫ x, w x ∂μ| ≤ ε := by
    have h0 :
        |∫ x, (q x - w x) ∂μ| ≤ ∫ x, |q x - w x| ∂μ :=
      abs_integral_le_integral_abs _
    have h1 :
        ∫ x, |q x - w x| ∂μ ≤ ε := by
      calc
        ∫ x, |q x - w x| ∂μ ≤ ∫ _x : X, ε ∂μ := by
          apply integral_mono hdiffabs (integrable_const _)
          filter_upwards [] with x
          simpa [abs_sub_comm] using hpoint x
        _ = ε := by
          rw [integral_const, probReal_univ, one_smul]
    rw [← integral_sub hq hw] at h0
    exact h0.trans h1
  apply collar_ratio_comparison
    (∫ x, F x * w x ∂μ) (∫ x, F x * q x ∂μ)
    (∫ x, w x ∂μ) (∫ x, q x ∂μ) M
    hZw hZq hNq hNumAbs
  exact div_le_div_of_nonneg_right hDenAbs hZw.le

end RequestProject.YangMills
