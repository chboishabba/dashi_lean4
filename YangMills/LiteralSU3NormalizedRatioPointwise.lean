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
      abs_integral_le_integral_abs
    have h1 :
        ∫ x, |F x * w x - F x * q x| ∂μ ≤ M * ε := by
      calc
        ∫ x, |F x * w x - F x * q x| ∂μ ≤
            ∫ _x : X, M * ε ∂μ :=
          integral_mono hdiffFabs (integrable_const _) hpointF
        _ = M * ε := by
          rw [integral_const, probReal_univ, one_smul]
    calc
      |∫ x, F x * w x ∂μ - ∫ x, F x * q x ∂μ| =
          |∫ x, (F x * w x - F x * q x) ∂μ| := by
            rw [integral_sub hFw hFq]
      _ ≤ ∫ x, |F x * w x - F x * q x| ∂μ := h0
      _ ≤ M * ε := h1
  have hdiff : Integrable (fun x => w x - q x) μ := hw.sub hq
  have hdiffabs : Integrable (fun x => |w x - q x|) μ := hdiff.norm
  have hDenAbs :
      |(∫ x, q x ∂μ) - ∫ x, w x ∂μ| ≤ ε := by
    have h0 :
        |∫ x, (q x - w x) ∂μ| ≤ ∫ x, |q x - w x| ∂μ :=
      abs_integral_le_integral_abs
    have h1 :
        ∫ x, |q x - w x| ∂μ ≤ ε := by
      calc
        ∫ x, |q x - w x| ∂μ ≤ ∫ _x : X, ε ∂μ := by
          have hmono : ∫ x, |w x - q x| ∂μ ≤ ∫ _x : X, ε ∂μ :=
            integral_mono hdiffabs (integrable_const _) hpoint
          simpa [abs_sub_comm] using hmono
        _ = ε := by
          rw [integral_const, probReal_univ, one_smul]
    calc
      |∫ x, q x ∂μ - ∫ x, w x ∂μ| =
          |∫ x, (q x - w x) ∂μ| := by
            rw [integral_sub hq hw]
      _ ≤ ∫ x, |q x - w x| ∂μ := h0
      _ ≤ ε := h1
  apply collar_ratio_comparison
    (∫ x, F x * w x ∂μ) (∫ x, F x * q x ∂μ)
    (∫ x, w x ∂μ) (∫ x, q x ∂μ) M (M * ε)
    (ε / (∫ x, w x ∂μ)) hZw hZq hNq hNumAbs
  exact div_le_div_of_nonneg_right hDenAbs hZw.le

/-- Relative-error ratio transport: if `exp (-ε) * q x ≤ w x ≤ exp ε * q x`
pointwise, the common Gaussian partition `∫ x, q x ∂μ` cancels completely,
leaving `2 * M * Real.exp ε * (Real.exp ε - 1)` without any denominator floor. -/
theorem normalized_integral_ratio_of_relative_weight_error
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F w q : X → ℝ) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hF : ∀ x, |F x| ≤ M)
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hlower : ∀ x, Real.exp (-ε) * q x ≤ w x)
    (hupper : ∀ x, w x ≤ Real.exp ε * q x)
    (hFw : Integrable (fun x => F x * w x) μ)
    (hFq : Integrable (fun x => F x * q x) μ)
    (hw : Integrable w μ) (hq : Integrable q μ)
    (hZq : 0 < ∫ x, q x ∂μ) :
    |(∫ x, F x * w x ∂μ) / (∫ x, w x ∂μ) -
        (∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤
      2 * M * Real.exp ε * (Real.exp ε - 1) := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hexp_neg_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hexp_neg_le_one : Real.exp (-ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
  have hone_le_exp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hexp_sub_nonneg : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr hone_le_exp
  have hZw_lower : Real.exp (-ε) * ∫ x, q x ∂μ ≤ ∫ x, w x ∂μ := by
    calc
      Real.exp (-ε) * ∫ x, q x ∂μ
          = ∫ x, Real.exp (-ε) * q x ∂μ := by rw [integral_const_mul]
      _ ≤ ∫ x, w x ∂μ :=
          integral_mono (hq.const_mul (Real.exp (-ε))) hw hlower
  have hZw : 0 < ∫ x, w x ∂μ :=
    lt_of_lt_of_le (mul_pos hexp_neg_pos hZq) hZw_lower
  have hNq_num : |∫ x, F x * q x ∂μ| ≤ M * ∫ x, q x ∂μ := by
    calc
      |∫ x, F x * q x ∂μ|
          ≤ ∫ x, |F x * q x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * q x ∂μ := by
          apply integral_mono hFq.norm (hq.const_mul M)
          intro x
          change |F x * q x| ≤ M * q x
          rw [abs_mul, abs_of_nonneg (hq_nonneg x)]
          exact mul_le_mul_of_nonneg_right (hF x) (hq_nonneg x)
      _ = M * ∫ x, q x ∂μ := by rw [integral_const_mul]
  have hNq : |(∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤ M := by
    rw [abs_div, abs_of_pos hZq]
    exact (div_le_iff₀ hZq).2 hNq_num
  have hpoint : ∀ x, |w x - q x| ≤ (Real.exp ε - 1) * q x := by
    intro x
    have hq_x := hq_nonneg x
    have h1 : w x - q x ≤ (Real.exp ε - 1) * q x := by
      have := hupper x
      linarith
    have h2 : -((Real.exp ε - 1) * q x) ≤ w x - q x := by
      have hdiff_le : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
        have hmul : 1 - Real.exp (-ε) = Real.exp (-ε) * (Real.exp ε - 1) := by
          calc
            1 - Real.exp (-ε) = Real.exp 0 - Real.exp (-ε) := by rw [Real.exp_zero]
            _ = Real.exp (-ε + ε) - Real.exp (-ε) := by
              rw [show -ε + ε = 0 by ring]
            _ = Real.exp (-ε) * Real.exp ε - Real.exp (-ε) := by
              rw [← Real.exp_add]
            _ = Real.exp (-ε) * (Real.exp ε - 1) := by ring
        rw [hmul]
        exact mul_le_of_le_one_left hexp_sub_nonneg hexp_neg_le_one
      have h2' : -(1 - Real.exp (-ε)) * q x ≤ w x - q x := by
        have := hlower x
        linarith
      have h2'' : -((Real.exp ε - 1) * q x) ≤ -(1 - Real.exp (-ε)) * q x := by
        nlinarith
      exact h2''.trans h2'
    exact abs_le.mpr ⟨h2, h1⟩
  have hNumAbs :
      |∫ x, F x * w x ∂μ - ∫ x, F x * q x ∂μ| ≤
        (M * (Real.exp ε - 1)) * ∫ x, q x ∂μ := by
    have h0 : |∫ x, (F x * w x - F x * q x) ∂μ| ≤
        ∫ x, |F x * w x - F x * q x| ∂μ :=
      abs_integral_le_integral_abs
    have h1 : ∫ x, |F x * w x - F x * q x| ∂μ ≤
        (M * (Real.exp ε - 1)) * ∫ x, q x ∂μ := by
      calc
        ∫ x, |F x * w x - F x * q x| ∂μ
            ≤ ∫ x, (M * (Real.exp ε - 1)) * q x ∂μ := by
              apply integral_mono (hFw.sub hFq).norm (hq.const_mul _)
              intro x
              change |F x * w x - F x * q x| ≤
                (M * (Real.exp ε - 1)) * q x
              rw [← mul_sub, abs_mul, mul_assoc]
              exact mul_le_mul (hF x) (hpoint x) (abs_nonneg _) hM
        _ = (M * (Real.exp ε - 1)) * ∫ x, q x ∂μ := by rw [integral_const_mul]
    calc
      |∫ x, F x * w x ∂μ - ∫ x, F x * q x ∂μ| =
          |∫ x, (F x * w x - F x * q x) ∂μ| := by
            rw [integral_sub hFw hFq]
      _ ≤ ∫ x, |F x * w x - F x * q x| ∂μ := h0
      _ ≤ (M * (Real.exp ε - 1)) * ∫ x, q x ∂μ := h1
  have hDenAbs :
      |(∫ x, q x ∂μ) - ∫ x, w x ∂μ| ≤ (Real.exp ε - 1) * ∫ x, q x ∂μ := by
    have h0 : |∫ x, (q x - w x) ∂μ| ≤ ∫ x, |q x - w x| ∂μ :=
      abs_integral_le_integral_abs
    have h1 : ∫ x, |q x - w x| ∂μ ≤ (Real.exp ε - 1) * ∫ x, q x ∂μ := by
      calc
        ∫ x, |q x - w x| ∂μ
            ≤ ∫ x, (Real.exp ε - 1) * q x ∂μ := by
              apply integral_mono (hq.sub hw).norm (hq.const_mul _)
              intro x
              simpa [abs_sub_comm] using hpoint x
        _ = (Real.exp ε - 1) * ∫ x, q x ∂μ := by rw [integral_const_mul]
    calc
      |∫ x, q x ∂μ - ∫ x, w x ∂μ| =
          |∫ x, (q x - w x) ∂μ| := by
            rw [integral_sub hq hw]
      _ ≤ ∫ x, |q x - w x| ∂μ := h0
      _ ≤ (Real.exp ε - 1) * ∫ x, q x ∂μ := h1
  have hRatio := collar_ratio_comparison
    (∫ x, F x * w x ∂μ) (∫ x, F x * q x ∂μ)
    (∫ x, w x ∂μ) (∫ x, q x ∂μ) M
    ((M * (Real.exp ε - 1)) * ∫ x, q x ∂μ)
    (((Real.exp ε - 1) * ∫ x, q x ∂μ) / ∫ x, w x ∂μ)
    hZw hZq hNq hNumAbs
    (div_le_div_of_nonneg_right hDenAbs hZw.le)
  have hZq_div_Zw : (∫ x, q x ∂μ) / (∫ x, w x ∂μ) ≤ Real.exp ε := by
    rw [div_le_iff₀ hZw]
    calc
      ∫ x, q x ∂μ = Real.exp ε * (Real.exp (-ε) * ∫ x, q x ∂μ) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp ε * ∫ x, w x ∂μ :=
        mul_le_mul_of_nonneg_left hZw_lower hexp_pos.le
  calc
    |(∫ x, F x * w x ∂μ) / (∫ x, w x ∂μ) -
        (∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)|
        ≤ ((M * (Real.exp ε - 1)) * ∫ x, q x ∂μ) / ∫ x, w x ∂μ +
            M * (((Real.exp ε - 1) * ∫ x, q x ∂μ) / ∫ x, w x ∂μ) := hRatio
    _ = 2 * M * (Real.exp ε - 1) * ((∫ x, q x ∂μ) / (∫ x, w x ∂μ)) := by ring
    _ ≤ 2 * M * (Real.exp ε - 1) * Real.exp ε := by
        apply mul_le_mul_of_nonneg_left hZq_div_Zw
        exact mul_nonneg (mul_nonneg (by norm_num) hM) hexp_sub_nonneg
    _ = 2 * M * Real.exp ε * (Real.exp ε - 1) := by ring

end RequestProject.YangMills
