import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-!
# Literal real exponential Taylor remainder

This module supplies the scalar cubic remainder used by the finite Wilson
small-field comparison.  It is an ordinary real-calculus result, independent
of the Yang--Mills source fields.
-/

noncomputable section

open Set

namespace RequestProject.YangMills

private theorem real_exp_quadratic_taylor_polynomial
    {S : ℝ} (hS : 0 < S) :
    taylorWithinEval Real.exp 2 (Icc (-S) 0) 0 (-S) =
      1 - S + S ^ 2 / 2 := by
  rw [taylor_within_apply]
  have h0 : (0 : ℝ) ∈ Icc (-S) 0 :=
    ⟨neg_nonpos.mpr hS.le, le_rfl⟩
  have hinterval : -S < 0 := neg_lt_zero.mpr hS
  have hwithin (n : ℕ) :
      iteratedDerivWithin n Real.exp (Icc (-S) 0) 0 =
        iteratedDeriv n Real.exp 0 :=
    iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc hinterval) Real.contDiff_exp.contDiffAt h0
  have hderiv0 (n : ℕ) : iteratedDeriv n Real.exp 0 = 1 := by
    have h := congrFun (iteratedDeriv_exp_const_mul n (1 : ℝ)) 0
    simpa using h
  simp [hwithin, hderiv0, h0, hinterval]
  ring

private theorem real_exp_neg_quadratic_remainder_of_pos
    {S : ℝ} (hS : 0 < S) :
    |Real.exp (-S) - (1 - S + S ^ 2 / 2)| ≤ S ^ 3 / 6 := by
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := Real.exp) (x₀ := (0 : ℝ)) (x := -S) (n := 2)
      (by linarith)
      (Real.contDiff_exp.contDiffOn)
  have hpoly := real_exp_quadratic_taylor_polynomial hS
  rw [hpoly] at hrem
  have hderiv : iteratedDeriv 3 Real.exp ξ = Real.exp ξ := by
    have h := congrFun (iteratedDeriv_exp_const_mul 3 (1 : ℝ)) ξ
    simpa using h
  have hξ' : ξ ∈ Ioo (-S) 0 := by
    have hnot : ¬ (0 : ℝ) ≤ -S := by linarith
    simpa [uIoo, hnot] using hξ
  have hexp : Real.exp ξ ≤ 1 :=
    Real.exp_le_one_iff.mpr hξ'.2.le
  have h6 : ((3 : ℕ)! : ℝ) = 6 := by norm_num
  have hmain :
      |Real.exp (-S) - (1 - S + S ^ 2 / 2)| =
        Real.exp ξ * S ^ 3 / 6 := by
    rw [hrem, hderiv, h6, sub_zero]
    rw [abs_div, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg hS.le, abs_of_nonneg (Real.exp_nonneg ξ)]
    norm_num
  rw [hmain]
  have hs3 : 0 ≤ S ^ 3 := by positivity
  have hmul : Real.exp ξ * S ^ 3 ≤ S ^ 3 :=
    mul_le_mul_of_nonneg_right hexp hs3
  nlinarith

/-- Cubic Taylor remainder for the Wilson Boltzmann factor on the
nonnegative action ray. -/
theorem real_exp_neg_quadratic_remainder
    {S : ℝ} (hS : 0 ≤ S) :
    |Real.exp (-S) - (1 - S + S ^ 2 / 2)| ≤ S ^ 3 / 6 := by
  by_cases hzero : S = 0
  · subst S
    norm_num
  · exact real_exp_neg_quadratic_remainder_of_pos
      (lt_of_le_of_ne hS (Ne.symm hzero))

/-- The same estimate in the absolute-value notation used by the finite
Wilson source. -/
theorem real_exp_neg_quadratic_remainder_abs
    {S : ℝ} (hS : 0 ≤ S) :
    |Real.exp (-S) - (1 - S + S ^ 2 / 2)| ≤ |S| ^ 3 / 6 := by
  simpa [abs_of_nonneg hS] using real_exp_neg_quadratic_remainder hS

end RequestProject.YangMills
