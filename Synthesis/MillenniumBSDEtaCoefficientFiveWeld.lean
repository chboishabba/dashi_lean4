import Synthesis.MillenniumBSDEtaCoefficientFiveFormal
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! Literal analytic eta32 coefficient weld. The classical Euler coefficient
sum is supplied by Xiang Huang / Formally Correct, pinned in the Lake lock.
DASHI specializes the source by injection, norm-summable convolution, and
canonical Taylor uniqueness. No evaluation of arbitrary formal series. -/

namespace Synthesis.Millennium.BSD

open Complex Set Filter PowerSeries
open scoped Topology

/-- Reindex only the supported monomial exponents. -/
theorem cmEtaEulerExpanded_hasSum (k : ℕ) (hk : k ≠ 0)
    (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (expand k hk cmEtaEulerFormal).coeff n * q^n)
      (cmEtaEulerProduct (q^k)) := by
  have hqk : ‖q^k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hk
  let e : ℕ → ℕ := fun n => k*n
  have he : Function.Injective e := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) hab
  have hzero : ∀ n ∉ Set.range e,
      (expand k hk cmEtaEulerFormal).coeff n * q^n = 0 := by
    intro n hn
    have hnd : ¬ k ∣ n := by
      rintro ⟨j, hj⟩
      exact hn ⟨j, hj.symm⟩
    rw [coeff_expand_of_not_dvd k hk cmEtaEulerFormal hnd, zero_mul]
  apply (he.hasSum_iff hzero).mp
  convert cmEtaEulerProduct_hasSum (q^k) hqk using 1
  funext n
  change (expand k hk cmEtaEulerFormal).coeff (k*n) * q^(k*n) = _
  rw [coeff_expand_mul, pow_mul]

/-- Absolute Cauchy product, retaining the original formal coefficients. -/
theorem cmHasSum_formal_mul (A B : PowerSeries ℂ) (q a b : ℂ)
    (hA : HasSum (fun n : ℕ => A.coeff n * q^n) a)
    (hB : HasSum (fun n : ℕ => B.coeff n * q^n) b) :
    HasSum (fun n : ℕ => (A*B).coeff n * q^n) (a*b) := by
  have hconv : ∀ n : ℕ,
      (A*B).coeff n * q^n =
        ∑ ij ∈ Finset.antidiagonal n,
          (A.coeff ij.1 * q^ij.1) * (B.coeff ij.2 * q^ij.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hh := Finset.mem_antidiagonal.mp hij
    calc
      _ = (A.coeff ij.1 * B.coeff ij.2) * (q^ij.1*q^ij.2) := by
        rw [← pow_add, hh]
      _ = _ := by ring
  simp_rw [hconv]
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    hA.summable.norm hB.summable.norm).of_norm
  rw [← hA.tsum_eq, ← hB.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      hA.summable.norm hB.summable.norm]
  exact hs.hasSum

/-- Multiplication by X is a genuine shift, including the zero coefficient. -/
theorem cmHasSum_formal_X_mul (A : PowerSeries ℂ) (q a : ℂ)
    (hA : HasSum (fun n : ℕ => A.coeff n * q^n) a) :
    HasSum (fun n : ℕ => (X*A).coeff n * q^n) (q*a) := by
  have he : Function.Injective Nat.succ := Nat.succ_injective
  have hz : ∀ n ∉ Set.range Nat.succ, (X*A).coeff n * q^n = 0 := by
    intro n hn
    cases n with
    | zero => simp
    | succ n => exact (hn ⟨n,rfl⟩).elim
  apply (he.hasSum_iff hz).mp
  convert hA.mul_left q using 1
  funext n
  change (X*A).coeff (n+1) * q^(n+1) = _
  rw [show (X : PowerSeries ℂ) = X^1 by simp, coeff_X_pow_mul, pow_succ]
  ring

theorem hasSum_cmEta32FormalSeries
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => cmEta32FormalSeries.coeff n * q^n)
      (cmEta32QProduct q) := by
  have h4 := cmEtaEulerExpanded_hasSum 4 (by decide) q hq
  have h8 := cmEtaEulerExpanded_hasSum 8 (by decide) q hq
  have h44 := cmHasSum_formal_mul _ _ _ _ _ h4 h4
  have h88 := cmHasSum_formal_mul _ _ _ _ _ h8 h8
  have h := cmHasSum_formal_X_mul _ _ _
    (cmHasSum_formal_mul _ _ _ _ _ h44 h88)
  rw [cmEta32QProduct_eq_eulerProduct_composition q]
  simpa only [cmEta32FormalSeries, PowerSeries.expand_apply, pow_two, mul_assoc] using h

/-- Norm-summable scalar series determine a Taylor expansion on the unit disk. -/
theorem hasFPowerSeriesAt_of_hasSum_unitDisk
    {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ => c n * q^n) (f q)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  refine ⟨1, ?_⟩
  refine ⟨?_, by positivity, ?_⟩
  · rw [show (1 : ENNReal) = ((1 : NNReal) : ENNReal) by simp]
    apply ENNReal.le_of_forall_nnreal_lt
    intro s hs
    rw [ENNReal.coe_lt_coe] at hs
    have hq : ‖((s : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
      exact_mod_cast hs
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    have hn := (hsum ((s : ℝ) : ℂ) hq).summable.norm
    simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg] using hn
  · intro y hy
    rw [zero_add]
    have hball : y ∈ Metric.ball (0 : ℂ) 1 := by
      rwa [show (1 : ENNReal) = ENNReal.ofReal 1 by simp, Metric.emetric_ball] at hy
    have hq : ‖y‖ < 1 := by
      simpa [dist_zero_right] using Metric.mem_ball.mp hball
    convert hsum y hq using 1
    funext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem cmEtaEulerFunction_hasFPowerSeriesAt_zero :
    HasFPowerSeriesAt cmEtaEulerProduct
      (FormalMultilinearSeries.ofScalars ℂ (fun n => cmEtaEulerFormal.coeff n)) 0 :=
  hasFPowerSeriesAt_of_hasSum_unitDisk cmEtaEulerProduct_hasSum

theorem cmEta32_hasFormalPentagonalSeriesAt_zero :
    HasFPowerSeriesAt cmEta32QProduct
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => cmEta32FormalSeries.coeff n)) 0 :=
  hasFPowerSeriesAt_of_hasSum_unitDisk (fun q hq => hasSum_cmEta32FormalSeries hq)

theorem cmEta32_formal_coeff_eq_TaylorCoeff (n : ℕ) :
    cmEta32FormalSeries.coeff n = cmEta32TaylorCoeff n := by
  have hEq := cmEta32_hasFormalPentagonalSeriesAt_zero.eq_formalMultilinearSeries
    cmEta32_hasCanonicalTaylorSeriesAt_zero
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hEq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hc

theorem cmEta32TaylorCoeff_five : cmEta32TaylorCoeff 5 = -2 := by
  rw [← cmEta32_formal_coeff_eq_TaylorCoeff 5]
  exact cmEta32FormalSeries_coeff_five

theorem etaElliptic_agree_at_five :
    cmEta32TaylorCoeff 5 = cmEllipticCoefficientComplex 5 := by
  rw [cmEta32TaylorCoeff_five, cmEllipticCoefficientComplex_five]

#print axioms cmEta32_formal_coeff_eq_TaylorCoeff
end Synthesis.Millennium.BSD
