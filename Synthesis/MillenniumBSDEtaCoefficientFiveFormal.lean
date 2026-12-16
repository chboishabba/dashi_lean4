import Synthesis.MillenniumBSDEllipticCoefficientFive
import Synthesis.MillenniumBSDCMEta32TaylorSupport
import QseriesFormalization.Chapter19_JacobiTripleSignChar
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-!
# The first nontrivial eta coefficient: c_5 = -2

Classical q-series proofs: Xiang Huang / Formally Correct (Apache-2.0),
pinned at e8c905a0f6b3e7ddcb32fefeea79f7bf51ef3b10.
DASHI retains the original eta32 coefficient owner and specializes that source.

We use exactly the amount of q-series algebra needed for the Clay-facing
same-object check.  Let P be Euler's pentagonal power series.  The formal
eta-product is

  X * P(X^4)^2 * P(X^8)^2.

Its coefficient at X^5 is -2.  The analytic Euler product agrees locally
with this formal series on the unit disc, so uniqueness of the Taylor series
transports the finite coefficient calculation to `cmEta32TaylorCoeff 5`.
-/

namespace Synthesis.Millennium.BSD

open PowerSeries Filter Set

noncomputable def cmEtaEulerFormal : PowerSeries ℂ :=
  QseriesFormalization.PartIV.Ch19.qPochInfPS ℂ

noncomputable def cmEta32FormalSeries : PowerSeries ℂ :=
  X * (cmEtaEulerFormal.subst (X ^ 4)) ^ 2 *
    (cmEtaEulerFormal.subst (X ^ 8)) ^ 2

@[simp] theorem cmEtaEulerFormal_coeff_zero :
    cmEtaEulerFormal.coeff 0 = 1 := by
  exact QseriesFormalization.PartIV.Ch19.coeff_zero_qPochInfPS ℂ

@[simp] theorem cmEtaEulerFormal_coeff_one :
    cmEtaEulerFormal.coeff 1 = -1 := by
  exact QseriesFormalization.PartIV.Ch19.coeff_one_qPochInfPS ℂ

@[simp] theorem cmEtaEulerFormal_subst4_coeff_zero :
    (cmEtaEulerFormal.subst (X ^ 4)).coeff 0 = 1 := by
  rw [← PowerSeries.expand_apply _ (by decide), PowerSeries.coeff_expand]
  simp

@[simp] theorem cmEtaEulerFormal_subst4_coeff_four :
    (cmEtaEulerFormal.subst (X ^ 4)).coeff 4 = -1 := by
  rw [← PowerSeries.expand_apply _ (by decide), PowerSeries.coeff_expand]
  norm_num

theorem cmEtaEulerFormal_subst4_coeff_lt_four
    {n : ℕ} (hn : 0 < n) (hn4 : n < 4) :
    (cmEtaEulerFormal.subst (X ^ 4)).coeff n = 0 := by
  rw [← PowerSeries.expand_apply _ (by decide), PowerSeries.coeff_expand]
  simp [Nat.not_dvd_of_pos_of_lt hn hn4]

theorem cmEtaEulerFormal_subst8_coeff_pos_lt_eight
    {n : ℕ} (hn : 0 < n) (hn8 : n < 8) :
    (cmEtaEulerFormal.subst (X ^ 8)).coeff n = 0 := by
  rw [← PowerSeries.expand_apply _ (by decide), PowerSeries.coeff_expand]
  simp [Nat.not_dvd_of_pos_of_lt hn hn8]

@[simp] theorem cmEtaEulerFormal_subst8_coeff_zero :
    (cmEtaEulerFormal.subst (X ^ 8)).coeff 0 = 1 := by
  rw [← PowerSeries.expand_apply _ (by decide), PowerSeries.coeff_expand]
  simp

theorem cmEtaEulerFormal_subst4_sq_coeff_four :
    ((cmEtaEulerFormal.subst (X ^ 4)) ^ 2).coeff 4 = -2 := by
  simp only [pow_two, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_eq_map_range]
  norm_num [cmEtaEulerFormal_subst4_coeff_lt_four]

theorem cmEtaEulerFormal_subst8_sq_coeff_zero :
    ((cmEtaEulerFormal.subst (X ^ 8)) ^ 2).coeff 0 = 1 := by
  simp [pow_two]

theorem cmEtaEulerFormal_subst8_sq_coeff_pos_le_four
    {n : ℕ} (hn : 0 < n) (hn4 : n ≤ 4) :
    ((cmEtaEulerFormal.subst (X ^ 8)) ^ 2).coeff n = 0 := by
  simp only [pow_two, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_eq_map_range]
  apply Finset.sum_eq_zero
  intro ij hij
  rcases ij with ⟨i,j⟩
  simp only [Prod.fst, Prod.snd]
  have hijsum : i + j = n := by
    simpa using Finset.mem_antidiagonal.mp hij
  by_cases hi : i = 0
  · subst i
    have hj : 0 < j := by omega
    rw [cmEtaEulerFormal_subst8_coeff_pos_lt_eight hj (by omega)]
    simp
  · have hi' : 0 < i := Nat.pos_of_ne_zero hi
    rw [cmEtaEulerFormal_subst8_coeff_pos_lt_eight hi' (by omega)]
    simp

theorem cmEta32FormalSeries_coeff_five :
    cmEta32FormalSeries.coeff 5 = -2 := by
  unfold cmEta32FormalSeries
  rw [show X = X ^ 1 := by simp, ← mul_assoc,
    PowerSeries.coeff_X_pow_mul]
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map_range]
  norm_num [cmEtaEulerFormal_subst4_sq_coeff_four,
    cmEtaEulerFormal_subst8_sq_coeff_zero,
    cmEtaEulerFormal_subst8_sq_coeff_pos_le_four]

/-- Literal Euler product, with absolutely summable coefficients from the
pinned classical owner.  No arbitrary formal evaluation on complex numbers. -/
theorem cmEtaEulerProduct_hasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => cmEtaEulerFormal.coeff n * q ^ n)
      (cmEtaEulerProduct q) := by
  have hs : Summable (fun n : ℕ => cmEtaEulerFormal.coeff n * q ^ n) := by
    simpa only [cmEtaEulerFormal, QseriesFormalization.PartIV.Ch19.coeff_qPochInfPS_eq_pentagonalSign] using
      QseriesFormalization.PartIV.Ch19.summable_pentagonalSign_mul_pow q hq
  have he := QseriesFormalization.PartIV.Ch19.eulerPentagonalInfiniteProduct_eq_tsum_qPochInfPS_coeff q hq
  change cmEtaEulerProduct q = _ at he
  rw [he]
  exact hs.hasSum

/-- The finite coefficient computation on the formal eta series. -/
theorem cmEta32_formal_coefficient_five :
    cmEta32FormalSeries.coeff 5 = (-2 : ℂ) :=
  cmEta32FormalSeries_coeff_five

end Synthesis.Millennium.BSD
