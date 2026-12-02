import Synthesis.MillenniumBSDJacobiArithmeticReconstruction
import QseriesFormalization.Pending.JacobiCubeAnalyticToFormal
import QseriesFormalization.Pending.Chapter10_HM
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic

/-! Specialization of Xiang Huang / Formally Correct's Apache-2.0 q-series
formalization, pinned at e8c905a0f6b3e7ddcb32fefeea79f7bf51ef3b10.
The classical Jacobi identities are upstream; the coefficient readout and
eta32 specialization are DASHI integration. Native acceptance pending. -/

namespace Synthesis.Millennium.BSD

open PowerSeries
open scoped LaurentSeries
open QseriesFormalization.PartIV.Ch19
open QseriesFormalization.Pending.JacobiCubeAnalyticToFormal
open QseriesFormalization.Pending.Ch10HM
open QseriesFormalization.Pending.JTPFormalPSPentagonal

private theorem triangularOddSquare (r : ℕ) :
    8 * (r * (r + 1) / 2) + 1 = (2 * r + 1)^2 := by
  have he : r * (r + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    omega
  have hd : 2 * (r * (r + 1) / 2) = r * (r + 1) := by omega
  nlinarith

/-- Actual odd-square coefficients, not a new theta definition. -/
theorem cmJacobiOdd_onPinnedEuler :
    cmJacobiOddSeries =
      X * (expand 8 (by decide) (qPochInfPS ℂ))^3 := by
  rw [← map_pow, qPochInfPS_pow_three_eq_jacobiThetaPS_complex]
  ext N
  rw [cmJacobiOddSeries_coeff,
    show (X : PowerSeries ℂ) = X ^ 1 by simp, coeff_X_pow_mul']
  by_cases hN : 1 ≤ N
  · rw [if_pos hN, coeff_expand]
    by_cases hd : 8 ∣ N - 1
    · rw [if_pos hd, coeff_jacobiThetaPS]
      have hdiv : 8 * ((N - 1) / 8) = N - 1 :=
        Nat.mul_div_cancel' hd
      by_cases hrep : ∃ r : ℕ, (N - 1) / 8 = r * (r + 1) / 2
      · obtain ⟨r, hr⟩ := hrep
        have hsq : N = (2 * r + 1)^2 := by
          have ht := triangularOddSquare r
          omega
        calc
          cmJacobiOddCoeff N = (-1 : ℂ)^r * (2*r+1) := by
            rw [hsq, cmJacobiOddCoeff_canonicalSquare]
          _ = _ := by
            rw [hr, jacobiTripleSign_triangular]
            push_cast
            ring
      · have hz : cmJacobiOddCoeff N = 0 := by
          by_contra hn
          obtain ⟨r, hr⟩ := cmJacobiOddCoeff_ne_zero_exists_square hn
          have ht := triangularOddSquare r
          exact hrep ⟨r, by omega⟩
        rw [hz, jacobiTripleSign_of_not_triangular _ (fun r _ hr => hrep ⟨r, hr⟩)]
        simp
    · rw [if_neg hd]
      by_contra hn
      obtain ⟨r, hr⟩ := cmJacobiOddCoeff_ne_zero_exists_square hn
      apply hd
      refine ⟨r * (r+1)/2, ?_⟩
      have ht := triangularOddSquare r
      omega
  · rw [if_neg hN]
    have : N = 0 := by omega
    subst N
    simp [cmJacobiOddCoeff]

private theorem squareExponent (n : ℤ) : jExp 4 8 n = 4*n^2 := by
  have h := two_mul_jExp 4 8 n
  unfold jExpTwice at h
  nlinarith

private theorem squareRootExists {N : ℕ} {n : ℤ}
    (h : jExp 4 8 n = (N : ℤ)) : 4*n.natAbs^2 = N := by
  rw [squareExponent] at h
  have hsq : (n.natAbs : ℤ)^2 = n^2 := by
    rw [Int.natCast_natAbs]
    exact sq_abs n
  exact_mod_cast (show (4 : ℤ)*(n.natAbs : ℤ)^2 = (N : ℤ) by rw [hsq]; exact h)

private theorem donorEvenCoeff (N : ℕ) :
    (jTripleProductInfPS 4 8).coeff N =
      ∑ n ∈ Finset.Icc (-(N+1 : ℤ)) (N+1 : ℤ),
        if jExp 4 8 n = (N : ℤ) then negOnePowIntQ n else 0 := by
  have h := congrArg (fun s : QLaurent => lcoeff s (N : ℤ))
    (jLaurent_nat_eq_jTripleProductInfPS 4 8 (by decide) (by decide))
  rw [coeff_jLaurent, lcoeff, LaurentSeries.coeff_coe_powerSeries] at h
  rw [← h]
  exact jCoeff_eq_sum_Icc_succ_degree 4 8 N (by decide) (by decide)

private theorem evenAtZero : (jTripleProductInfPS 4 8).coeff 0 = 1 := by
  rw [donorEvenCoeff]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · norm_num [squareExponent, negOnePowIntQ]
  · intro n hn hn0
    have h : jExp 4 8 n ≠ 0 := by
      rw [squareExponent]
      intro he
      apply hn0
      nlinarith
    simp [h]

private theorem evenAtSquare {s : ℕ} (hs : 0 < s) :
    (jTripleProductInfPS 4 8).coeff (4*s^2) = 2 * (-1 : ℚ)^s := by
  rw [donorEvenCoeff]
  let N : ℕ := 4*s^2
  let F : Finset ℤ := {-(s : ℤ), (s : ℤ)}
  have hbound : (s : ℤ) ≤ (N : ℤ)+1 := by
    dsimp [N]
    push_cast
    nlinarith
  have hsub : F ⊆ Finset.Icc (-(N+1 : ℤ)) (N+1 : ℤ) := by
    intro n hn
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_Icc]
    rcases hn with rfl | rfl <;> omega
  change (∑ n ∈ Finset.Icc (-(N+1 : ℤ)) (N+1 : ℤ),
      if jExp 4 8 n = (N : ℤ) then negOnePowIntQ n else 0) = _
  rw [← Finset.sum_subset hsub]
  · have hne : -(s : ℤ) ≠ (s : ℤ) := by omega
    simp [F, Finset.sum_insert, hne, squareExponent, N, negOnePowIntQ]
    ring
  · intro n hn hnot
    have he : jExp 4 8 n ≠ (N : ℤ) := by
      intro he
      have hsq := squareRootExists he
      dsimp [N] at hsq
      have ha : n.natAbs = s := by
        apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
        omega
      apply hnot
      have habs : |n| = (s : ℤ) := by
        rw [← Int.natCast_natAbs, ha]
      rcases le_total 0 n with hp | hm
      · rw [abs_of_nonneg hp] at habs
        simp [F, habs]
      · rw [abs_of_nonpos hm] at habs
        have hn' : n = -(s : ℤ) := by omega
        simp [F, hn']
    simp [he]

private theorem evenAtNonSquare {N : ℕ}
    (h : ¬ ∃ s : ℕ, 4*s^2 = N) :
    (jTripleProductInfPS 4 8).coeff N = 0 := by
  rw [donorEvenCoeff]
  apply Finset.sum_eq_zero
  intro n hn
  have he : jExp 4 8 n ≠ (N : ℤ) :=
    fun he => h ⟨n.natAbs, squareRootExists he⟩
  simp [he]

theorem cmJacobiEven_eq_pinnedTriple :
    cmJacobiEvenSeries = PowerSeries.map (Rat.castHom ℂ)
      (jTripleProductInfPS 4 8) := by
  ext N
  rw [cmJacobiEvenSeries_coeff, PowerSeries.coeff_map]
  by_cases hN : N = 0
  · subst N
    rw [evenAtZero]
    simp [cmJacobiEvenCoeff]
  · by_cases hrep : ∃ s : ℕ, 4*s^2 = N
    · obtain ⟨s, hs⟩ := hrep
      have hspos : 0 < s := by
        by_contra h
        have : s = 0 := by omega
        simp [this] at hs
        exact hN hs.symm
      rw [← hs, cmJacobiEvenCoeff_canonicalSquare hspos, evenAtSquare hspos]
      simp
    · rw [evenAtNonSquare hrep]
      have hz : cmJacobiEvenCoeff N = 0 := by
        by_contra hn
        obtain ⟨s, _, hs⟩ := cmJacobiEvenCoeff_ne_zero_exists_square hN hn
        exact hrep ⟨s, hs⟩
      simp [hz]

/-- The even factor is the signed square readout of the (4,8) donor,
and the product splitting is exactly the even/odd progression split. -/
theorem cmJacobiEven_onPinnedEuler :
    cmJacobiEvenSeries * expand 8 (by decide) (qPochInfPS ℂ) =
      (expand 4 (by decide) (qPochInfPS ℂ))^2 := by
  have hsplit : qPochAPPS ℚ 4 4 =
      qPochAPPS ℚ 4 8 * qPochAPPS ℚ 8 8 := by
    simpa [Fin.prod_univ_two] using
      qPochAPPS_refine_mul_rat 4 4 2 (by decide) (by decide)
  have hr : jTripleProductInfPS 4 8 *
      expand 8 (by decide) (qPochInfPS ℚ) =
      (expand 4 (by decide) (qPochInfPS ℚ))^2 := by
    rw [hm23_expand_qPochInfPS_eq_qPochAPPS_rat 8 (by decide),
      hm23_expand_qPochInfPS_eq_qPochAPPS_rat 4 (by decide), hsplit]
    unfold jTripleProductInfPS
    norm_num
    ring
  have h := congrArg (PowerSeries.map (Rat.castHom ℂ)) hr
  simpa only [map_mul, map_pow, PowerSeries.map_expand, map_qPochInfPS,
    ← cmJacobiEven_eq_pinnedTriple] using h

/-- Both original coefficient factors now assemble on one pinned Euler owner. -/
theorem cmJacobiProduct_onPinnedEuler :
    cmJacobiOddSeries * cmJacobiEvenSeries =
      X * (expand 4 (by decide) (qPochInfPS ℂ))^2 *
        (expand 8 (by decide) (qPochInfPS ℂ))^2 := by
  rw [cmJacobiOdd_onPinnedEuler]
  calc
    _ = X * (cmJacobiEvenSeries * expand 8 (by decide) (qPochInfPS ℂ)) *
        (expand 8 (by decide) (qPochInfPS ℂ))^2 := by ring
    _ = _ := by rw [cmJacobiEven_onPinnedEuler]

#print axioms cmJacobiOdd_onPinnedEuler
#print axioms cmJacobiEven_onPinnedEuler
#print axioms cmJacobiProduct_onPinnedEuler

/-- The original obligations, on the original formal Euler owner. -/
theorem cmJacobiOddProductIdentity_paid : cmJacobiOddProductIdentity := by
  unfold cmJacobiOddProductIdentity
  simpa only [cmEtaEulerFormal, PowerSeries.expand_apply] using cmJacobiOdd_onPinnedEuler

theorem cmJacobiEvenProductIdentity_paid : cmJacobiEvenProductIdentity := by
  unfold cmJacobiEvenProductIdentity
  simpa only [cmEtaEulerFormal, PowerSeries.expand_apply] using cmJacobiEven_onPinnedEuler

/-- No extra product or arithmetic hypotheses: the existing canonical
eta Taylor sequence equals the actual elliptic coefficient at positive n. -/
theorem etaEllipticPositiveAgreement_pinnedJacobi :
    EtaEllipticPositiveCoefficientAgreement :=
  etaEllipticPositiveAgreement_of_products
    cmJacobiOddProductIdentity_paid cmJacobiEvenProductIdentity_paid

#print axioms cmJacobiOddProductIdentity_paid
#print axioms cmJacobiEvenProductIdentity_paid
#print axioms etaEllipticPositiveAgreement_pinnedJacobi

end Synthesis.Millennium.BSD
