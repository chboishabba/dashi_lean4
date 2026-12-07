import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Shared literal Jacobi coefficient owners; extracted without changing definitions or proof bodies. -/
namespace Synthesis.Millennium.BSD
open PowerSeries

/-- Coefficients of the odd-square Jacobi theta derivative factor. -/
noncomputable def cmJacobiOddCoeff (N : ℕ) : ℂ :=
  ∑ r in Finset.range (N + 1),
    if (2 * r + 1) ^ 2 = N then
      ((-1 : ℂ) ^ r) * (2 * r + 1)
    else 0

/-- Coefficients of the even-square theta factor. -/
noncomputable def cmJacobiEvenCoeff (N : ℕ) : ℂ :=
  (if N = 0 then 1 else 0) +
    ∑ s in Finset.range (N + 1),
      if 0 < s ∧ 4 * s ^ 2 = N then
        2 * ((-1 : ℂ) ^ s)
      else 0

noncomputable def cmJacobiOddSeries : PowerSeries ℂ :=
  PowerSeries.mk cmJacobiOddCoeff

noncomputable def cmJacobiEvenSeries : PowerSeries ℂ :=
  PowerSeries.mk cmJacobiEvenCoeff

@[simp] theorem cmJacobiOddSeries_coeff (N : ℕ) :
    cmJacobiOddSeries.coeff N = cmJacobiOddCoeff N := by
  simp [cmJacobiOddSeries]

@[simp] theorem cmJacobiEvenSeries_coeff (N : ℕ) :
    cmJacobiEvenSeries.coeff N = cmJacobiEvenCoeff N := by
  simp [cmJacobiEvenSeries]

theorem cmJacobiOddCoeff_ne_zero_exists_square
    {N : ℕ} (h : cmJacobiOddCoeff N ≠ 0) :
    ∃ r : ℕ, (2 * r + 1) ^ 2 = N := by
  by_contra hnone
  push_neg at hnone
  apply h
  unfold cmJacobiOddCoeff
  apply Finset.sum_eq_zero
  intro r hr
  simp [hnone r]

theorem cmJacobiEvenCoeff_ne_zero_exists_square
    {N : ℕ} (hN0 : N ≠ 0) (h : cmJacobiEvenCoeff N ≠ 0) :
    ∃ s : ℕ, 0 < s ∧ 4 * s ^ 2 = N := by
  by_contra hnone
  push_neg at hnone
  apply h
  unfold cmJacobiEvenCoeff
  rw [if_neg hN0, zero_add]
  apply Finset.sum_eq_zero
  intro s hs
  by_cases hs0 : 0 < s
  · have hsq : 4 * s ^ 2 ≠ N := hnone s hs0
    simp [hs0, hsq]
  · simp [hs0]

theorem cmJacobiOddCoeff_canonicalSquare (r : ℕ) :
    cmJacobiOddCoeff ((2 * r + 1) ^ 2) =
      ((-1 : ℂ) ^ r) * (2 * r + 1) := by
  unfold cmJacobiOddCoeff
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' hr' hne
    have hsq : (2 * r' + 1) ^ 2 ≠ (2 * r + 1) ^ 2 := by
      intro h
      have hbase : 2 * r' + 1 = 2 * r + 1 :=
        Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h
      exact hne (by omega)
    simp [hsq]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range]
    nlinarith

theorem cmJacobiEvenCoeff_canonicalSquare
    {s : ℕ} (hs : 0 < s) :
    cmJacobiEvenCoeff (4 * s ^ 2) =
      2 * ((-1 : ℂ) ^ s) := by
  unfold cmJacobiEvenCoeff
  have hN0 : 4 * s ^ 2 ≠ 0 := by positivity
  rw [if_neg hN0, zero_add, Finset.sum_eq_single s]
  · simp [hs]
  · intro s' hs' hne
    have hsq : 4 * s' ^ 2 ≠ 4 * s ^ 2 := by
      intro h
      have h' : s' ^ 2 = s ^ 2 := by omega
      have : s' = s :=
        Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h'
      exact hne this
    simp [hsq]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range]
    nlinarith

end Synthesis.Millennium.BSD
