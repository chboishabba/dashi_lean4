import Mathlib

/-!
# Collar comparison algebra

These are the exact real inequalities used by the normalized good/bad collar
split. They contain no Wilson-specific estimate and introduce no physical
premise: the Wilson-specific inputs enter only through the displayed
numerator, denominator, and bad-branch bounds.
-/

namespace RequestProject.YangMills

/-- Two bounded branch contributions differ by at most twice their common
mass bound. -/
theorem collar_bad_branch_two_measure_bound
    (a b M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : |a| ≤ M * δ) (hb : |b| ≤ M * δ) :
    |a - b| ≤ 2 * M * δ := by
  calc
    |a - b| = |a + (-b)| := by congr 1 <;> ring
    _ ≤ |a| + |-b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]
    _ ≤ M * δ + M * δ := add_le_add ha hb
    _ = 2 * M * δ := by ring

/-- Exact ratio decomposition for two normalized positive integrals.

The first term pays the numerator difference.  The second pays the
normalization difference multiplied by the normalized reference numerator. -/
theorem collar_ratio_comparison
    (Nw Nq Zw Zq M A B : ℝ)
    (hZw : 0 < Zw) (hZq : 0 < Zq)
    (hNq : |Nq / Zq| ≤ M)
    (hNum : |Nw - Nq| ≤ A)
    (hDen : |Zq - Zw| / Zw ≤ B) :
    |Nw / Zw - Nq / Zq| ≤ A / Zw + M * B := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hNq
  have hdecomp :
      Nw / Zw - Nq / Zq =
        (Nw - Nq) / Zw + (Nq / Zq) * ((Zq - Zw) / Zw) := by
    field_simp [ne_of_gt hZw, ne_of_gt hZq]
    ring
  have hfactor : 0 ≤ |Zq - Zw| / Zw :=
    div_nonneg (abs_nonneg _) hZw.le
  have hsecond :
      |Nq / Zq| * (|Zq - Zw| / Zw) ≤ M * B := by
    exact le_trans
      (mul_le_mul_of_nonneg_right hNq hfactor)
      (mul_le_mul_of_nonneg_left hDen hM)
  calc
    |Nw / Zw - Nq / Zq| =
        |(Nw - Nq) / Zw + (Nq / Zq) * ((Zq - Zw) / Zw)| := by
          rw [hdecomp]
    _ ≤ |(Nw - Nq) / Zw| +
        |(Nq / Zq) * ((Zq - Zw) / Zw)| := abs_add_le _ _
    _ = |Nw - Nq| / Zw +
        |Nq / Zq| * (|Zq - Zw| / Zw) := by
          simp only [abs_div, abs_mul, abs_of_pos hZw, abs_of_pos hZq]
    _ ≤ A / Zw + M * B := by
          apply add_le_add
          · exact div_le_div_of_nonneg_right hNum hZw.le
          · exact hsecond

/-- The common form used after bounding both unnormalized differences by a
single normalized denominator floor. -/
theorem collar_ratio_comparison_of_common_error
    (Nw Nq Zw Zq M ε : ℝ)
    (hZw : 0 < Zw) (hZq : 0 < Zq)
    (hNq : |Nq / Zq| ≤ M)
    (hNum : |Nw - Nq| ≤ ε)
    (hDen : |Zq - Zw| ≤ ε) :
    |Nw / Zw - Nq / Zq| ≤ ε / Zw + M * (ε / Zw) := by
  apply collar_ratio_comparison Nw Nq Zw Zq M ε (ε / Zw) hZw hZq hNq hNum
  exact div_le_div_of_nonneg_right hDen hZw.le


/-- Algebraic recombination of the bad and good collar branches. -/
theorem collar_averaged_comparison_of_good_bad
    (Wbad Qbad Wgood Qgood M δ ε : ℝ)
    (hBad : |Wbad - Qbad| ≤ 2 * M * δ)
    (hGood : |Wgood - Qgood| ≤ ε)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    |(Wbad + Wgood) - (Qbad + Qgood)| ≤ 2 * M * δ + ε := by
  have hdecomp :
      (Wbad + Wgood) - (Qbad + Qgood) =
        (Wbad - Qbad) + (Wgood - Qgood) := by ring
  calc
    |(Wbad + Wgood) - (Qbad + Qgood)| =
        |(Wbad - Qbad) + (Wgood - Qgood)| := by rw [hdecomp]
    _ ≤ |Wbad - Qbad| + |Wgood - Qgood| := abs_add_le _ _
    _ ≤ 2 * M * δ + ε := add_le_add hBad hGood

end RequestProject.YangMills
