import Mathlib

/-!
Selected original short-Weierstrass BSD curve arithmetic datum.

E : y² = x³ - 66*x + 289, over ℚ.

This module proves only the *literal* arithmetic discriminant of this
source curve is nonzero, enabling use of standard nonsingular-curve
constructors after the exact coefficient dictionary is attached.

It proves neither the analytic rank nor the Mordell-Weil rank,
finiteness of Sha, modular L-series normalization, nor BSD.
-/
namespace BSDCohomology.SelectedSourceCurve
noncomputable section

def a : ℤ := -66
def b : ℤ := 289

/-- Short Weierstrass discriminant -16(4a³+27b²). -/
def discriminant : ℤ := -16 * (4 * a ^ 3 + 27 * b ^ 2)

theorem discriminant_exact : discriminant = -17681328 := by
  norm_num [discriminant, a, b]

theorem discriminant_ne_zero : discriminant ≠ 0 := by
  rw [discriminant_exact]
  norm_num

/-- Explicit polynomial needed for a source-coefficient weld to an
actual selected WeierstrassCurve ℚ, not an unidentified rank oracle. -/
def cubic : Polynomial ℤ :=
  Polynomial.X ^ 3 +
    Polynomial.C a * Polynomial.X +
    Polynomial.C b

theorem cubic_apply (x : ℤ) :
    cubic.eval x = x ^ 3 - 66 * x + 289 := by
  simp [cubic, a, b]
  ring

/-- The integer literal source coefficients are the exact rationals
used by the targeted elliptic model, not an unspecified curve. -/
theorem coefficient_dictionary :
    ((a : ℚ) = -66) ∧ ((b : ℚ) = 289) := by
  norm_num [a,b]

/-- Two actual integral points on the selected rational curve. Their
existence alone proves neither independence nor Mordell-Weil rank. -/
theorem integral_point_zero :
    (17 : ℤ) ^ 2 = (0 : ℤ) ^ 3 - 66 * 0 + 289 := by
  norm_num

theorem integral_point_twelve :
    (35 : ℤ) ^ 2 = (12 : ℤ) ^ 3 - 66 * 12 + 289 := by
  norm_num


end
end BSDCohomology.SelectedSourceCurve
