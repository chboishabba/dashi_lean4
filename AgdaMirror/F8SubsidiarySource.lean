import Mathlib

/-! W106 entrywise mirror of the original source and subsidiary receiver.
No analytic Bianchi, causal wave or physical-admission theorem is asserted. -/
namespace AgdaMirror.F8SubsidiarySource

theorem totalSourceResidual (raw declared actual reduced : ℝ) :
    raw - reduced - actual =
      (declared - actual) - (reduced - raw + declared) := by ring

theorem subsidiaryForcing (raw declared actual reduced : ℝ) :
    2 * reduced + 2 * actual =
      2 * (raw + (actual - declared) + (reduced - raw + declared)) := by ring

theorem skewReopen (a b : ℝ) :
    (a+b)/2+(a-b)/2 = a := by ring

theorem robinReopen (f reduced raw declared d n k : ℝ) :
    2*(f+reduced)+d+n-k =
      2*(f+raw+((d+n-k)/2-declared)+(reduced-raw+declared)) := by ring

end AgdaMirror.F8SubsidiarySource
