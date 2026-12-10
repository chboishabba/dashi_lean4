import Mathlib

/-! Exact algebra mirror of
DASHI.Physics.Gravity.EngineeredGravityF8SourceContactExact.
No analytic or physical source admission. -/
namespace AgdaMirror.F8SourceContact

theorem polarizationDifference (h g h0 g0 : ℝ) :
    h*g-h0*g0 = (h-h0)*g+h0*(g-g0) := by ring

theorem contactDifference (h g ht gt hd gd : ℝ) :
    (ht*g+h*gt)-(hd*g+h*gd) = (ht-hd)*g+h*(gt-gd) := by ring

theorem signedSourceTelescope (raw pairRaw pairTT hol off : ℝ) :
    off+(hol-off)+(pairTT-hol)+(pairRaw-pairTT)+(raw-pairRaw)=raw := by ring

theorem reducedSourceDifference (raw declared actual : ℝ) :
    (raw-declared)-(raw-actual)=actual-declared := by ring

end AgdaMirror.F8SourceContact
