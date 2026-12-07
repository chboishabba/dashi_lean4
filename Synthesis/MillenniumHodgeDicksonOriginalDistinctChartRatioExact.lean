import Synthesis.MillenniumHodgeDicksonConeChartEqualityExact
import Mathlib.RingTheory.Localization.Away.Basic

/-! Distinct original coordinates on a common nonvanishing field-valued
chart. This is the pointwise projective ratio cocycle, not yet a
scheme-level localization isomorphism or a cycle-class theorem. -/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section

variable {F : Type*} [Field F]

def originalChartRatio (e : ActualSourceOpen →+* F)
    (i j : Option OriginalCoord) : F :=
  e (coneAffineValue i) / e (coneAffineValue j)

theorem originalChartRatio_self (e : ActualSourceOpen →+* F)
    (i : Option OriginalCoord) (hi : e (coneAffineValue i) ≠ 0) :
    originalChartRatio e i i = 1 := by
  exact div_self hi

theorem originalChartRatio_cocycle (e : ActualSourceOpen →+* F)
    (i j k : Option OriginalCoord) (hj : e (coneAffineValue j) ≠ 0)
    (hk : e (coneAffineValue k) ≠ 0) :
    originalChartRatio e i j * originalChartRatio e j k =
      originalChartRatio e i k := by
  unfold originalChartRatio
  field_simp [hj, hk]

theorem originalChartRatio_inverse (e : ActualSourceOpen →+* F)
    (i j : Option OriginalCoord) (hi : e (coneAffineValue i) ≠ 0)
    (hj : e (coneAffineValue j) ≠ 0) :
    originalChartRatio e i j * originalChartRatio e j i = 1 := by
  rw [originalChartRatio_cocycle e i j i hj hi, originalChartRatio_self e i hi]

theorem originalChartRatio_h (e : ActualSourceOpen →+* F)
    (i : Option OriginalCoord) :
    originalChartRatio e i none = e (coneAffineValue i) := by
  simp [originalChartRatio, coneAffineValue]

/-- Actual homogeneous polynomial cross equality survives a change
of denominator, rather than merely equality of synthetic chart data. -/
theorem original_chart_cross_field_transport
    (e : ActualSourceOpen →+* F) (p q : ProjectiveAmbientPoly)
    (d : ℕ) (i j : Option OriginalCoord)
    (hi : e (coneAffineValue i) ≠ 0)
    (hj : e (coneAffineValue j) ≠ 0)
    (hpq : p-q ∈ actualConeIdeal)
    (hh : (p-q).IsHomogeneous d) :
    e (coneAtOne p) / (e (coneAffineValue i))^d *
      (originalChartRatio e i j)^d =
    e (coneAtOne q) / (e (coneAffineValue j))^d := by
  have h := congrArg e ((homogeneous_chart_equality p q d hh).mp hpq)
  rw [h]
  unfold originalChartRatio
  rw [div_pow]
  field_simp [hi, hj]

end
end DASHI.Hodge.DicksonCoupled
