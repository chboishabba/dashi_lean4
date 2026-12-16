import Synthesis.MillenniumHodgeDicksonOriginalDistinctChartRatioExact

/-! Ratios on the actual source-open ring after inverting the original
coordinates. The proof works in arbitrary commutative rings, including
nonreduced rings. This is the ring-level overlap receipt, not yet an
identification with every chart of the projective closure. -/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section

variable {R : Type*} [CommRing R]

def originalUnitChartRatio (e : ActualSourceOpen →+* R)
    (i j : Option OriginalCoord)
    (uj : Rˣ) (_hj : (uj : R) = e (coneAffineValue j)) : R :=
  e (coneAffineValue i) * (↑(uj⁻¹) : R)

theorem originalUnitChartRatio_self (e : ActualSourceOpen →+* R)
    (i : Option OriginalCoord) (ui : Rˣ)
    (hi : (ui : R) = e (coneAffineValue i)) :
    originalUnitChartRatio e i i ui hi = 1 := by
  unfold originalUnitChartRatio
  rw [← hi]
  exact ui.mul_inv

theorem originalUnitChartRatio_cocycle (e : ActualSourceOpen →+* R)
    (i j k : Option OriginalCoord) (uj uk : Rˣ)
    (hj : (uj : R) = e (coneAffineValue j))
    (hk : (uk : R) = e (coneAffineValue k)) :
    originalUnitChartRatio e i j uj hj *
      originalUnitChartRatio e j k uk hk =
      originalUnitChartRatio e i k uk hk := by
  unfold originalUnitChartRatio
  rw [← hj]
  calc
    _ = e (coneAffineValue i) *
          ((↑(uj⁻¹) : R) * ↑uj) * (↑(uk⁻¹) : R) := by ring
    _ = _ := by rw [uj.inv_mul]; ring

theorem originalUnitChartRatio_inverse (e : ActualSourceOpen →+* R)
    (i j : Option OriginalCoord) (ui uj : Rˣ)
    (hi : (ui : R) = e (coneAffineValue i))
    (hj : (uj : R) = e (coneAffineValue j)) :
    originalUnitChartRatio e i j uj hj *
      originalUnitChartRatio e j i ui hi = 1 := by
  rw [originalUnitChartRatio_cocycle e i j i uj ui hj hi,
    originalUnitChartRatio_self e i ui hi]

/-- Actual numerator equality transports on any unit-valued overlap.
No cancellation of a zero divisor or reduction to field points. -/
theorem original_unit_chart_numerator_transport
    (e : ActualSourceOpen →+* R) (p q : ProjectiveAmbientPoly)
    (d : ℕ) (i j : Option OriginalCoord) (ui uj : Rˣ)
    (hi : (ui : R) = e (coneAffineValue i))
    (hj : (uj : R) = e (coneAffineValue j))
    (hpq : p-q ∈ actualConeIdeal) (hh : (p-q).IsHomogeneous d) :
    (e (coneAtOne p) * (↑(ui⁻¹) : R)^d) *
      (originalUnitChartRatio e i j uj hj)^d =
      e (coneAtOne q) * (↑(uj⁻¹) : R)^d := by
  have h := congrArg e ((homogeneous_chart_equality p q d hh).mp hpq)
  rw [h]
  unfold originalUnitChartRatio
  rw [← hi, mul_pow]
  calc
    _ = e (coneAtOne q) *
        (((↑(ui⁻¹) : R) * ↑ui)^d) * (↑(uj⁻¹) : R)^d := by
          rw [mul_pow]
          ring
    _ = _ := by rw [ui.inv_mul, one_pow, mul_one]

end
end DASHI.Hodge.DicksonCoupled
