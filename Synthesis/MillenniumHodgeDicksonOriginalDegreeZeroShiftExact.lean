import Synthesis.MillenniumHodgeDicksonOriginalDegreeZeroChartValuesExact

/-!
Section71 Hodge: original cone degree-zero expressions are invariant
under multiplying numerator and denominator by the SAME chart
coordinate. This is the local fraction equivalence needed before
a graded degree-zero ring can be extracted. It works in the actual
cone ideal quotient and away-localization, including nonreduced
boundary charts. No projective gluing or Hodge cycle class is claimed.
-/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section

/-- One step of degree-shift cancellation. The witness of homogeneity
is recorded explicitly and not inferred from a pointwise chart. -/
theorem originalChartDegreeZeroValue_shift
    (j : Option OriginalCoord)
    (p : ProjectiveAmbientPoly) (d : ℕ)
    (hp : p.IsHomogeneous d)
    (hshift : (MvPolynomial.X j * p).IsHomogeneous (d+1)) :
    originalChartDegreeZeroValue j (MvPolynomial.X j * p) (d+1) hshift =
      originalChartDegreeZeroValue j p d hp := by
  unfold originalChartDegreeZeroValue
  rw [map_mul, pow_add]
  change
    ((originalChartDenominatorUnit j : OriginalConeCoordinateLocalization j) *
       originalConeChartNumeratorMap j p) *
      ((↑((originalChartDenominatorUnit j)⁻¹) :
          OriginalConeCoordinateLocalization j)^d *
        (↑((originalChartDenominatorUnit j)⁻¹) :
          OriginalConeCoordinateLocalization j)) =
    originalConeChartNumeratorMap j p *
      ((↑((originalChartDenominatorUnit j)⁻¹) :
          OriginalConeCoordinateLocalization j)^d)
  simp [mul_assoc, mul_left_comm, mul_comm]

/-- Same-degree original numerator equality modulo the actual cone
ideal propagates to all projective principal opens, without cancelling
a potentially zero-divisor boundary coordinate. -/
theorem originalChartDegreeZeroValue_congr
    (j : Option OriginalCoord)
    (p q : ProjectiveAmbientPoly) (d : ℕ)
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (h : p-q ∈ actualConeIdeal) :
    originalChartDegreeZeroValue j p d hp =
      originalChartDegreeZeroValue j q d hq := by
  have hz := originalConeChartNumerator_vanish j (p-q) h
  have heq : originalConeChartNumeratorMap j p =
      originalConeChartNumeratorMap j q := by
    have hm : originalConeChartNumeratorMap j p -
        originalConeChartNumeratorMap j q = 0 := by
      simpa only [map_sub] using hz
    exact sub_eq_zero.mp hm
  simp only [originalChartDegreeZeroValue, heq]

end
end DASHI.Hodge.DicksonCoupled
