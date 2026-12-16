import Synthesis.MillenniumHodgeDicksonConeChartEqualityExact

/-! Cancellation of the ORIGINAL homogenizing coordinate in the
full homogeneous-cone ideal, before quotienting or restricting
to geometric field points. The result is valid for arbitrary
numerators and retains embedded and nilpotent information.
-/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section

/-- Schematic cancellation of the same power of h on both sides. -/
theorem original_cone_h_power_cancel (p q : ProjectiveAmbientPoly)
    (n : ℕ) :
    (MvPolynomial.X none)^n * p -
      (MvPolynomial.X none)^n * q ∈ actualConeIdeal ↔
    p - q ∈ actualConeIdeal := by
  rw [← mul_sub]
  exact actualCone_h_saturated (p-q) n

/-- The original cone ideal is h-saturated even for differences
without a homogeneity hypothesis. This is stronger than matching
affine field points on the h=1 chart. -/
theorem original_cone_h_power_difference_zero
    (p q : ProjectiveAmbientPoly) (n : ℕ)
    (hpq : (MvPolynomial.X none)^n * p =
      (MvPolynomial.X none)^n * q) :
    p - q ∈ actualConeIdeal := by
  apply (original_cone_h_power_cancel p q n).mp
  rw [hpq, sub_self]
  exact Ideal.zero_mem _

/-- Exact reverse reconstruction from the original homogeneous
h-chart criterion, retaining ideal membership in BOTH directions. -/
theorem original_cone_homogeneous_bidi (p q : ProjectiveAmbientPoly)
    (d n : ℕ) (hh : (p-q).IsHomogeneous d) :
    (MvPolynomial.X none)^n * p -
      (MvPolynomial.X none)^n * q ∈ actualConeIdeal ↔
    coneAtOne p = coneAtOne q := by
  rw [original_cone_h_power_cancel]
  exact homogeneous_chart_equality p q d hh

end
end DASHI.Hodge.DicksonCoupled
