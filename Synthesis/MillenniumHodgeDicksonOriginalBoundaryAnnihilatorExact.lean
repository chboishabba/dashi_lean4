import Synthesis.MillenniumHodgeDicksonConeGradingExact

/-!
Section63 projective boundary obstruction on the ACTUAL original cone.

Multiplication by h is injective in ActualSourceOpen[X], giving the
existing full h-saturation. Multiplication by a projective coordinate
x_i is different: its degree-one cone image is C(a_i)*X; cancellation
holds precisely up to the source coordinate's annihilator. We do
not assume a_i is regular. This isolates the exact extra algebra
needed before treating every D_+(x_i) as the affine h-chart.
-/
namespace DASHI.Hodge.DicksonCoupled
open Polynomial
noncomputable section

/-- Exact boundary-coordinate kernel criterion, with the ORIGINAL
nonreduced source coordinate and the full homogeneous cone map. -/
theorem original_cone_coordinate_annihilator
    (i : OriginalCoord) (p : ProjectiveAmbientPoly) :
    (MvPolynomial.X (some i))*p ∈ actualConeIdeal ↔
      Polynomial.C (originalOpenCoord i) * actualConeMap p = 0 := by
  change actualConeMap ((MvPolynomial.X (some i))*p) = 0 ↔ _
  rw [map_mul, actualConeMap_coord]
  simp only [mul_assoc]
  constructor
  · intro h
    apply actualCone_X_regular
    calc
      Polynomial.X * (Polynomial.C (originalOpenCoord i) * actualConeMap p) =
        (Polynomial.C (originalOpenCoord i) * Polynomial.X) * actualConeMap p := by
          ring
      _ = 0 := h
  · intro h
    calc
      (Polynomial.C (originalOpenCoord i) * Polynomial.X) * actualConeMap p =
        Polynomial.X * (Polynomial.C (originalOpenCoord i) * actualConeMap p) := by
          ring
      _ = 0 := by rw [h, mul_zero]

/-- The affine h coordinate is regular with no extra source
hypothesis, contrasting with arbitrary original boundary coordinates. -/
theorem original_cone_h_annihilator
    (p : ProjectiveAmbientPoly) :
    (MvPolynomial.X none)*p ∈ actualConeIdeal ↔
      p ∈ actualConeIdeal := by
  simpa only [pow_one] using actualCone_h_saturated p 1

/-- If a particular original source coordinate has no annihilator,
then and ONLY THEN its projective cone multiplication can be
cancelled by this argument. This requires an independently proved
regularity hypothesis in the ACTUAL open ring. -/
theorem original_cone_coordinate_cancel_of_regular
    (i : OriginalCoord)
    (hregular : ∀ a : ActualSourceOpen,
      originalOpenCoord i * a = 0 → a = 0)
    (p : ProjectiveAmbientPoly) :
    (MvPolynomial.X (some i))*p ∈ actualConeIdeal ↔
      p ∈ actualConeIdeal := by
  rw [original_cone_coordinate_annihilator]
  constructor
  · intro h
    change actualConeMap p = 0
    ext n
    have hc := congrArg (fun q : Polynomial ActualSourceOpen => q.coeff n) h
    have hz : originalOpenCoord i * (actualConeMap p).coeff n = 0 := by
      simpa only [Polynomial.coeff_C_mul] using hc
    exact hregular _ hz
  · intro hp
    change actualConeMap p = 0 at hp
    rw [hp, mul_zero]

end
end DASHI.Hodge.DicksonCoupled
