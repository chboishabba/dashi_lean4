import Synthesis.MillenniumHodgeDicksonOriginalProjectivePrincipalOpenExact

/-!
Section66: constructive degree-zero HOMOGENEOUS chart expressions of
the actual cone quotient at every original projective generator.

An expression of weight zero is represented by a numerator that is
homogeneous of degree d divided by the dth power of the same original
coordinate, in the true Localization.Away quotient ring. We do NOT
identify these expressions with the entire Proj chart ring without
proving the requisite graded localization and gluing theorems.
Nothing assumes boundary-coordinate regularity or reducedness.
-/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section

/-- The original projective chart generator already has an actual
inverse in its principal-open localization. -/
def originalChartDenominatorUnit (j : Option OriginalCoord) :
    (OriginalConeCoordinateLocalization j)ˣ :=
  (originalConeCoordinateLocalization_unit j).unit

theorem originalChartDenominatorUnit_spec
    (j : Option OriginalCoord) :
    ((originalChartDenominatorUnit j :
      (OriginalConeCoordinateLocalization j)ˣ) :
      OriginalConeCoordinateLocalization j) =
      originalConeCoordinateLocalizationMap j
        (originalConeCoordinateClass j) := by
  rfl

/-- A genuine degree-balanced fraction in the ACTUAL original cone
quotient's principal open. The homogeneous-degree proof is part of the
source witness, not discarded by taking only affine points. -/
def originalChartDegreeZeroValue
    (j : Option OriginalCoord) (p : ProjectiveAmbientPoly)
    (d : ℕ) (_hp : p.IsHomogeneous d) :
    OriginalConeCoordinateLocalization j :=
  originalConeChartNumeratorMap j p *
    ((↑((originalChartDenominatorUnit j)⁻¹) :
      OriginalConeCoordinateLocalization j) ^ d)

/-- The zero numerator is zero on ALL original charts, including the
h=0 boundary where the coordinate need not be regular. -/
theorem originalChartDegreeZeroValue_zero
    (j : Option OriginalCoord) (d : ℕ)
    (hz : (0 : ProjectiveAmbientPoly).IsHomogeneous d) :
    originalChartDegreeZeroValue j 0 d hz = 0 := by
  simp [originalChartDegreeZeroValue]

/-- Original homogeneous cone relations vanish in any degree-balanced
representation, so quotient equations are retained scheme-theoretically. -/
theorem originalChartDegreeZeroValue_cone_zero
    (j : Option OriginalCoord) (p : ProjectiveAmbientPoly)
    (d : ℕ) (hp : p.IsHomogeneous d)
    (hcone : p ∈ actualConeIdeal) :
    originalChartDegreeZeroValue j p d hp = 0 := by
  simp [originalChartDegreeZeroValue,
    originalConeChartNumerator_vanish j p hcone]

/-- The degree-balanced value of the very chart generator is one.
This identity holds at EVERY generator; no extra source-coordinate
non-zero-divisor hypothesis is necessary because that coordinate has
been inverted in its own principal open. -/
theorem originalChartDegreeZeroValue_generator
    (j : Option OriginalCoord)
    (hj : (MvPolynomial.X j).IsHomogeneous 1) :
    originalChartDegreeZeroValue j (MvPolynomial.X j) 1 hj = 1 := by
  unfold originalChartDegreeZeroValue
  change (originalChartDenominatorUnit j : OriginalConeCoordinateLocalization j) *
    ((↑((originalChartDenominatorUnit j)⁻¹) :
      OriginalConeCoordinateLocalization j) ^ 1) = 1
  simp

/-- Multiplication of degree-balanced representatives retains exact
original numerator products and adds their homogeneous degrees. The
result is stated as a value identity without forging a homogeneous
proof from an unverified grading API. -/
theorem originalChartDegreeZeroValue_mul
    (j : Option OriginalCoord)
    (p q : ProjectiveAmbientPoly) (d e : ℕ)
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e)
    (hpq : (p*q).IsHomogeneous (d+e)) :
    originalChartDegreeZeroValue j (p*q) (d+e) hpq =
      originalChartDegreeZeroValue j p d hp *
        originalChartDegreeZeroValue j q e hq := by
  simp only [originalChartDegreeZeroValue, map_mul, pow_add]
  ring

end
end DASHI.Hodge.DicksonCoupled
