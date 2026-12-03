import Synthesis.MillenniumHodgeDicksonAllCoordinatePowerLocalizationExact

/-!
Section65: literal quotient-ring principal opens at EVERY original
projective homogeneous coordinate (including the boundary h=0).

This constructs the genuine localization of the original graded cone
QUOTIENT at each homogeneous generator, without pretending that its
full localization is already the degree-zero Proj chart. The latter
is the next graded-subring constructor and cannot be replaced by the
affine h=1 localization or by field-point cancellations.
-/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section

abbrev OriginalConeCoordinateRing :=
  ProjectiveAmbientPoly ⧸ actualConeIdeal

/-- Preserve a projective variable's original quotient class. -/
def originalConeCoordinateClass (j : Option OriginalCoord) :
    OriginalConeCoordinateRing :=
  Ideal.Quotient.mk actualConeIdeal (MvPolynomial.X j)

/-- The total localized ring at an ACTUAL original homogeneous
coordinate. This includes coordinate boundary and nonreduced fibres. -/
abbrev OriginalConeCoordinateLocalization (j : Option OriginalCoord) :=
  Localization.Away (originalConeCoordinateClass j)

def originalConeCoordinateLocalizationMap (j : Option OriginalCoord) :
    OriginalConeCoordinateRing →+*
      OriginalConeCoordinateLocalization j :=
  algebraMap _ _

/-- The chart generator is invertible in its own principal open,
with no need for regularity of the underlying coordinate. -/
theorem originalConeCoordinateLocalization_unit
    (j : Option OriginalCoord) :
    IsUnit (originalConeCoordinateLocalizationMap j
      (originalConeCoordinateClass j)) := by
  have hu := IsLocalization.map_units
    (OriginalConeCoordinateLocalization j)
    (⟨originalConeCoordinateClass j, 1, pow_one _⟩ :
      Submonoid.powers (originalConeCoordinateClass j))
  simpa [originalConeCoordinateLocalizationMap] using hu

/-- Canonical original polynomial numerator map, factoring through
the ORIGINAL cone ideal before entering the principal-open ring. -/
def originalConeChartNumeratorMap (j : Option OriginalCoord) :
    ProjectiveAmbientPoly →+*
      OriginalConeCoordinateLocalization j :=
  (originalConeCoordinateLocalizationMap j).comp
    (Ideal.Quotient.mk actualConeIdeal)

/-- Every original cone equation remains zero after localization;
this retains the scheme-theoretic source, including nilpotents. -/
theorem originalConeChartNumerator_vanish
    (j : Option OriginalCoord) (p : ProjectiveAmbientPoly)
    (hp : p ∈ actualConeIdeal) :
    originalConeChartNumeratorMap j p = 0 := by
  unfold originalConeChartNumeratorMap
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

/-- The localized ORIGINAL homogenizing generator is explicitly a
unit on the h chart; this uses the same general principal-open owner
as ALL coordinate charts. -/
theorem originalConeHChart_denominator_unit :
    IsUnit (originalConeChartNumeratorMap none
      (MvPolynomial.X none)) := by
  simpa [originalConeChartNumeratorMap,
    originalConeCoordinateClass] using
      originalConeCoordinateLocalization_unit none

end
end DASHI.Hodge.DicksonCoupled
