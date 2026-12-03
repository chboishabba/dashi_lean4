import Synthesis.MillenniumHodgeDicksonOriginalUnitChartRatioExact

/-! Actual principal-open localizations of the original source ring.
These invert a product of original coordinates; no reducedness or
field-valued point assumption is used. They describe overlaps inside
the original h=1 source open, not the entire projective closure. -/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section

def originalOverlapDenominator (i j k : Option OriginalCoord) : ActualSourceOpen :=
  coneAffineValue i * coneAffineValue j * coneAffineValue k

abbrev OriginalTripleOverlap (i j k : Option OriginalCoord) :=
  Localization.Away (originalOverlapDenominator i j k)

def originalOverlapMap (i j k : Option OriginalCoord) :
    ActualSourceOpen →+* OriginalTripleOverlap i j k :=
  algebraMap _ _

theorem originalOverlap_product_unit (i j k : Option OriginalCoord) :
    IsUnit (originalOverlapMap i j k (coneAffineValue i) *
      originalOverlapMap i j k (coneAffineValue j) *
      originalOverlapMap i j k (coneAffineValue k)) := by
  have h := IsLocalization.map_units (OriginalTripleOverlap i j k)
    (⟨originalOverlapDenominator i j k, 1, pow_one _⟩ :
      Submonoid.powers (originalOverlapDenominator i j k))
  simpa [originalOverlapMap, originalOverlapDenominator, map_mul] using h

theorem originalOverlap_coordinate_units (i j k : Option OriginalCoord) :
    IsUnit (originalOverlapMap i j k (coneAffineValue i)) ∧
    IsUnit (originalOverlapMap i j k (coneAffineValue j)) ∧
    IsUnit (originalOverlapMap i j k (coneAffineValue k)) := by
  have h := originalOverlap_product_unit i j k
  have hij := isUnit_of_mul_isUnit_left h
  exact ⟨isUnit_of_mul_isUnit_left hij, isUnit_of_mul_isUnit_right hij,
    isUnit_of_mul_isUnit_right h⟩

/-- The existing unit-chart cocycle is inhabited on the actual
triple localization, not merely on an externally supplied ring. -/
theorem originalTripleOverlap_cocycle (i j k : Option OriginalCoord) :
    ∃ ui uj uk : (OriginalTripleOverlap i j k)ˣ,
      ∃ (hi : (ui : OriginalTripleOverlap i j k) =
          originalOverlapMap i j k (coneAffineValue i))
        (hj : (uj : OriginalTripleOverlap i j k) =
          originalOverlapMap i j k (coneAffineValue j))
        (hk : (uk : OriginalTripleOverlap i j k) =
          originalOverlapMap i j k (coneAffineValue k)),
      originalUnitChartRatio (originalOverlapMap i j k) i j uj hj *
        originalUnitChartRatio (originalOverlapMap i j k) j k uk hk =
        originalUnitChartRatio (originalOverlapMap i j k) i k uk hk ∧
      originalUnitChartRatio (originalOverlapMap i j k) i j uj hj *
        originalUnitChartRatio (originalOverlapMap i j k) j i ui hi = 1 := by
  obtain ⟨⟨ui,hi⟩,⟨uj,hj⟩,⟨uk,hk⟩⟩ := originalOverlap_coordinate_units i j k
  exact ⟨ui,uj,uk,hi,hj,hk,
    originalUnitChartRatio_cocycle _ i j k uj uk hj hk,
    originalUnitChartRatio_inverse _ i j ui uj hi hj⟩

/-- Double overlaps are the same construction with the original
homogenizing coordinate, whose affine value is one. -/
abbrev OriginalDoubleOverlap (i j : Option OriginalCoord) :=
  OriginalTripleOverlap i j none

theorem originalDoubleOverlap_units (i j : Option OriginalCoord) :
    IsUnit (originalOverlapMap i j none (coneAffineValue i)) ∧
    IsUnit (originalOverlapMap i j none (coneAffineValue j)) :=
  ⟨(originalOverlap_coordinate_units i j none).1,
    (originalOverlap_coordinate_units i j none).2.1⟩

end
end DASHI.Hodge.DicksonCoupled
