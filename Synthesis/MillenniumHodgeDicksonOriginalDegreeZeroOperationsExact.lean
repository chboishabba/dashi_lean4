import Synthesis.MillenniumHodgeDicksonOriginalDegreeZeroShiftExact

/-!
Section72 — operations of original homogeneous degree-zero chart
representatives in the ACTUAL projective cone quotient localization.

This is the next constructive step toward the graded degree-zero
subring. Numerators must carry their actual homogeneous-degree proof;
no pointwise substitution, reducedness or cancellation of zero divisors
is used. We do not assert that these representatives exhaust the
degree-zero part of the localized graded quotient.
-/
namespace DASHI.Hodge.DicksonCoupled
noncomputable section

/-- Source addition at one common homogeneous degree is compatible
with the actual quotient-localized projective chart. -/
theorem originalChartDegreeZeroValue_add
    (j : Option OriginalCoord) (p q : ProjectiveAmbientPoly)
    (d : ℕ) (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (hs : (p+q).IsHomogeneous d) :
    originalChartDegreeZeroValue j (p+q) d hs =
      originalChartDegreeZeroValue j p d hp +
        originalChartDegreeZeroValue j q d hq := by
  simp [originalChartDegreeZeroValue, map_add, add_mul]

/-- Additive inverse works on the ACTUAL scheme-theoretic chart,
without requiring any source coordinate to be regular. -/
theorem originalChartDegreeZeroValue_neg
    (j : Option OriginalCoord) (p : ProjectiveAmbientPoly)
    (d : ℕ) (hp : p.IsHomogeneous d)
    (hn : (-p).IsHomogeneous d) :
    originalChartDegreeZeroValue j (-p) d hn =
      -originalChartDegreeZeroValue j p d hp := by
  simp [originalChartDegreeZeroValue, map_neg]

/-- Subtraction is compatible with the original homogeneous degree
and therefore with equality of actual source cone relations. -/
theorem originalChartDegreeZeroValue_sub
    (j : Option OriginalCoord) (p q : ProjectiveAmbientPoly)
    (d : ℕ) (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (hs : (p-q).IsHomogeneous d) :
    originalChartDegreeZeroValue j (p-q) d hs =
      originalChartDegreeZeroValue j p d hp -
        originalChartDegreeZeroValue j q d hq := by
  simp [originalChartDegreeZeroValue, map_sub, sub_mul]

/-- Degree-zero constants use an actual numerator map, not a
second independent copy of the source coordinate ring. -/
theorem originalChartDegreeZeroValue_degree_zero
    (j : Option OriginalCoord) (p : ProjectiveAmbientPoly)
    (hp : p.IsHomogeneous 0) :
    originalChartDegreeZeroValue j p 0 hp =
      originalConeChartNumeratorMap j p := by
  simp [originalChartDegreeZeroValue]

/-- Addition is independent of the chosen SAME-DEGREE numerator
modulo actualConeIdeal. This is an explicit descent compatibility
weld, not yet a complete universal quotient construction. -/
theorem originalChartDegreeZeroValue_add_congr
    (j : Option OriginalCoord)
    (p p' q q' : ProjectiveAmbientPoly)
    (d : ℕ)
    (hp : p.IsHomogeneous d) (hp' : p'.IsHomogeneous d)
    (hq : q.IsHomogeneous d) (hq' : q'.IsHomogeneous d)
    (hps : (p+q).IsHomogeneous d)
    (hqs : (p'+q').IsHomogeneous d)
    (heqp : p-p' ∈ actualConeIdeal)
    (heqq : q-q' ∈ actualConeIdeal) :
    originalChartDegreeZeroValue j (p+q) d hps =
      originalChartDegreeZeroValue j (p'+q') d hqs := by
  rw [originalChartDegreeZeroValue_add j p q d hp hq hps,
    originalChartDegreeZeroValue_add j p' q' d hp' hq' hqs]
  rw [originalChartDegreeZeroValue_congr j p p' d hp hp' heqp,
    originalChartDegreeZeroValue_congr j q q' d hq hq' heqq]

end
end DASHI.Hodge.DicksonCoupled
