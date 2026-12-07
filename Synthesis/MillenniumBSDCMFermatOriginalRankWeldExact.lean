import Synthesis.Donors.FermatTriangle
import Synthesis.MillenniumBSDCMCongruentOneRankReductionExact
import Synthesis.MillenniumBSDCMActualCentralMellinPositiveExact
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
Original selected E32 rank closure, source-written pending native acceptance.
Fermat's classical infinite descent is imported verbatim from
yachi/lean-playground (Apache-2.0), fa9f1abf44db835b54667120a3c545a7eb2c30e7.
DASHI owns only the signed triangle and same-object terminal integration.
No general finite-generation assumption, new axiom, or universal BSD claim.
-/

namespace Synthesis.Millennium.BSD

/-- The original signed triangle is normalized without changing its area
or its squared hypotenuse. The actual donor excludes that very witness. -/
theorem cmNoUnitAreaTriangle_pinnedFermat :
    ¬ CMHasRationalRightTriangleAreaOne := by
  rintro ⟨a, b, c, hpyth, harea, ha, hb⟩
  apply FermatTriangle.not_congruent_one
  refine ⟨|a|, |b|, c, abs_pos.mpr ha, abs_pos.mpr hb, ?_, ?_⟩
  · simpa only [sq_abs] using hpyth
  · rw [← abs_mul, harea]
    norm_num

theorem cmOriginalMordellWeil_ZRank_zero_pinnedFermat :
    Module.rank ℤ RationalProjectivePoint = 0 :=
  cmOriginalMordellWeil_ZRank_zero_of_noUnitAreaTriangle
    cmNoUnitAreaTriangle_pinnedFermat

/-- Use the analytic version of the order lemma: the totalized order
of a nonanalytic function is also zero and would not establish the endpoint. -/
theorem cmOriginalCompletedL_analyticOrderAt_one_zero_pinnedJacobi :
    analyticOrderAt cmCompletedEllipticLContinuation (1 : ℂ) = 0 := by
  have h := cmActualCompletedL_pinnedJacobi_nonvanishingContinuation
  exact (h.2.1.analyticAt (1 : ℂ)).analyticOrderAt_eq_zero.mpr h.2.2.2

/-- Selected original counted elliptic L-expression: rank zero,
actual initial-domain agreement, entire continuation and order zero.
The separate Mathlib minimal-reduction/LFunction dictionary and the
uncompleted nonvanishing-factor transport remain explicit scope checks. -/
theorem cmSelectedOriginalRankZero_and_completedLOrderZero :
    Module.rank ℤ RationalProjectivePoint = 0 ∧
    (∀ s : ℂ, (5 : ℝ) / 2 < s.re →
      cmCompletedEllipticLContinuation s = cmCompletedEllipticLInitial s) ∧
    Differentiable ℂ cmCompletedEllipticLContinuation ∧
    analyticOrderAt cmCompletedEllipticLContinuation (1 : ℂ) = 0 :=
  ⟨cmOriginalMordellWeil_ZRank_zero_pinnedFermat,
    cmActualCompletedL_pinnedJacobi_nonvanishingContinuation.1,
    cmActualCompletedL_pinnedJacobi_nonvanishingContinuation.2.1,
    cmOriginalCompletedL_analyticOrderAt_one_zero_pinnedJacobi⟩

#print axioms FermatTriangle.not_congruent_one
#print axioms cmNoUnitAreaTriangle_pinnedFermat
#print axioms cmOriginalMordellWeil_ZRank_zero_pinnedFermat
#print axioms cmOriginalCompletedL_analyticOrderAt_one_zero_pinnedJacobi
#print axioms cmSelectedOriginalRankZero_and_completedLOrderZero

end Synthesis.Millennium.BSD
