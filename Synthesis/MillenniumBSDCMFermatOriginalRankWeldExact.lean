import Mathlib.Analysis.Analytic.Uniqueness
import Synthesis.Donors.FermatTriangle
import Synthesis.MillenniumBSDCMCongruentOneRankReductionExact
import Synthesis.MillenniumBSDCMActualCentralMellinPositiveExact
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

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

/-- Selected original completed elliptic L-expression: rank zero,
actual initial-domain agreement, entire continuation and order zero.
The initial expression uses the literal Mathlib LSeries; its existing
minimal-reduction/coefficient proof chain requires native replay. -/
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


/-- All original rational points, not merely a finite search, belong to
the four-point set already classified by the actual torsion owner. -/
theorem cmOriginalRationalPoints_four_pinnedFermat
    (P : RationalProjectivePoint) :
    P = 0 ∨ P = rationalZeroTorsionPoint ∨
      P = rationalOneTorsionPoint ∨ P = rationalMinusOneTorsionPoint := by
  apply (rationalTwoTorsion_classification P).mp
  exact cmNoUnitAreaTriangle_forces_allRationalTwoTorsion
    cmNoUnitAreaTriangle_pinnedFermat P

/-- Remove the exact completion factor from the SAME existing function.
Mathlib's reciprocal Gamma is entire, including at nonpositive integers;
no division by a singular Gamma value in the initial-domain proof. -/
noncomputable def cmOriginalUncompletedLContinuation (s : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ * ((cmEta32DecayRate : ℂ) ^ (-s))⁻¹ *
    cmCompletedEllipticLContinuation s

private theorem cmCompletionRate_ne_zero : (cmEta32DecayRate : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt cmEta32DecayRate_pos)

private theorem cmCompletionPower_ne_zero (s : ℂ) :
    (cmEta32DecayRate : ℂ) ^ (-s) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl cmCompletionRate_ne_zero)

theorem cmOriginalUncompletedLContinuation_entire :
    Differentiable ℂ cmOriginalUncompletedLContinuation := by
  have hp : Differentiable ℂ (fun s : ℂ => (cmEta32DecayRate : ℂ) ^ (-s)) :=
    differentiable_neg.const_cpow (Or.inl cmCompletionRate_ne_zero)
  exact (Complex.differentiable_one_div_Gamma.mul
    (hp.inv cmCompletionPower_ne_zero)).mul cmCompletedEllipticLContinuation_entire

/-- The initial series is the literal Mathlib LSeries of cmWeierstrass,
not a replacement counted or formal series. -/
theorem cmOriginalUncompletedLContinuation_agrees_mathlib
    (s : ℂ) (hs : (5 : ℝ) / 2 < s.re) :
    cmOriginalUncompletedLContinuation s = cmWeierstrass.LSeries s := by
  have hg : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp := cmCompletionPower_ne_zero s
  unfold cmOriginalUncompletedLContinuation
  rw [cmActualCompletedL_agreesInitial_pinnedJacobi s hs]
  unfold cmCompletedEllipticLInitial
  rw [cmLSeries_is_literal_mathlib_LSeries]
  field_simp [hg, hp] <;> ring

theorem cmOriginalUncompletedLContinuation_central_ne_zero :
    cmOriginalUncompletedLContinuation 1 ≠ 0 := by
  unfold cmOriginalUncompletedLContinuation
  exact mul_ne_zero
    (mul_ne_zero (inv_ne_zero (by rw [Complex.Gamma_one]; norm_num))
      (inv_ne_zero (cmCompletionPower_ne_zero 1)))
    cmCompletedEllipticLContinuation_central_ne_zero

theorem cmOriginalUncompletedLContinuation_order_zero :
    analyticOrderAt cmOriginalUncompletedLContinuation (1 : ℂ) = 0 :=
  (cmOriginalUncompletedLContinuation_entire.analyticAt (1 : ℂ)).
    analyticOrderAt_eq_zero.mpr cmOriginalUncompletedLContinuation_central_ne_zero

/-- Selected weak BSD on the actual original rational point module and
the entire continuation of the literal Mathlib elliptic LSeries.
Both zero ranks are proved by existing original producers, not supplied
as hypotheses. Native acceptance remains mandatory. -/
theorem cmSelectedOriginalWeakBSD_rank_zero :
    Module.rank ℤ RationalProjectivePoint = 0 ∧
    (∀ s : ℂ, (5 : ℝ) / 2 < s.re →
      cmOriginalUncompletedLContinuation s = cmWeierstrass.LSeries s) ∧
    Differentiable ℂ cmOriginalUncompletedLContinuation ∧
    analyticOrderAt cmOriginalUncompletedLContinuation (1 : ℂ) = 0 :=
  ⟨cmOriginalMordellWeil_ZRank_zero_pinnedFermat,
    cmOriginalUncompletedLContinuation_agrees_mathlib,
    cmOriginalUncompletedLContinuation_entire,
    cmOriginalUncompletedLContinuation_order_zero⟩

#print axioms cmOriginalRationalPoints_four_pinnedFermat
#print axioms cmOriginalUncompletedLContinuation_entire
#print axioms cmOriginalUncompletedLContinuation_agrees_mathlib
#print axioms cmSelectedOriginalWeakBSD_rank_zero


/-- Close the remaining presentation seam: the literal Mathlib
elliptic point group itself has exponent two.  The existing original
additive equivalence transports the already proved actual statement. -/
theorem cmLiteralMathlibPoint_two_nsmul_zero
    (P : cmWeierstrass.toAffine.Point) : (2 : ℕ) • P = 0 := by
  obtain ⟨Q, rfl⟩ := rationalProjectivePointAddEquivMathlib.surjective P
  rw [← rationalProjectivePointAddEquivMathlib.map_nsmul,
    cmNoUnitAreaTriangle_forces_allRationalTwoTorsion
      cmNoUnitAreaTriangle_pinnedFermat Q,
    rationalProjectivePointAddEquivMathlib.map_zero]

theorem cmLiteralMathlibMordellWeil_rank_zero :
    Module.rank ℤ cmWeierstrass.toAffine.Point = 0 := by
  have hT : AddMonoid.IsTorsion cmWeierstrass.toAffine.Point := by
    intro P
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨2, by norm_num, cmLiteralMathlibPoint_two_nsmul_zero P⟩
  exact (rank_eq_zero_iff_isTorsion
    (R := ℤ) (M := cmWeierstrass.toAffine.Point)).mpr
    ((AddMonoid.isTorsion_iff_isTorsion_int).mp hT)

/-- Both original sides of selected weak BSD now literally use
Mathlib's curve: no custom point carrier appears in the conclusion. -/
theorem cmLiteralMathlibSelectedWeakBSD_rank_zero :
    Module.rank ℤ cmWeierstrass.toAffine.Point = 0 ∧
    (∀ s : ℂ, (5 : ℝ) / 2 < s.re →
      cmOriginalUncompletedLContinuation s = cmWeierstrass.LSeries s) ∧
    Differentiable ℂ cmOriginalUncompletedLContinuation ∧
    analyticOrderAt cmOriginalUncompletedLContinuation (1 : ℂ) = 0 :=
  ⟨cmLiteralMathlibMordellWeil_rank_zero,
    cmSelectedOriginalWeakBSD_rank_zero.2⟩

#print axioms cmLiteralMathlibPoint_two_nsmul_zero
#print axioms cmLiteralMathlibSelectedWeakBSD_rank_zero


/-- Uniqueness on the actual initial half-plane rules out arbitrary
choices of continuation in the selected analytic rank statement. -/
theorem cmLiteralMathlibContinuation_unique (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (ha : ∀ s : ℂ, (5 : ℝ)/2 < s.re → f s = cmWeierstrass.LSeries s) :
    f = cmOriginalUncompletedLContinuation := by
  have hfn : AnalyticOnNhd ℂ f Set.univ :=
    fun s _ => hf.analyticAt s
  have hgn : AnalyticOnNhd ℂ cmOriginalUncompletedLContinuation Set.univ :=
    fun s _ => cmOriginalUncompletedLContinuation_entire.analyticAt s
  have hh : {s : ℂ | (5 : ℝ)/2 < s.re} ∈ 𝓝 (3 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  apply hfn.eq_of_eventuallyEq hgn (z₀ := (3 : ℂ))
  filter_upwards [hh] with s hs
  exact (ha s hs).trans (cmOriginalUncompletedLContinuation_agrees_mathlib s hs).symm

theorem cmLiteralMathlibAnyEntireContinuation_order_zero (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (ha : ∀ s : ℂ, (5 : ℝ)/2 < s.re → f s = cmWeierstrass.LSeries s) :
    analyticOrderAt f (1 : ℂ) = 0 := by
  rw [cmLiteralMathlibContinuation_unique f hf ha]
  exact cmOriginalUncompletedLContinuation_order_zero

#print axioms cmLiteralMathlibContinuation_unique
#print axioms cmLiteralMathlibAnyEntireContinuation_order_zero

end Synthesis.Millennium.BSD
