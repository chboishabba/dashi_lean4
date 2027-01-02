import YangMills.LiteralSU3WeakCouplingExtractionAndClayInputs

/-!
# Concrete finite coarse-plaquette extraction adapter

This module removes the former anonymous coarse-extraction proposition.  The
finite extraction map is explicit multiplication by a scalar, while the
same-object Wilson-versus-Gaussian comparison remains an explicit field of the
typed source data.
-/

noncomputable section

namespace RequestProject.YangMills

structure LiteralSU3CoarsePlaquetteComparisonData where
  W : SU3Matrix
  c_ext : ℝ
  wilsonExpectation gaussianExpectation normalizedCollarError : ℝ
  normalizedCollarError_nonneg : 0 ≤ normalizedCollarError
  expectation_difference_bound :
    |wilsonExpectation - gaussianExpectation| ≤
      normalizedCollarError *
        |literalSU3CoarsePlaquetteObservable W|

def literalSU3CoarsePlaquetteExtractionSource_of_comparison
    (data : LiteralSU3CoarsePlaquetteComparisonData) :
    LiteralSU3CoarsePlaquetteExtractionSource :=
  { W := data.W
    observable := literalSU3CoarsePlaquetteObservable data.W
    observable_eq := rfl
    Cproj := |data.c_ext|
    Cproj_nonneg := abs_nonneg _
    extraction :=
      { toFun := fun x => data.c_ext * x
        map_add' := by
          intro x y
          ring
        map_smul' := by
          intro a x
          ring }
    extraction_bound := by
      intro x
      change |data.c_ext * x| ≤ |data.c_ext| * |x|
      rw [abs_mul]
    wilsonExpectation := data.wilsonExpectation
    gaussianExpectation := data.gaussianExpectation
    normalizedCollarError := data.normalizedCollarError
    normalizedCollarError_nonneg := data.normalizedCollarError_nonneg
    expectation_difference_bound := data.expectation_difference_bound }

theorem literalSU3CoarsePlaquetteExtractionSource_of_comparison_remainder_bound
    (data : LiteralSU3CoarsePlaquetteComparisonData) :
    |(literalSU3CoarsePlaquetteExtractionSource_of_comparison data).remainder| ≤
      2 * |data.c_ext| * data.normalizedCollarError := by
  exact
    (literalSU3CoarsePlaquetteExtractionSource_of_comparison data).remainder_bound

end RequestProject.YangMills
