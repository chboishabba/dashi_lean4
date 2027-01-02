import Mathlib
import YangMills.LiteralSU3CoarsePlaquetteCollarIntegral
import YangMills.LiteralSU3WeakCouplingExtractionAndClayInputs

/-!
# Fibre-valued coarse plaquette extraction

This is the source-native bridge from the literal normalized collar fibre to
the weak-coupling remainder estimate.  Unlike the legacy scalar adapter, the
expectations here are the normalized Wilson and Gaussian integrals of the
same assembled coarse observable on one selected fibre.
-/

noncomputable section

namespace RequestProject.YangMills

structure LiteralSU3CoarsePlaquetteCollarExtractionSource
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  comparison :
    LiteralSU3CoarsePlaquetteCollarIntegralData x₀ R β u_col u_ext
  Cproj : ℝ
  Cproj_nonneg : 0 ≤ Cproj
  extraction : ℝ →ₗ[ℝ] ℝ
  extraction_bound : ∀ x, |extraction x| ≤ Cproj * |x|

def LiteralSU3CoarsePlaquetteCollarExtractionSource.remainder
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionSource
      x₀ R β u_col u_ext) : ℝ :=
  source.extraction
    (source.comparison.wilsonExpectation -
      source.comparison.gaussianExpectation)

theorem LiteralSU3CoarsePlaquetteCollarExtractionSource.remainder_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionSource
      x₀ R β u_col u_ext) :
    |source.remainder| ≤
      2 * source.Cproj * source.comparison.errorConstant := by
  have hdiff :
      |source.comparison.wilsonExpectation -
          source.comparison.gaussianExpectation| ≤
        source.comparison.errorConstant * 2 :=
    source.comparison.expectation_difference_bound_by_sup
  calc
    |source.remainder| ≤ source.Cproj *
        |source.comparison.wilsonExpectation -
          source.comparison.gaussianExpectation| :=
      source.extraction_bound _
    _ ≤ source.Cproj * (source.comparison.errorConstant * 2) :=
      mul_le_mul_of_nonneg_left hdiff source.Cproj_nonneg
    _ = 2 * source.Cproj * source.comparison.errorConstant := by ring

theorem LiteralSU3CoarsePlaquetteCollarExtractionSource.remainder_bound_of_error_scale
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionSource
      x₀ R β u_col u_ext)
    (scale : LiteralSU3WeakCouplingErrorScaleSource)
    (hβ : scale.betaStar ≤ β)
    (hscale :
      source.comparison.errorConstant ≤ scale.normalizedError β) :
    |source.remainder| ≤
      2 * source.Cproj * scale.Cerror / β := by
  have hbase := source.remainder_bound
  have herror := scale.normalizedError_bound hβ
  have hC : 0 ≤ 2 * source.Cproj :=
    mul_nonneg (by norm_num) source.Cproj_nonneg
  calc
    |source.remainder| ≤
        2 * source.Cproj * source.comparison.errorConstant := hbase
    _ ≤ 2 * source.Cproj * scale.normalizedError β :=
      mul_le_mul_of_nonneg_left hscale hC
    _ ≤ 2 * source.Cproj * (scale.Cerror / β) :=
      mul_le_mul_of_nonneg_left herror hC
    _ = 2 * source.Cproj * scale.Cerror / β := by ring

theorem LiteralSU3CoarsePlaquetteCollarExtractionSource.coefficient_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionSource
      x₀ R β u_col u_ext)
    (Cstep : ℝ) (hC : 2 * source.Cproj ≤ Cstep) :
    |source.remainder| ≤ Cstep * source.comparison.errorConstant := by
  have hbase := source.remainder_bound
  have hnonneg : 0 ≤ source.comparison.errorConstant :=
    source.comparison.normalized_error_nonneg
  have hscaled :
      2 * source.Cproj * source.comparison.errorConstant ≤
        Cstep * source.comparison.errorConstant :=
    mul_le_mul_of_nonneg_right hC hnonneg
  exact hbase.trans hscaled

end RequestProject.YangMills
