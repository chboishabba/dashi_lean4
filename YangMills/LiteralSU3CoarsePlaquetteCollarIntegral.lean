import Mathlib
import YangMills.LiteralSU3NormalizedWilsonFullChain
import YangMills.LiteralSU3WeakCouplingExtractionAndClayInputs
import YangMills.LiteralSU3NormalizedWilsonFullChain

/-!
# Same-object coarse plaquette collar integrals

The earlier scalar comparison record deliberately kept its three real numbers
uncoupled.  This file supplies the corrected source-native carrier: one
selected Wilson collar fibre, one coarse holonomy map on that fibre, and the
two normalized integrals formed from the literal Wilson and Gaussian weights.

The comparison theorem consumes the existing normalized-fibre estimate.  No
scalar expectation is introduced independently of the fibre.
-/

noncomputable section

namespace RequestProject.YangMills

open MeasureTheory Set
open scoped BigOperators

abbrev LiteralSU3CollarFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :=
  SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix

structure LiteralSU3CoarsePlaquetteCollarIntegralData
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  W_coarse : LiteralSU3CollarFibre x₀ R → SU3Matrix
  normalized :
    LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext
  observable_eq :
    ∀ u_in,
      normalized.F u_in =
        literalSU3CoarsePlaquetteObservable (W_coarse u_in)

noncomputable def LiteralSU3CoarsePlaquetteCollarIntegralData.F
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) :
    LiteralSU3CollarFibre x₀ R → ℝ :=
  fun u_in =>
    literalSU3CoarsePlaquetteObservable (source.W_coarse u_in)

noncomputable def LiteralSU3CoarsePlaquetteCollarIntegralData.wilsonExpectation
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) : ℝ :=
  (∫ u_in, source.F u_in *
      literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
      ∂(su3CollarInternalHaar L x₀ R)) /
    (∫ u_in, literalSU3CollarWilsonWeight
      x₀ R β u_col u_ext u_in
      ∂(su3CollarInternalHaar L x₀ R))

noncomputable def LiteralSU3CoarsePlaquetteCollarIntegralData.gaussianExpectation
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) : ℝ :=
  (∫ u_in, source.F u_in *
      literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
      ∂(su3CollarInternalHaar L x₀ R)) /
    (∫ u_in, literalSU3CollarGaussianWeight
      x₀ R β u_col u_ext u_in
      ∂(su3CollarInternalHaar L x₀ R))

def LiteralSU3CoarsePlaquetteCollarIntegralData.errorConstant
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) : ℝ :=
  2 * source.normalized.M * source.normalized.δ +
    source.normalized.ε

theorem LiteralSU3CoarsePlaquetteCollarIntegralData.observable_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) :
    ∀ u_in, |source.F u_in| ≤ 2 := by
  intro u_in
  exact literalSU3CoarsePlaquetteObservable_abs_le_two
    (source.W_coarse u_in)

theorem LiteralSU3CoarsePlaquetteCollarIntegralData.normalized_error_nonneg
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) :
    0 ≤ source.errorConstant := by
  unfold LiteralSU3CoarsePlaquetteCollarIntegralData.errorConstant
  positivity

theorem LiteralSU3CoarsePlaquetteCollarIntegralData.expectation_difference_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) :
    |source.wilsonExpectation - source.gaussianExpectation| ≤
      source.errorConstant := by
  have hratio := source.normalized.ratio_bound
  have hF :
      source.normalized.F = source.F := by
    funext u_in
    exact source.observable_eq u_in
  rw [hF] at hratio
  simpa [LiteralSU3CoarsePlaquetteCollarIntegralData.wilsonExpectation,
    LiteralSU3CoarsePlaquetteCollarIntegralData.gaussianExpectation,
    LiteralSU3CoarsePlaquetteCollarIntegralData.errorConstant] using hratio

theorem LiteralSU3CoarsePlaquetteCollarIntegralData.expectation_difference_bound_by_sup
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) :
    |source.wilsonExpectation - source.gaussianExpectation| ≤
      source.errorConstant * 2 := by
  have h := source.expectation_difference_bound
  have hnonneg : 0 ≤ source.errorConstant :=
    source.normalized_error_nonneg
  nlinarith

end RequestProject.YangMills

