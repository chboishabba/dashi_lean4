import Mathlib
import YangMills.LiteralSU3CoarsePlaquetteCollarIntegral
import YangMills.LiteralSU3CollarFixedFibreBounds
import YangMills.LiteralSU3CoarsePlaquetteCollarExtraction

/-!
# Concrete coarse plaquette and fixed-fibre extraction weld

The coarse observable is the ordered eight-link boundary product of a fixed
2-by-2 plaquette in the `(0,1)` plane.  The normalized source remains an
explicit input: this file supplies the carrier map and the typed adapter, and
does not identify a neutral-exterior chart with an arbitrary exterior fibre.
-/

noncomputable section

namespace RequestProject.YangMills

open MeasureTheory Set
open scoped BigOperators

abbrev LiteralSU3CollarCoarseFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :=
  SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix

def literalSU3CollarCoarsePlaquetteHolonomy
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : LiteralSU3CollarCoarseFibre x₀ R) : SU3Matrix :=
  let U := su3CollarInsertOnes x₀ R u_in u_col u_ext
  let xμ := fourDimensionalShift x₀ 0
  let xν := fourDimensionalShift x₀ 1
  let x2μ := fourDimensionalShift xμ 0
  let x2ν := fourDimensionalShift xν 1
  let xμν := fourDimensionalShift xμ 1
  let xμ2ν := fourDimensionalShift xμν 1
  let x2μν := fourDimensionalShift x2μ 1
  U x₀ 0 * U xμ 0 * U x2μ 1 * U x2μν 1 *
    (U xμ2ν 0)⁻¹ * (U x2ν 0)⁻¹ * (U xν 1)⁻¹ * (U x₀ 1)⁻¹

theorem measurable_literalSU3CollarCoarsePlaquetteHolonomy
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in =>
      literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext u_in) := by
  let U := fun u_in => su3CollarInsertOnes x₀ R u_in u_col u_ext
  have hU : Measurable U :=
    measurable_literalSU3CollarInsertOnes_internal x₀ R u_col u_ext
  have hlink : ∀ (x : FourDimensionalTorusSite L) (μ : Fin 4),
      Measurable (fun u_in => U u_in x μ) := by
    intro x μ
    exact (measurable_pi_apply μ).comp ((measurable_pi_apply x).comp hU)
  dsimp [literalSU3CollarCoarsePlaquetteHolonomy]
  exact (((((((hlink x₀ 0).mul (hlink (fourDimensionalShift x₀ 0) 0)).mul
      (hlink (fourDimensionalShift (fourDimensionalShift x₀ 0) 0) 1)).mul
      (hlink (fourDimensionalShift
        (fourDimensionalShift (fourDimensionalShift x₀ 0) 0) 1) 1)).mul
      (hlink (fourDimensionalShift (fourDimensionalShift
        (fourDimensionalShift x₀ 0) 1) 1) 0).inv).mul
      (hlink (fourDimensionalShift (fourDimensionalShift x₀ 1) 1) 0).inv).mul
      (hlink (fourDimensionalShift x₀ 1) 1).inv).mul (hlink x₀ 1).inv)

theorem literalSU3CollarCoarsePlaquetteHolonomy_observable_abs_le_two
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : LiteralSU3CollarCoarseFibre x₀ R) :
    |literalSU3CoarsePlaquetteObservable
        (literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext u_in)| ≤ 2 :=
  literalSU3CoarsePlaquetteObservable_abs_le_two _

def literalSU3CoarsePlaquetteCollarIntegralData_of_normalized
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext)
    (hobservable : ∀ u_in,
      source.F u_in = literalSU3CoarsePlaquetteObservable
        (literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext u_in)) :
    LiteralSU3CoarsePlaquetteCollarIntegralData x₀ R β u_col u_ext :=
  { W_coarse := literalSU3CollarCoarsePlaquetteHolonomy x₀ R u_col u_ext
    normalized := source
    observable_eq := hobservable }

def literalSU3CoarsePlaquetteCollarExtractionSource_of_normalized
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) (c_ext : ℝ) :
    LiteralSU3CoarsePlaquetteCollarExtractionSource x₀ R β u_col u_ext :=
  { comparison := source
    Cproj := |c_ext|
    Cproj_nonneg := abs_nonneg _
    extraction := LinearMap.mulLeft ℝ c_ext
    extraction_bound := by
      intro x
      simp [abs_mul] }

theorem literalSU3CoarsePlaquetteCollarExtractionSource_of_normalized_remainder_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext) (c_ext : ℝ) :
    |(literalSU3CoarsePlaquetteCollarExtractionSource_of_normalized
        source c_ext).remainder| ≤
      2 * |c_ext| * source.errorConstant := by
  exact (literalSU3CoarsePlaquetteCollarExtractionSource_of_normalized
    source c_ext).remainder_bound

end RequestProject.YangMills

