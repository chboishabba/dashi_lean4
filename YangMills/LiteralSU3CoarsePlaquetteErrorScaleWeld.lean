import YangMills.LiteralSU3CoarsePlaquetteLiteralWeld

/-!
# Error-scale domination for the literal coarse fibre

This file isolates the exact algebraic seam needed before the UV trajectory
consumer can be instantiated.  The two component inequalities remain explicit:
one for the bad mass and one for the good-branch error.
-/

noncomputable section

namespace RequestProject.YangMills

theorem literalSU3CoarsePlaquette_errorConstant_le_normalizedError
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionSource
      x₀ R β u_col u_ext)
    (scale : LiteralSU3WeakCouplingErrorScaleSource)
    (hM : source.comparison.normalized.M = scale.M)
    (hbad :
      source.comparison.normalized.δ ≤ scale.badMass β)
    (hgood :
      source.comparison.normalized.ε ≤
        2 * scale.M * scale.goodError β) :
    source.comparison.errorConstant ≤ scale.normalizedError β := by
  have hMnonneg : 0 ≤ source.comparison.normalized.M :=
    source.comparison.normalized.hM
  have hbad' :
      2 * source.comparison.normalized.M *
          source.comparison.normalized.δ ≤
        2 * source.comparison.normalized.M * scale.badMass β :=
    mul_le_mul_of_nonneg_left hbad
      (mul_nonneg (by norm_num) hMnonneg)
  calc
    source.comparison.errorConstant =
        2 * source.comparison.normalized.M *
            source.comparison.normalized.δ +
          source.comparison.normalized.ε := rfl
    _ ≤ 2 * source.comparison.normalized.M * scale.badMass β +
          2 * scale.M * scale.goodError β :=
      add_le_add hbad' hgood
    _ = scale.normalizedError β := by
      unfold LiteralSU3WeakCouplingErrorScaleSource.normalizedError
      rw [hM]
      ring

theorem literalSU3CoarsePlaquette_remainder_bound_of_component_scale
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CoarsePlaquetteCollarExtractionSource
      x₀ R β u_col u_ext)
    (scale : LiteralSU3WeakCouplingErrorScaleSource)
    (hβ : scale.betaStar ≤ β)
    (hM : source.comparison.normalized.M = scale.M)
    (hbad :
      source.comparison.normalized.δ ≤ scale.badMass β)
    (hgood :
      source.comparison.normalized.ε ≤
        2 * scale.M * scale.goodError β) :
    |source.remainder| ≤
      2 * source.Cproj * scale.Cerror / β :=
  source.remainder_bound_of_error_scale scale hβ
    (literalSU3CoarsePlaquette_errorConstant_le_normalizedError
      source scale hM hbad hgood)

end RequestProject.YangMills
