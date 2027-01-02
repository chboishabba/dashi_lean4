import Mathlib
import YangMills.LiteralSU3WeakCouplingRemainder
import YangMills.LiteralSU3CoarsePlaquetteErrorScaleWeld

/-
# Literal coarse-plaquette to running-beta weld

This is the same-object constructor between the normalized coarse Wilson
fibre and the one-step running-beta source.  The remainder field is defined
to be the literal coarse extraction remainder, so the coefficient identity is
not an equality between unrelated scalar placeholders.  The two estimates
needed to bound it remain explicit hypotheses: the coefficient bound and the
normalized-error bound.
-/

noncomputable section

namespace RequestProject.YangMills

def LiteralSU3WeakCouplingStepSource.of_literal_coarse
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (collar : LiteralSU3WilsonCollarStepSource)
    (coarse :
      LiteralSU3CoarsePlaquetteCollarExtractionSource
        x₀ R β u_col u_ext)
    (betaNext b₀ : ℝ)
    (hβ : β = collar.beta)
    (hrec :
      betaNext = collar.beta - b₀ + coarse.remainder)
    (Cstep Cerror : ℝ)
    (hCstep : 0 ≤ Cstep)
    (hCerror : 0 ≤ Cerror)
    (hCproj : 2 * coarse.Cproj ≤ Cstep)
    (hcomparison :
      coarse.comparison.errorConstant ≤
        literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta)
    (hnormalized :
      literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta ≤ Cerror / collar.beta) :
    LiteralSU3WeakCouplingStepSource := by
  have hq :
      0 ≤ literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta :=
    collar.q_nonneg
  have hproj : 0 ≤ 2 * coarse.Cproj :=
    mul_nonneg (by norm_num) coarse.Cproj_nonneg
  refine
    { collar := collar
      betaNext := betaNext
      b₀ := b₀
      remainder := coarse.remainder
      recurrence := hrec
      Cstep := Cstep
      Cerror := Cerror
      Cstep_nonneg := hCstep
      Cerror_nonneg := hCerror
      coefficient_extraction := ?_
      normalized_error_bound := hnormalized }
  calc
    |coarse.remainder| ≤
        2 * coarse.Cproj * coarse.comparison.errorConstant :=
      coarse.remainder_bound
    _ ≤ 2 * coarse.Cproj *
        literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta :=
      mul_le_mul_of_nonneg_left hcomparison hproj
    _ ≤ Cstep *
        literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta :=
      mul_le_mul_of_nonneg_right hCproj hq

@[simp] theorem LiteralSU3WeakCouplingStepSource.of_literal_coarse_remainder
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (collar : LiteralSU3WilsonCollarStepSource)
    (coarse :
      LiteralSU3CoarsePlaquetteCollarExtractionSource
        x₀ R β u_col u_ext)
    (betaNext b₀ : ℝ)
    (hβ : β = collar.beta)
    (hrec :
      betaNext = collar.beta - b₀ + coarse.remainder)
    (Cstep Cerror : ℝ)
    (hCstep : 0 ≤ Cstep)
    (hCerror : 0 ≤ Cerror)
    (hCproj : 2 * coarse.Cproj ≤ Cstep)
    (hcomparison :
      coarse.comparison.errorConstant ≤
        literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta)
    (hnormalized :
      literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta ≤ Cerror / collar.beta) :
    (LiteralSU3WeakCouplingStepSource.of_literal_coarse
      collar coarse betaNext b₀ hβ hrec Cstep Cerror hCstep hCerror
      hCproj hcomparison hnormalized).remainder = coarse.remainder :=
  rfl

theorem LiteralSU3WeakCouplingStepSource.of_literal_coarse_remainder_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (collar : LiteralSU3WilsonCollarStepSource)
    (coarse :
      LiteralSU3CoarsePlaquetteCollarExtractionSource
        x₀ R β u_col u_ext)
    (betaNext b₀ : ℝ)
    (hβ : β = collar.beta)
    (hrec :
      betaNext = collar.beta - b₀ + coarse.remainder)
    (Cstep Cerror : ℝ)
    (hCstep : 0 ≤ Cstep)
    (hCerror : 0 ≤ Cerror)
    (hCproj : 2 * coarse.Cproj ≤ Cstep)
    (hcomparison :
      coarse.comparison.errorConstant ≤
        literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta)
    (hnormalized :
      literalSU3CollarContractionQ collar.L collar.R collar.beta
          (literalSU3CollarErrorRadius collar.R collar.beta
            collar.M collar.z)
          collar.M collar.delta ≤ Cerror / collar.beta) :
    |(LiteralSU3WeakCouplingStepSource.of_literal_coarse
      collar coarse betaNext b₀ hβ hrec Cstep Cerror hCstep hCerror
      hCproj hcomparison hnormalized).remainder| ≤
      (Cstep * Cerror) / collar.beta := by
  let source :=
    LiteralSU3WeakCouplingStepSource.of_literal_coarse
      collar coarse betaNext b₀ hβ hrec Cstep Cerror hCstep hCerror
      hCproj hcomparison hnormalized
  simpa [source] using source.remainder_bound

end RequestProject.YangMills
