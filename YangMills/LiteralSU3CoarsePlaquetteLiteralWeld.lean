import YangMills.LiteralSU3CoarsePlaquetteCollarExtraction

/-!
# Literal plaquette holonomy weld for the collar extraction source

The coarse holonomy is the actual Wilson plaquette of the assembled collar
configuration.  The observable-identification hypothesis is retained as a
same-object field: it states that the normalized collar source is evaluating
this exact plaquette observable.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators

noncomputable def literalSU3CollarPlaquetteHolonomy
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : LiteralSU3CollarFibre x₀ R) : SU3Matrix :=
  fourDimensionalPlaquette
    (su3CollarInsertOnes x₀ R u_in u_col u_ext)
    p.1 p.2.1 p.2.2

theorem literalSU3CollarPlaquetteHolonomy_apply
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : LiteralSU3CollarFibre x₀ R) :
    literalSU3CollarPlaquetteHolonomy x₀ R p u_col u_ext u_in =
      fourDimensionalPlaquette
        (su3CollarInsertOnes x₀ R u_in u_col u_ext)
        p.1 p.2.1 p.2.2 := rfl

def literalSU3CoarsePlaquetteCollarIntegralData.of_plaquette
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (normalized :
      LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext)
    (observable_eq :
      ∀ u_in,
        normalized.F u_in =
          literalSU3CoarsePlaquetteObservable
            (literalSU3CollarPlaquetteHolonomy
              x₀ R p u_col u_ext u_in)) :
    LiteralSU3CoarsePlaquetteCollarIntegralData
      x₀ R β u_col u_ext :=
  { W_coarse := literalSU3CollarPlaquetteHolonomy
      x₀ R p u_col u_ext
    normalized := normalized
    observable_eq := observable_eq }

def LiteralSU3CoarsePlaquetteCollarExtractionSource.of_plaquette
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (normalized :
      LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext)
    (observable_eq :
      ∀ u_in,
        normalized.F u_in =
          literalSU3CoarsePlaquetteObservable
            (literalSU3CollarPlaquetteHolonomy
              x₀ R p u_col u_ext u_in))
    (Cproj : ℝ) (hCproj : 0 ≤ Cproj)
    (extraction : ℝ →ₗ[ℝ] ℝ)
    (extraction_bound : ∀ x, |extraction x| ≤ Cproj * |x|) :
    LiteralSU3CoarsePlaquetteCollarExtractionSource
      x₀ R β u_col u_ext :=
  { comparison :=
      literalSU3CoarsePlaquetteCollarIntegralData.of_plaquette
        x₀ R β p u_col u_ext normalized observable_eq
    Cproj := Cproj
    Cproj_nonneg := hCproj
    extraction := extraction
    extraction_bound := extraction_bound }

theorem literalSU3CoarsePlaquetteCollarExtractionSource_of_plaquette_remainder_bound
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (normalized :
      LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext)
    (observable_eq :
      ∀ u_in,
        normalized.F u_in =
          literalSU3CoarsePlaquetteObservable
            (literalSU3CollarPlaquetteHolonomy
              x₀ R p u_col u_ext u_in))
    (Cproj : ℝ) (hCproj : 0 ≤ Cproj)
    (extraction : ℝ →ₗ[ℝ] ℝ)
    (extraction_bound : ∀ x, |extraction x| ≤ Cproj * |x|)
    (scale : LiteralSU3WeakCouplingErrorScaleSource)
    (hβ : scale.betaStar ≤ β)
    (hscale :
      (literalSU3CoarsePlaquetteCollarIntegralData.of_plaquette
        x₀ R β p u_col u_ext normalized observable_eq).errorConstant ≤
        scale.normalizedError β) :
    |(LiteralSU3CoarsePlaquetteCollarExtractionSource.of_plaquette
        x₀ R β p u_col u_ext normalized observable_eq
        Cproj hCproj extraction extraction_bound).remainder| ≤
      2 * Cproj * scale.Cerror / β :=
  LiteralSU3CoarsePlaquetteCollarExtractionSource.remainder_bound_of_error_scale
    (LiteralSU3CoarsePlaquetteCollarExtractionSource.of_plaquette
      x₀ R β p u_col u_ext normalized observable_eq
      Cproj hCproj extraction extraction_bound)
    scale hβ hscale

end RequestProject.YangMills
