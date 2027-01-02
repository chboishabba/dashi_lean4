import Mathlib
import YangMills.LiteralSU3CoarsePlaquetteLiteralWeld

/-
# Exact coarse observable source

The normalized source used by the coarse extraction is constructed with the
assembled coarse plaquette observable as its F field.  Consequently the
observable identity is definitional at this source boundary; no independent
scalar observable or equality witness is introduced.  The analytic branch
estimates remain explicit inputs to the constructor.
-/

noncomputable section

namespace RequestProject.YangMills

open MeasureTheory Set
open scoped BigOperators

def LiteralSU3CollarNormalizedSource.of_coarse_plaquette
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (W_coarse : LiteralSU3CollarFibre x₀ R → SU3Matrix)
    (r M δ ε : ℝ)
    (hβ : 0 ≤ β)
    (hM : 0 ≤ M)
    (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε)
    (hF :
      ∀ u_in,
        |literalSU3CoarsePlaquetteObservable (W_coarse u_in)| ≤ M)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (hFw :
      Integrable
        (fun u_in =>
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in)
        (su3CollarInternalHaar L x₀ R))
    (hFq :
      Integrable
        (fun u_in =>
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)
        (su3CollarInternalHaar L x₀ R))
    (hZq :
      0 < ∫ u_in,
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
          ∂(su3CollarInternalHaar L x₀ R))
    (hNq :
      |(∫ u_in,
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in,
          literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R))| ≤ M)
    (Wbad Wgood Qbad Qgood : ℝ)
    (hWdecomp :
      (∫ u_in,
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in,
          literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) = Wbad + Wgood)
    (hQdecomp :
      (∫ u_in,
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in,
          literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) = Qbad + Qgood)
    (hWbad : |Wbad| ≤ M * δ)
    (hQbad : |Qbad| ≤ M * δ)
    (hGood : |Wgood - Qgood| ≤ ε) :
    LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext :=
  { F := fun u_in =>
      literalSU3CoarsePlaquetteObservable (W_coarse u_in)
    r := r
    M := M
    δ := δ
    ε := ε
    hβ := hβ
    hM := hM
    hδ := hδ
    hε := hε
    hF := hF
    gaussianMeasurability := gaussianMeasurability
    hFw := hFw
    hFq := hFq
    hZq := hZq
    hNq := hNq
    Wbad := Wbad
    Wgood := Wgood
    Qbad := Qbad
    Qgood := Qgood
    hWdecomp := hWdecomp
    hQdecomp := hQdecomp
    hWbad := hWbad
    hQbad := hQbad
    hGood := hGood }

@[simp] theorem LiteralSU3CollarNormalizedSource.of_coarse_plaquette_F
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (W_coarse : LiteralSU3CollarFibre x₀ R → SU3Matrix)
    (r M δ ε : ℝ)
    (hβ : 0 ≤ β)
    (hM : 0 ≤ M)
    (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε)
    (hF :
      ∀ u_in,
        |literalSU3CoarsePlaquetteObservable (W_coarse u_in)| ≤ M)
    (gaussianMeasurability :
      LiteralSU3GaussianWeightMeasurabilitySource x₀ R β u_col u_ext)
    (hFw :
      Integrable
        (fun u_in =>
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in)
        (su3CollarInternalHaar L x₀ R))
    (hFq :
      Integrable
        (fun u_in =>
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)
        (su3CollarInternalHaar L x₀ R))
    (hZq :
      0 < ∫ u_in,
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
          ∂(su3CollarInternalHaar L x₀ R))
    (hNq :
      |(∫ u_in,
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in,
          literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R))| ≤ M)
    (Wbad Wgood Qbad Qgood : ℝ)
    (hWdecomp :
      (∫ u_in,
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in,
          literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) = Wbad + Wgood)
    (hQdecomp :
      (∫ u_in,
          literalSU3CoarsePlaquetteObservable (W_coarse u_in) *
            literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in,
          literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
            ∂(su3CollarInternalHaar L x₀ R)) = Qbad + Qgood)
    (hWbad : |Wbad| ≤ M * δ)
    (hQbad : |Qbad| ≤ M * δ)
    (hGood : |Wgood - Qgood| ≤ ε)
    (u_in : LiteralSU3CollarFibre x₀ R) :
    (LiteralSU3CollarNormalizedSource.of_coarse_plaquette
      x₀ R β u_col u_ext W_coarse r M δ ε hβ hM hδ hε hF
      gaussianMeasurability hFw hFq hZq hNq Wbad Wgood Qbad Qgood
      hWdecomp hQdecomp hWbad hQbad hGood).F u_in =
      literalSU3CoarsePlaquetteObservable (W_coarse u_in) :=
  rfl

end RequestProject.YangMills
