import Synthesis.RiemannProjectiveQuarticFourWindowSignedPolePostSixthAbsorb
import Synthesis.RiemannCompactCosineFourierMassInversion

/-!
# Fourier mass of the selected signed quartic RH test

This is the same-object specialization of the generic cosine inversion theorem
to the actual signed pole-cancelled RH witness.

The combined physical profile is even, C^2 and compactly supported, hence

  integral C_W(q) dq = 2*pi*P_W(0).

The support-separated central bump has exact value

  G_R(0) = 1/(R*M0),

and the physical origin factors through the already-defined smooth
pole-cancelled origin determinant.  Therefore

  integral C_W
    = 8*pi/(R*M0) * OriginDet_W.

Finally the literal ordinate test is

  Psi_t(x) = r^-2 C_W((x-t)/r),  r=t/16,

so an exact affine change of variables gives

  integral Psi_t
    = (2*pi/r) P_W(0)
    = 128*pi/(t*R*M0) * OriginDet_W.

This exposes the constant-density mode without estimating the discrete zero
source or the mu-variation term separately.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Real

namespace Synthesis

open Zeta23Bridge.LiteralWeilParityBalance
open Zeta23Bridge.LiteralWeilTwoRadiusHeightDetector

theorem genericProjectivePhysicalProfile_even
    {g : ℝ -> ℝ}
    (heven : ∀ u : ℝ, g (-u) = g u)
    (r u : ℝ) :
    genericProjectivePhysicalProfile g r (-u)
      = genericProjectivePhysicalProfile g r u := by
  unfold genericProjectivePhysicalProfile twoRadiusBracket evenResp
  rw [heven u]
  simp only [mul_neg, Real.cos_neg]
  ring

theorem quarticFourNormalizedProjectiveProfile_even
    (R lam mu u : ℝ) :
    quarticFourNormalizedProjectiveProfile R lam mu (-u)
      =
    quarticFourNormalizedProjectiveProfile R lam mu u := by
  unfold quarticFourNormalizedProjectiveProfile
  exact genericProjectivePhysicalProfile_even
    (quarticFourWindowProfile_even R lam mu) 1 u

theorem quarticFourSignedPoleCombinedProfile_even
    (R muHalf muTwo t u : ℝ) :
    quarticFourSignedPoleCombinedProfile R muHalf muTwo t (-u)
      =
    quarticFourSignedPoleCombinedProfile R muHalf muTwo t u := by
  unfold quarticFourSignedPoleCombinedProfile profileLinearCombination
  rw [
    quarticFourNormalizedProjectiveProfile_even,
    quarticFourNormalizedProjectiveProfile_even
  ]

theorem QuarticFourSignedPolePair.normalizedOrdinateCosine_integrable
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) :
    Integrable W.normalizedOrdinateCosine := by
  unfold QuarticFourSignedPolePair.normalizedOrdinateCosine
  exact compactCosineTransform_integrable
    (quarticFourSignedPoleCombinedProfile_contDiff_two W.Rpos)
    (quarticFourSignedPoleCombinedProfile_compact W.Rpos)

theorem QuarticFourSignedPolePair.normalizedOrdinateCosine_mass_eq_profile_origin
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) :
    (∫ q : ℝ, W.normalizedOrdinateCosine q)
      =
    2 * Real.pi *
      quarticFourSignedPoleCombinedProfile
        W.R W.muHalf W.muTwo t 0 := by
  unfold QuarticFourSignedPolePair.normalizedOrdinateCosine
  exact compactCosineTransform_integral_eq_two_pi_mul_zero
    (quarticFourSignedPoleCombinedProfile_contDiff_two W.Rpos)
    (quarticFourSignedPoleCombinedProfile_compact W.Rpos)
    (quarticFourSignedPoleCombinedProfile_even
      W.R W.muHalf W.muTwo t)

theorem QuarticFourSignedPolePair.normalizedOrdinateCosine_mass_eq_originDet
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) :
    (∫ q : ℝ, W.normalizedOrdinateCosine q)
      =
    (8 * Real.pi / (W.R * unitBumpMass0))
      *
    quarticFourSmoothFinitePoleCancelledOrigin
      W.R W.muHalf W.muTwo t := by
  rw [W.normalizedOrdinateCosine_mass_eq_profile_origin,
      W.combinedProfile_zero_eq_commonWindow_mul_origin,
      quarticFourWindowProfile_zero_eq_inv_mass W.Rpos W.RltOne]
  have hR : W.R ≠ 0 := ne_of_gt W.Rpos
  have hM : unitBumpMass0 ≠ 0 := ne_of_gt unitBumpMass0_pos
  field_simp [hR,hM]
  ring

theorem QuarticFourSignedPolePair.normalizedOrdinateCosine_mass_neg_of_origin_neg
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (horigin :
      quarticFourSmoothFinitePoleCancelledOrigin
        W.R W.muHalf W.muTwo t < 0) :
    (∫ q : ℝ, W.normalizedOrdinateCosine q) < 0 := by
  rw [W.normalizedOrdinateCosine_mass_eq_originDet]
  have hR : 0 < W.R := W.Rpos
  have hM : 0 < unitBumpMass0 := unitBumpMass0_pos
  have hp : 0 < Real.pi := Real.pi_pos
  have hfac :
      0 < 8 * Real.pi / (W.R * unitBumpMass0) := by positivity
  exact mul_neg_of_pos_of_neg hfac horigin

theorem QuarticFourSignedPolePair.signedOrdinateTest_mass_eq_normalized
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    (∫ x : ℝ, W.signedOrdinateTest x)
      =
    (16/t) * (∫ q : ℝ, W.normalizedOrdinateCosine q) := by
  let r : ℝ := t/16
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hpoint :
      (fun x : ℝ => W.signedOrdinateTest x)
        =
      fun x : ℝ =>
        (1/r^2) *
          W.normalizedOrdinateCosine ((x-t)/r) := by
    funext x
    rw [W.signedOrdinateTest_eq_combinedCosine]
    unfold QuarticFourSignedPolePair.normalizedOrdinateCosine
    rfl
  rw [hpoint, integral_const_mul]
  let F : ℝ -> ℝ :=
    fun y => W.normalizedOrdinateCosine (y/r)
  have hshift :
      (∫ x : ℝ, F (x + (-t))) = ∫ x : ℝ, F x :=
    integral_add_right_eq_self F (-t)
  have hrewrite :
      (fun x : ℝ => W.normalizedOrdinateCosine ((x-t)/r))
        =
      fun x : ℝ => F (x + (-t)) := by
    funext x
    dsimp [F]
    congr 2 <;> ring
  rw [hrewrite,hshift]
  have hscale :=
    Measure.integral_comp_mul_left
      W.normalizedOrdinateCosine (1/r)
  have habs :
      |((1/r : ℝ))⁻¹| = r := by
    rw [show (1/r : ℝ) = r⁻¹ by field_simp [hr0],
        inv_inv, abs_of_pos hr]
  have hscale' :
      (∫ x : ℝ, W.normalizedOrdinateCosine ((1/r)*x))
        =
      r * (∫ q : ℝ, W.normalizedOrdinateCosine q) := by
    simpa [habs, smul_eq_mul] using hscale
  have hsame :
      (fun x : ℝ => W.normalizedOrdinateCosine (x/r))
        =
      fun x : ℝ => W.normalizedOrdinateCosine ((1/r)*x) := by
    funext x
    congr 2
    field_simp [hr0]
  rw [hsame,hscale']
  dsimp [r]
  field_simp [ne_of_gt ht]
  ring

theorem QuarticFourSignedPolePair.signedOrdinateTest_mass_eq_profile_origin
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    (∫ x : ℝ, W.signedOrdinateTest x)
      =
    (32 * Real.pi / t)
      *
    quarticFourSignedPoleCombinedProfile
        W.R W.muHalf W.muTwo t 0 := by
  rw [W.signedOrdinateTest_mass_eq_normalized ht,
      W.normalizedOrdinateCosine_mass_eq_profile_origin]
  field_simp [ne_of_gt ht]
  ring

theorem QuarticFourSignedPolePair.signedOrdinateTest_mass_eq_originDet
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    (∫ x : ℝ, W.signedOrdinateTest x)
      =
    (128 * Real.pi / (t * W.R * unitBumpMass0))
      *
    quarticFourSmoothFinitePoleCancelledOrigin
        W.R W.muHalf W.muTwo t := by
  rw [W.signedOrdinateTest_mass_eq_profile_origin ht,
      W.combinedProfile_zero_eq_commonWindow_mul_origin,
      quarticFourWindowProfile_zero_eq_inv_mass W.Rpos W.RltOne]
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hR : W.R ≠ 0 := ne_of_gt W.Rpos
  have hM : unitBumpMass0 ≠ 0 := ne_of_gt unitBumpMass0_pos
  field_simp [ht0,hR,hM]
  ring

theorem QuarticFourSignedPolePair.signedOrdinateTest_mass_neg_of_origin_neg
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (horigin :
      quarticFourSmoothFinitePoleCancelledOrigin
        W.R W.muHalf W.muTwo t < 0) :
    (∫ x : ℝ, W.signedOrdinateTest x) < 0 := by
  rw [W.signedOrdinateTest_mass_eq_originDet ht]
  have hfac :
      0 < 128 * Real.pi / (t * W.R * unitBumpMass0) := by
    positivity
  exact mul_neg_of_pos_of_neg hfac horigin

theorem exists_quarticFourSignedPolePair_with_strength_floor_and_negative_ordinate_mass
    {t : ℝ}
    (ht : 200 <= t) :
    ∃ W : QuarticFourSignedPolePair t,
      7 * Real.pi^4 / 1600 <= W.targetStrength
      ∧ (∫ x : ℝ, W.signedOrdinateTest x) < 0 := by
  obtain ⟨W,hstrength,horigin⟩ :=
    exists_quarticFourSignedPolePair_with_strength_floor_and_negative_origin ht
  refine ⟨W,hstrength,?_⟩
  exact W.signedOrdinateTest_mass_neg_of_origin_neg
    (by linarith) horigin


/-!
## Exact constant-density mode

The center-density contribution is now a literal scalar, not an asymptotic
description.  We deliberately do not assume a sign for Zeta23.mu here; that
can be supplied by the existing Riemann--von Mangoldt owner when desired.
-/

def QuarticFourSignedPolePair.centerDensityMode
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) : ℝ :=
  Zeta23.mu t * (∫ x : ℝ, W.signedOrdinateTest x)

theorem QuarticFourSignedPolePair.centerDensityMode_eq_originDet
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    W.centerDensityMode
      =
    (128 * Real.pi * Zeta23.mu t
        / (t * W.R * unitBumpMass0))
      *
    quarticFourSmoothFinitePoleCancelledOrigin
        W.R W.muHalf W.muTwo t := by
  unfold QuarticFourSignedPolePair.centerDensityMode
  rw [W.signedOrdinateTest_mass_eq_originDet ht]
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hR : W.R ≠ 0 := ne_of_gt W.Rpos
  have hM : unitBumpMass0 ≠ 0 := ne_of_gt unitBumpMass0_pos
  field_simp [ht0,hR,hM]
  ring

def QuarticFourSignedPolePair.adverseCenterDensityMode
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) : ℝ :=
  -(1/2 : ℝ) * W.centerDensityMode

theorem QuarticFourSignedPolePair.adverseCenterDensityMode_eq_originDet
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    W.adverseCenterDensityMode
      =
    -(64 * Real.pi * Zeta23.mu t
        / (t * W.R * unitBumpMass0))
      *
    quarticFourSmoothFinitePoleCancelledOrigin
        W.R W.muHalf W.muTwo t := by
  unfold QuarticFourSignedPolePair.adverseCenterDensityMode
  rw [W.centerDensityMode_eq_originDet ht]
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hR : W.R ≠ 0 := ne_of_gt W.Rpos
  have hM : unitBumpMass0 ≠ 0 := ne_of_gt unitBumpMass0_pos
  field_simp [ht0,hR,hM]
  ring

theorem QuarticFourSignedPolePair.centerDensityMode_neg_of_mu_pos_origin_neg
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hmu : 0 < Zeta23.mu t)
    (horigin :
      quarticFourSmoothFinitePoleCancelledOrigin
        W.R W.muHalf W.muTwo t < 0) :
    W.centerDensityMode < 0 := by
  rw [W.centerDensityMode_eq_originDet ht]
  have hfac :
      0 <
      128 * Real.pi * Zeta23.mu t
        / (t * W.R * unitBumpMass0) := by
    positivity
  exact mul_neg_of_pos_of_neg hfac horigin

theorem QuarticFourSignedPolePair.adverseCenterDensityMode_pos_of_mu_pos_origin_neg
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hmu : 0 < Zeta23.mu t)
    (horigin :
      quarticFourSmoothFinitePoleCancelledOrigin
        W.R W.muHalf W.muTwo t < 0) :
    0 < W.adverseCenterDensityMode := by
  unfold QuarticFourSignedPolePair.adverseCenterDensityMode
  have hneg :=
    W.centerDensityMode_neg_of_mu_pos_origin_neg ht hmu horigin
  nlinarith


/-!
## Full-line center-density / variation split

The finite-window algebra from the Abel file now upgrades to the exact
full-line scalar because the Fourier-mass work supplies L1 integrability of
Psi itself.
-/

theorem QuarticFourSignedPolePair.signedOrdinateTest_integrable
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    Integrable W.signedOrdinateTest := by
  let r : ℝ := t/16
  let P : ℝ -> ℝ :=
    quarticFourSignedPoleCombinedProfile
      W.R W.muHalf W.muTwo t
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hscaled :
      Integrable
        (fun x : ℝ =>
          compactCosineTransform P ((1/r)*x)) :=
    compactCosineTransform_comp_mul_integrable
      (quarticFourSignedPoleCombinedProfile_contDiff_two W.Rpos)
      (quarticFourSignedPoleCombinedProfile_compact W.Rpos)
      (by positivity : (1/r : ℝ) ≠ 0)
  have hshift :
      Integrable
        (fun x : ℝ =>
          compactCosineTransform P ((1/r)*(x-t))) :=
    hscaled.comp_sub_right t
  have hconst :=
    hshift.const_mul (1/r^2)
  refine hconst.congr ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [W.signedOrdinateTest_eq_combinedCosine]
    dsimp [P,r]
    congr 2
    field_simp [hr0]
    ring

def QuarticFourSignedPolePair.fullMuVariation
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) : ℝ :=
  ∫ x : ℝ,
    W.signedOrdinateTest x * (Zeta23.mu x - Zeta23.mu t)

theorem QuarticFourSignedPolePair.fullMuVariation_integrable
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    Integrable
      (fun x : ℝ =>
        W.signedOrdinateTest x * (Zeta23.mu x - Zeta23.mu t)) := by
  have hmu := W.signedOrdinateTest_mul_mu_integrable ht
  have hpsi := W.signedOrdinateTest_integrable ht
  have hconst :
      Integrable
        (fun x : ℝ =>
          W.signedOrdinateTest x * Zeta23.mu t) :=
    hpsi.mul_const _
  have hsub := hmu.sub hconst
  simpa [mul_sub] using hsub

theorem QuarticFourSignedPolePair.fullMuIntegral_eq_centerDensity_add_variation
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    (∫ x : ℝ, W.signedOrdinateTest x * Zeta23.mu x)
      =
    W.centerDensityMode + W.fullMuVariation := by
  have hpsi := W.signedOrdinateTest_integrable ht
  have hconst :
      Integrable
        (fun x : ℝ =>
          W.signedOrdinateTest x * Zeta23.mu t) :=
    hpsi.mul_const _
  have hvar := W.fullMuVariation_integrable ht
  unfold QuarticFourSignedPolePair.centerDensityMode
    QuarticFourSignedPolePair.fullMuVariation
  rw [← integral_const_mul]
  rw [← integral_add hconst hvar]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

theorem QuarticFourSignedPolePair.canonicalSignedHighResidual_eq_far_centerDensity_variation
    {t : ℝ}
    (ht : 200 <= t)
    (W : QuarticFourSignedPolePair t) :
    W.canonicalSignedHighResidual
      =
    (1/2 : ℝ)
      *
    (
      W.canonicalLiteralFarPairSource
      - W.centerDensityMode
      - W.fullMuVariation
    ) := by
  rw [W.canonicalSignedHighResidual_eq_literal_far_sub_mu ht]
  rw [W.fullMuIntegral_eq_centerDensity_add_variation
    (by linarith : 0 < t)]
  ring

theorem QuarticFourSignedPolePair.canonicalSignedHighResidual_eq_far_explicitOrigin_variation
    {t : ℝ}
    (ht : 200 <= t)
    (W : QuarticFourSignedPolePair t) :
    W.canonicalSignedHighResidual
      =
    (1/2 : ℝ)
      *
    (
      W.canonicalLiteralFarPairSource
      -
      (128 * Real.pi * Zeta23.mu t
          / (t * W.R * unitBumpMass0))
        *
      quarticFourSmoothFinitePoleCancelledOrigin
          W.R W.muHalf W.muTwo t
      - W.fullMuVariation
    ) := by
  rw [W.canonicalSignedHighResidual_eq_far_centerDensity_variation ht]
  rw [W.centerDensityMode_eq_originDet (by linarith : 0 < t)]



/-! Original unperturbed Gamma variation, through the post-sixth
scale. The exact Fourier and Stirling analytic proof is in the RH
terminal roadmap. These definitions retain the ORIGINAL profile P
and the signed coefficients at the physical wave address 16.
No asymptotic estimate is asserted as a new axiom. -/

def QuarticFourSignedPolePair.gammaLogWaveCoefficient
    {t : ℝ} (W : QuarticFourSignedPolePair t) : ℝ :=
  (1/(4*Real.pi)) * ∫ q : ℝ,
    W.normalizedOrdinateCosine q*Real.log |1-q^2/256|

def QuarticFourSignedPolePair.gammaPhysicalMoment
    {t : ℝ} (W : QuarticFourSignedPolePair t) (j : ℕ) : ℝ :=
  ∫ u : ℝ,quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t u*
    |u|^j*Real.cos (16*u)

def gammaResidualFourierKernel (x : ℝ) : ℝ :=
  if x=0 then -1/4 else 1/(2*x)-Real.exp (-x/2)/(1-Real.exp (-2*x))

def gammaResidualPolynomialFour (x : ℝ) : ℝ :=
  -1/4+x/48+x^2/32-7*x^3/11520-5*x^4/1536

def QuarticFourSignedPolePair.gammaVariationSixthExpansion
    {t : ℝ} (W : QuarticFourSignedPolePair t) : ℝ :=
  let r := t/16
  let p0 := quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t 0
  W.gammaLogWaveCoefficient/r-W.gammaPhysicalMoment 0/(4*r^2)+
    (W.gammaPhysicalMoment 1/48+p0/6144)/r^3+
    W.gammaPhysicalMoment 2/(32*r^4)+
    (-7*W.gammaPhysicalMoment 3/11520+7*p0/62914560)/r^5-
    5*W.gammaPhysicalMoment 4/(1536*r^6)

def QuarticFourSignedPolePair.gammaVariationSeventhCap
    {t : ℝ} (W : QuarticFourSignedPolePair t) : ℝ :=
  let P := quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t
  (4*compactProfileAbsMoment P 5+2*Real.pi*|P 0|/16^6)/(t/16)^7

theorem gammaResidualFourierKernel_zero :
    gammaResidualFourierKernel 0=gammaResidualPolynomialFour 0 := by
  norm_num [gammaResidualFourierKernel,gammaResidualPolynomialFour]

theorem QuarticFourSignedPolePair.gammaPhysicalMoment_zero
    {t : ℝ} (W : QuarticFourSignedPolePair t) :
    W.gammaPhysicalMoment 0=W.normalizedOrdinateCosine 16 := by
  unfold QuarticFourSignedPolePair.gammaPhysicalMoment
    QuarticFourSignedPolePair.normalizedOrdinateCosine compactCosineTransform
  simp

-- The rational part of the digamma Stirling remainder, before the
-- logarithm and complex Stirling tail are estimated. w=t^(-2).
theorem gammaCenter_rational_remainder (w : ℝ) (hw : 0≤w) :
    -w/(2*(1+w/4))+w*(1-w/4)/(3*(1+w/4)^2)+
      (2/15)*w^2*(1-(3/2)*w+w^2/16)/(1+w/4)^4+
      w/8-w^2/64+w/24+7*w^2/960 =
    -w^3*(w+20)*(w^2-24*w+400)/(120*(w+4)^4) := by
  have h1 : 1+w/4≠0 := by positivity
  have h2 : w+4≠0 := by positivity
  field_simp [h1,h2] <;> ring

theorem gammaCenter_remainder_constant :
    (64/21:ℚ)+21*400/(120*256)+1/384<4 := by norm_num

-- Exact physical coefficient compilation: no new smooth-density
-- approximation is introduced. This is the scale algebra needed
-- after proving the actual spectral kernel identity and remainder.
theorem gammaVariation_sixth_coefficients
    (r L p0 T0 T1 T2 T3 T4 : ℝ) (hr : r≠0) :
    L/r+(-T0/4+T1/(48*r)+T2/(32*r^2)-
      7*T3/(11520*r^3)-5*T4/(1536*r^4))/r^2+
      p0/(24*r*(16*r)^2)+7*p0/(960*r*(16*r)^4)=
    L/r-T0/(4*r^2)+(T1/48+p0/6144)/r^3+
      T2/(32*r^4)+(-7*T3/11520+7*p0/62914560)/r^5-
      5*T4/(1536*r^6) := by
  field_simp [hr] <;> ring

#print axioms gammaResidualFourierKernel_zero
#print axioms QuarticFourSignedPolePair.gammaPhysicalMoment_zero
#print axioms gammaCenter_rational_remainder
#print axioms gammaCenter_remainder_constant
#print axioms gammaVariation_sixth_coefficients



theorem QuarticFourSignedPolePair.fullMuVariation_eq_normalized
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t) :
    W.fullMuVariation=
      (1/(t/16))*∫ q : ℝ,
        W.normalizedOrdinateCosine q*(Zeta23.mu (t+(t/16)*q)-Zeta23.mu t) := by
  let r : ℝ := t/16
  have hr : 0<r := by dsimp [r]; positivity
  let F : ℝ→ℝ := fun q=>W.normalizedOrdinateCosine q*(Zeta23.mu (t+r*q)-Zeta23.mu t)
  have hpoint : (fun x=>W.signedOrdinateTest x*(Zeta23.mu x-Zeta23.mu t))=
      fun x=>(1/r^2)*F ((1/r)*(x-t)) := by
    funext x
    have he : t+(t/16)*((1/r)*(x-t))=x := by
      dsimp [r]; field_simp [ht.ne'] <;> ring
    have H := W.signedOrdinateTest_normalized (q:= (1/r)*(x-t)) ht
    rw [he] at H
    dsimp [F]
    rw [show t+r*((1/r)*(x-t))=x by field_simp [hr.ne'] <;> ring]
    rw [H]
    dsimp [r]
    ring
  unfold QuarticFourSignedPolePair.fullMuVariation
  rw [hpoint,integral_const_mul]
  have hshift :
      (∫ x : ℝ,F ((1/r)*(x-t)))=∫ x : ℝ,F ((1/r)*x) := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun x : ℝ=>F ((1/r)*x)) (-t)
  rw [hshift]
  have H := Measure.integral_comp_mul_left F (1/r)
  have habs : |((1/r : ℝ))⁻¹|=r := by
    rw [one_div,inv_inv,abs_of_pos hr]
  have H' : (∫ x : ℝ,F ((1/r)*x))=r*∫ x : ℝ,F x := by
    simpa [habs,smul_eq_mul] using H
  rw [H']
  change (1/r^2)*(r*∫ q : ℝ,F q)=(1/r)*∫ q : ℝ,F q
  field_simp [hr.ne'] <;> ring

#print axioms QuarticFourSignedPolePair.fullMuVariation_eq_normalized

end Synthesis
