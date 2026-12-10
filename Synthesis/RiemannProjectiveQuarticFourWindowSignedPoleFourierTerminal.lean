import Synthesis.RiemannProjectiveQuarticFourWindowSignedPoleFourierMass
import Synthesis.RiemannQuarticFourPrimitiveIBP
import Synthesis.RiemannCompactCosineSchwartzDecay

/-!
# Clay-facing quartic signed-pole Fourier recut

The previous terminal interface hid the smooth background inside

  integral Psi_t(x) * mu(x) dx.

The Fourier-mass weld now splits that same object exactly into

  128*pi*mu(t)/(t*R*M0) * OriginDet_W
    + fullMuVariation_W.

This file changes no mathematics in the contradiction compiler.  It only
re-expresses the remaining ordinary analytic theorem on the exact coordinates
that must cancel:

  canonical literal far zero source
  - explicit constant-density origin mode
  - full mu-variation.

Thus there is no remaining representation debt between the proposed analytic
estimate below and the existing above-Platt--Trudgian RH contradiction
compiler.
-/

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Synthesis

def LiteralFarExplicitOriginVariationUniformHighEstimate
    (CV T : ℝ) : Prop :=
  ∀ {t : ℝ},
    T < t ->
    ∀ {rho : Zeros},
      (rho : ℂ).im = t ->
      heightOf rho ≠ 0 ->
      ∃ W : QuarticFourSignedPolePair t,
        quarticSignedPoleStrengthFloor <= W.targetStrength
          ∧
        -(3/20 : ℝ) * Real.pi^6 <= W.signedProfileMomentSix
          ∧
        W.signedProfileMomentSix < 0
          ∧
        8/t < W.quantitativeTargetRadius
          ∧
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
            -
            W.fullMuVariation
          )
          <
        W.postSixthTerminalResidualMargin rho
          (quarticSignedPoleCanonicalV4Error CV t)

theorem literalFarExplicitOriginVariationUniformHighEstimate_iff_old
    {CV T : ℝ}
    (hPT : quarticPlattTrudgianCutoff <= T) :
    LiteralFarExplicitOriginVariationUniformHighEstimate CV T
      ↔
    LiteralFarMinusMuUniformHighEstimate CV T := by
  constructor
  · intro hnew t ht rho him hoff
    obtain ⟨W,hS,hM6lo,hM6neg,hband,hcut⟩ :=
      hnew ht him hoff
    have ht0 : 0 < t := by
      have hPT200 := quarticPlattTrudgianCutoff_gt_twoHundred
      have hPTt : quarticPlattTrudgianCutoff < t :=
        lt_of_le_of_lt hPT ht
      linarith
    refine ⟨W,hS,hM6lo,hM6neg,hband,?_⟩
    rw [W.fullMuIntegral_eq_centerDensity_add_variation ht0]
    rw [W.centerDensityMode_eq_originDet ht0]
    exact hcut
  · intro hold t ht rho him hoff
    obtain ⟨W,hS,hM6lo,hM6neg,hband,hcut⟩ :=
      hold ht him hoff
    have ht0 : 0 < t := by
      have hPT200 := quarticPlattTrudgianCutoff_gt_twoHundred
      have hPTt : quarticPlattTrudgianCutoff < t :=
        lt_of_le_of_lt hPT ht
      linarith
    refine ⟨W,hS,hM6lo,hM6neg,hband,?_⟩
    rw [← W.centerDensityMode_eq_originDet ht0]
    rw [← W.fullMuIntegral_eq_centerDensity_add_variation ht0]
    exact hcut

theorem exists_quarticSignedPoleFixedHigh_explicitOriginVariationEstimate_excludes_offLine :
    ∃ CV T : ℝ,
      0 <= CV
        ∧ quarticPlattTrudgianCutoff <= T
        ∧
      (
        LiteralFarExplicitOriginVariationUniformHighEstimate CV T
        ->
        ∀ {t : ℝ},
          T < t ->
          ∀ {rho : Zeros},
            (rho : ℂ).im = t ->
            heightOf rho ≠ 0 ->
            False
      ) := by
  obtain ⟨CV,T,hCV,hPT,hexclude⟩ :=
    exists_quarticSignedPoleFixedHigh_uniformLiteralFarMinusMuEstimate_excludes_offLine
  refine ⟨CV,T,hCV,hPT,?_⟩
  intro hnew
  exact hexclude
    ((literalFarExplicitOriginVariationUniformHighEstimate_iff_old hPT).1 hnew)

theorem exists_quarticSignedPoleFixedHigh_offLine_forces_explicitOriginVariationEstimate_failure :
    ∃ CV T : ℝ,
      0 <= CV
        ∧ quarticPlattTrudgianCutoff <= T
        ∧
      (
        (∃ t : ℝ, T < t ∧
          ∃ rho : Zeros,
            (rho : ℂ).im = t ∧ heightOf rho ≠ 0)
        ->
        ¬ LiteralFarExplicitOriginVariationUniformHighEstimate CV T
      ) := by
  obtain ⟨CV,T,hCV,hPT,hexclude⟩ :=
    exists_quarticSignedPoleFixedHigh_explicitOriginVariationEstimate_excludes_offLine
  refine ⟨CV,T,hCV,hPT,?_⟩
  rintro ⟨t,ht,rho,him,hoff⟩ hnew
  exact hexclude hnew ht him hoff


/-!
## Local-budget slack normal form

The canonical high residual has a simpler exact form than either the literal
far-minus-mu or the Fourier center-density presentation:

  H_W = completedSignedResidual - 1/2 * canonicalLiteralLocalExact.

The terminal margin is

  2*heightDefect - 1/2*postSixthTerminalLocalM6Budget.

Hence the terminal inequality is exactly equivalent to

  completedSignedResidual
    + 1/2 * (postSixthTerminalLocalM6Budget
             - canonicalLiteralLocalExact)
  < 2*heightDefect.

The parenthesized quantity is the already-paid local upper-bound slack.
This isolates all genuinely global analytic debt in completedSignedResidual.
-/

theorem QuarticFourSignedPolePair.canonicalSignedHighResidual_eq_completed_sub_localHalf
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    W.canonicalSignedHighResidual
      =
    W.completedSignedResidual
      - (1/2 : ℝ) * W.canonicalLiteralLocalExact := by
  unfold QuarticFourSignedPolePair.canonicalSignedHighResidual
    QuarticFourSignedPolePair.canonicalLiteralVsPairedLocalCorrection
  rw [W.canonicalFarBoundaryCoupledCompensation_eq_completed_sub_localPaired ht]
  ring

def QuarticFourSignedPolePair.canonicalLocalBudgetSlack
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (EV : ℝ) : ℝ :=
  W.postSixthTerminalLocalM6Budget EV
    - W.canonicalLiteralLocalExact

theorem QuarticFourSignedPolePair.postSixthCanonicalSignedHighCut_iff_completed_plus_localSlack
    {t EV : ℝ}
    (ht : 200 <= t)
    (W : QuarticFourSignedPolePair t)
    (rho : Zeros) :
    W.PostSixthCanonicalSignedHighCut rho EV
      ↔
    W.completedSignedResidual
        + (1/2 : ℝ) * W.canonicalLocalBudgetSlack EV
      <
    2 * W.combinedZeroHeightDefect rho := by
  unfold QuarticFourSignedPolePair.PostSixthCanonicalSignedHighCut
    QuarticFourSignedPolePair.postSixthTerminalResidualMargin
    QuarticFourSignedPolePair.canonicalLocalBudgetSlack
  rw [W.canonicalSignedHighResidual_eq_completed_sub_localHalf
    (by linarith : 0 < t)]
  constructor <;> intro h <;> linarith

theorem QuarticFourSignedPolePair.canonicalLocalBudgetSlack_nonneg
    {t EV : ℝ}
    (ht : 200 <= t)
    (W : QuarticFourSignedPolePair t)
    (hM6lo :
      -(3/20 : ℝ) * Real.pi^6 <= W.signedProfileMomentSix)
    (hM6neg : W.signedProfileMomentSix < 0)
    (hV :
      |quarticSignedPoleRvMVerticalFourthDiscrepancy
        t
        (quarticSignedPoleLocalHalfWidth
          t quarticSignedPoleCanonicalLocalRadius)|
        <= EV) :
    0 <= W.canonicalLocalBudgetSlack EV := by
  let n := quarticSignedPoleCanonicalLocalExhaustionIndex t
  have hn :
      quarticSignedPoleCanonicalPhysicalHalfWidth t < (n : ℝ) := by
    dsimp [n]
    exact quarticSignedPoleCanonicalLocalExhaustionIndex_spec t
  have hlocal :=
    W.literalLocalExactAt_le_postSixthTerminalLocalM6Budget
      ht hM6lo hM6neg n hn hV
  have hstab :=
    W.literalLocalExactAt_eq_canonical
      (by linarith : 0 < t) n hn
  rw [hstab] at hlocal
  unfold QuarticFourSignedPolePair.canonicalLocalBudgetSlack
  linarith

def CompletedResidualWithLocalSlackUniformHighEstimate
    (CV T : ℝ) : Prop :=
  ∀ {t : ℝ},
    T < t ->
    ∀ {rho : Zeros},
      (rho : ℂ).im = t ->
      heightOf rho ≠ 0 ->
      ∃ W : QuarticFourSignedPolePair t,
        quarticSignedPoleStrengthFloor <= W.targetStrength
          ∧
        -(3/20 : ℝ) * Real.pi^6 <= W.signedProfileMomentSix
          ∧
        W.signedProfileMomentSix < 0
          ∧
        8/t < W.quantitativeTargetRadius
          ∧
        W.completedSignedResidual
            + (1/2 : ℝ) *
              W.canonicalLocalBudgetSlack
                (quarticSignedPoleCanonicalV4Error CV t)
          <
        2 * W.combinedZeroHeightDefect rho

theorem completedResidualWithLocalSlackUniformHighEstimate_iff_literalFar
    {CV T : ℝ}
    (hPT : quarticPlattTrudgianCutoff <= T) :
    CompletedResidualWithLocalSlackUniformHighEstimate CV T
      ↔
    LiteralFarMinusMuUniformHighEstimate CV T := by
  constructor
  · intro hnew t ht rho him hoff
    obtain ⟨W,hS,hM6lo,hM6neg,hband,hcut⟩ :=
      hnew ht him hoff
    have ht200 : 200 <= t := by
      have hPT200 := quarticPlattTrudgianCutoff_gt_twoHundred
      have hPTt : quarticPlattTrudgianCutoff < t :=
        lt_of_le_of_lt hPT ht
      linarith
    refine ⟨W,hS,hM6lo,hM6neg,hband,?_⟩
    have hcanon :
        W.PostSixthCanonicalSignedHighCut rho
          (quarticSignedPoleCanonicalV4Error CV t) :=
      (W.postSixthCanonicalSignedHighCut_iff_completed_plus_localSlack
        ht200 rho).2 hcut
    exact
      (W.postSixthCanonicalSignedHighCut_iff_literalFar
        ht200 rho).1 hcanon
  · intro hold t ht rho him hoff
    obtain ⟨W,hS,hM6lo,hM6neg,hband,hcut⟩ :=
      hold ht him hoff
    have ht200 : 200 <= t := by
      have hPT200 := quarticPlattTrudgianCutoff_gt_twoHundred
      have hPTt : quarticPlattTrudgianCutoff < t :=
        lt_of_le_of_lt hPT ht
      linarith
    refine ⟨W,hS,hM6lo,hM6neg,hband,?_⟩
    have hcanon :
        W.PostSixthCanonicalSignedHighCut rho
          (quarticSignedPoleCanonicalV4Error CV t) :=
      (W.postSixthCanonicalSignedHighCut_iff_literalFar
        ht200 rho).2 hcut
    exact
      (W.postSixthCanonicalSignedHighCut_iff_completed_plus_localSlack
        ht200 rho).1 hcanon

theorem exists_quarticSignedPoleFixedHigh_completedResidualWithLocalSlack_excludes_offLine :
    ∃ CV T : ℝ,
      0 <= CV
        ∧ quarticPlattTrudgianCutoff <= T
        ∧
      (
        CompletedResidualWithLocalSlackUniformHighEstimate CV T
        ->
        ∀ {t : ℝ},
          T < t ->
          ∀ {rho : Zeros},
            (rho : ℂ).im = t ->
            heightOf rho ≠ 0 ->
            False
      ) := by
  obtain ⟨CV,T,hCV,hPT,hexclude⟩ :=
    exists_quarticSignedPoleFixedHigh_uniformLiteralFarMinusMuEstimate_excludes_offLine
  refine ⟨CV,T,hCV,hPT,?_⟩
  intro hnew
  exact hexclude
    ((completedResidualWithLocalSlackUniformHighEstimate_iff_literalFar hPT).1 hnew)


/-!
## Exact quartic-scale paired Abel normalization

Let r=t/16.  The existing pointwise theorem gives, for q >= 0,

  r^7 * pairedCenteredAbelOffset(r*q)
    = C'_W(q) * A4_W(q),

where A4_W is the antisymmetric quartic-scale centered discrepancy.

Changing variables s=r*q therefore yields the exact finite identity

  normalizedPairedAbelPartial(n)
    = r^6 * pairedCenteredAbelPartial(n).

Thus the global N-mu correlation is placed on the same quartic r^-6 scale as
the terminal target without any estimate.
-/

def QuarticFourSignedPolePair.normalizedPairedAbelIntegrand
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (q : ℝ) : ℝ :=
  W.normalizedOrdinateCosineD1 q
    * W.quarticScaleAntisymmetricDiscrepancy q

def QuarticFourSignedPolePair.normalizedPairedAbelPartial
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (n : ℕ) : ℝ :=
  ∫ q in (0 : ℝ)..((n : ℝ)/(t/16)),
    W.normalizedPairedAbelIntegrand q

theorem QuarticFourSignedPolePair.normalizedPairedAbelPartial_eq_quarticScale
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (n : ℕ) :
    W.normalizedPairedAbelPartial n
      =
    (t/16)^6 * W.pairedCenteredAbelPartial n := by
  let r : ℝ := t/16
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hupper : 0 <= (n : ℝ)/r := by positivity
  have hpoint :
      (∫ q in (0 : ℝ)..((n : ℝ)/r),
        W.normalizedPairedAbelIntegrand q)
        =
      ∫ q in (0 : ℝ)..((n : ℝ)/r),
        r^7 * W.pairedCenteredAbelOffset (r*q) := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [Set.uIcc_of_le hupper] at hq
    unfold QuarticFourSignedPolePair.normalizedPairedAbelIntegrand
    have hs :=
      W.pairedCenteredAbelOffset_quarticScale
        ht (q:=q) hq.1
    dsimp [r] at hs
    symm
    exact hs
  unfold QuarticFourSignedPolePair.normalizedPairedAbelPartial
  change
    (∫ q in (0 : ℝ)..((n : ℝ)/r),
      W.normalizedPairedAbelIntegrand q)
      =
    r^6 * W.pairedCenteredAbelPartial n
  rw [hpoint, intervalIntegral.integral_const_mul]
  have hscale :=
    intervalIntegral.smul_integral_comp_mul_add
      (f:=W.pairedCenteredAbelOffset)
      (a:=(0 : ℝ))
      (b:=((n : ℝ)/r))
      r 0
  have hscale' :
      r *
        (∫ q in (0 : ℝ)..((n : ℝ)/r),
          W.pairedCenteredAbelOffset (r*q))
        =
      W.pairedCenteredAbelPartial n := by
    unfold QuarticFourSignedPolePair.pairedCenteredAbelPartial
    simpa [smul_eq_mul, hr0] using hscale
  calc
    r^7 *
        (∫ q in (0 : ℝ)..((n : ℝ)/r),
          W.pairedCenteredAbelOffset (r*q))
      =
    r^6 *
      (
        r *
        (∫ q in (0 : ℝ)..((n : ℝ)/r),
          W.pairedCenteredAbelOffset (r*q))
      ) := by ring
    _ = r^6 * W.pairedCenteredAbelPartial n := by
      rw [hscale']

theorem exists_quarticFourSignedPole_normalizedPairedAbel_tendsto :
    ∃ T0 : ℝ,
      ∀ {t : ℝ},
        (W : QuarticFourSignedPolePair t) ->
        T0 <= t ->
        Tendsto W.normalizedPairedAbelPartial atTop
          (𝓝 (- (t/16)^6 * W.signedNMuPair)) := by
  obtain ⟨T0,hT0⟩ :=
    exists_quarticFourSignedPole_combinedCenteredAbel_tendsto
  refine ⟨max T0 1,?_⟩
  intro t W ht
  have ht0 : 0 < t := by
    have h1 : 1 <= t := (le_max_right T0 1).trans ht
    linarith
  have htBase : T0 <= t :=
    (le_max_left T0 1).trans ht
  have hcombined := hT0 W htBase
  have hpaired :
      Tendsto W.pairedCenteredAbelPartial atTop
        (𝓝 (-W.signedNMuPair)) := by
    apply hcombined.congr'
    exact Filter.Eventually.of_forall fun n => by
      symm
      exact W.combinedCenteredAbelPartial_eq_paired ht0 n
  have hscaled :
      Tendsto
        (fun n : ℕ => (t/16)^6 * W.pairedCenteredAbelPartial n)
        atTop
        (𝓝 ((t/16)^6 * (-W.signedNMuPair))) :=
    tendsto_const_nhds.mul hpaired
  apply hscaled.congr'
  filter_upwards with n
  rw [W.normalizedPairedAbelPartial_eq_quarticScale ht0 n]
  ring

theorem QuarticFourSignedPolePair.quarticScaleCompletedResidual_eq_normalizedPairedLimit
    {t L : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hlim :
      Tendsto W.normalizedPairedAbelPartial atTop (𝓝 L))
    (hcanonical :
      Tendsto W.normalizedPairedAbelPartial atTop
        (𝓝 (- (t/16)^6 * W.signedNMuPair))) :
    W.quarticScaleCompletedResidual
      =
    -(1/2 : ℝ) * L
      + W.quarticScaleHorizontalRemainder := by
  have huniq := tendsto_nhds_unique hlim hcanonical
  rw [W.quarticScaleCompletedResidual_eq]
  rw [huniq]
  ring


def QuarticFourSignedPolePair.quarticScaleSymmetricWindowDiscrepancy
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (q : ℝ) : ℝ :=
  (t/16)^4
    * zetaMuCumulativeDiscrepancy
        (t - (t/16)*q)
        (t + (t/16)*q)

theorem QuarticFourSignedPolePair.quarticScaleAntisymmetricDiscrepancy_eq_literalSymmetric
    {t q : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hq : 0 <= q) :
    W.quarticScaleAntisymmetricDiscrepancy q
      =
    W.quarticScaleSymmetricWindowDiscrepancy q := by
  unfold QuarticFourSignedPolePair.quarticScaleSymmetricWindowDiscrepancy
  exact
    W.quarticScaleAntisymmetricDiscrepancy_eq_symmetricWindow
      ht hq

theorem QuarticFourSignedPolePair.normalizedPairedAbelPartial_eq_literalSymmetric
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (n : ℕ) :
    W.normalizedPairedAbelPartial n
      =
    ∫ q in (0 : ℝ)..((n : ℝ)/(t/16)),
      W.normalizedOrdinateCosineD1 q
        * W.quarticScaleSymmetricWindowDiscrepancy q := by
  have hr : 0 < t/16 := by positivity
  have hupper : 0 <= (n : ℝ)/(t/16) := by positivity
  unfold QuarticFourSignedPolePair.normalizedPairedAbelPartial
    QuarticFourSignedPolePair.normalizedPairedAbelIntegrand
  apply intervalIntegral.integral_congr
  intro q hq
  rw [Set.uIcc_of_le hupper] at hq
  rw [W.quarticScaleAntisymmetricDiscrepancy_eq_literalSymmetric
    ht hq.1]

def QuarticFourSignedPolePair.normalizedOuterPairedAbelAt
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (n : ℕ) : ℝ :=
  ∫ q in quarticSignedPoleCanonicalLocalRadius..((n : ℝ)/(t/16)),
    W.normalizedPairedAbelIntegrand q

theorem QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_eq_literalSymmetric
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (n : ℕ)
    (hn :
      quarticSignedPoleCanonicalPhysicalHalfWidth t
        <= (n : ℝ)) :
    W.normalizedOuterPairedAbelAt n
      =
    ∫ q in quarticSignedPoleCanonicalLocalRadius..((n : ℝ)/(t/16)),
      W.normalizedOrdinateCosineD1 q
        * W.quarticScaleSymmetricWindowDiscrepancy q := by
  have hr : 0 < t/16 := by positivity
  have hlower : 0 <= quarticSignedPoleCanonicalLocalRadius :=
    quarticSignedPoleCanonicalLocalRadius_pos.le
  have hupper :
      quarticSignedPoleCanonicalLocalRadius
        <= (n : ℝ)/(t/16) := by
    rw [le_div_iff₀ hr]
    unfold quarticSignedPoleCanonicalPhysicalHalfWidth at hn
    exact hn
  unfold QuarticFourSignedPolePair.normalizedOuterPairedAbelAt
    QuarticFourSignedPolePair.normalizedPairedAbelIntegrand
  apply intervalIntegral.integral_congr
  intro q hq
  rw [Set.uIcc_of_le hupper] at hq
  rw [W.quarticScaleAntisymmetricDiscrepancy_eq_literalSymmetric
    ht (hlower.trans hq.1)]

theorem QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_eq_quarticScale
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (n : ℕ)
    (hn :
      quarticSignedPoleCanonicalPhysicalHalfWidth t
        <= (n : ℝ)) :
    W.normalizedOuterPairedAbelAt n
      =
    (t/16)^6 * W.canonicalOuterPairedAbelAt n := by
  let r : ℝ := t/16
  let eta : ℝ := quarticSignedPoleCanonicalLocalRadius
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr0 : r ≠ 0 := ne_of_gt hr
  have heta : 0 < eta := by
    dsimp [eta]
    exact quarticSignedPoleCanonicalLocalRadius_pos
  have hupper : eta <= (n : ℝ)/r := by
    rw [le_div_iff₀ hr]
    dsimp [eta,r]
    unfold quarticSignedPoleCanonicalPhysicalHalfWidth at hn
    exact hn
  have hpoint :
      (∫ q in eta..((n : ℝ)/r),
        W.normalizedPairedAbelIntegrand q)
        =
      ∫ q in eta..((n : ℝ)/r),
        r^7 * W.pairedCenteredAbelOffset (r*q) := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [Set.uIcc_of_le hupper] at hq
    unfold QuarticFourSignedPolePair.normalizedPairedAbelIntegrand
    have hs :=
      W.pairedCenteredAbelOffset_quarticScale
        ht (q:=q) (heta.le.trans hq.1)
    dsimp [r] at hs
    symm
    exact hs
  unfold QuarticFourSignedPolePair.normalizedOuterPairedAbelAt
  change
    (∫ q in eta..((n : ℝ)/r),
      W.normalizedPairedAbelIntegrand q)
      =
    r^6 * W.canonicalOuterPairedAbelAt n
  rw [hpoint, intervalIntegral.integral_const_mul]
  have hscale :=
    intervalIntegral.smul_integral_comp_mul_add
      (f:=W.pairedCenteredAbelOffset)
      (a:=eta)
      (b:=((n : ℝ)/r))
      r 0
  have hscale' :
      r *
        (∫ q in eta..((n : ℝ)/r),
          W.pairedCenteredAbelOffset (r*q))
        =
      W.canonicalOuterPairedAbelAt n := by
    unfold QuarticFourSignedPolePair.canonicalOuterPairedAbelAt
    dsimp [eta,r]
    simpa [smul_eq_mul, hr0,
      quarticSignedPoleCanonicalPhysicalHalfWidth] using hscale
  calc
    r^7 *
        (∫ q in eta..((n : ℝ)/r),
          W.pairedCenteredAbelOffset (r*q))
      =
    r^6 *
      (
        r *
        (∫ q in eta..((n : ℝ)/r),
          W.pairedCenteredAbelOffset (r*q))
      ) := by ring
    _ = r^6 * W.canonicalOuterPairedAbelAt n := by
      rw [hscale']

def QuarticFourSignedPolePair.quarticScaleOuterPairedHorizontalAt
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (n : ℕ) : ℝ :=
  -(1/2 : ℝ) * W.normalizedOuterPairedAbelAt n
    + W.quarticScaleHorizontalRemainder

theorem QuarticFourSignedPolePair.quarticScaleOuterPairedHorizontalAt_eq
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (n : ℕ)
    (hn :
      quarticSignedPoleCanonicalPhysicalHalfWidth t
        <= (n : ℝ)) :
    W.quarticScaleOuterPairedHorizontalAt n
      =
    (t/16)^6 * W.canonicalOuterPairedHorizontalAt n := by
  unfold QuarticFourSignedPolePair.quarticScaleOuterPairedHorizontalAt
    QuarticFourSignedPolePair.quarticScaleHorizontalRemainder
    QuarticFourSignedPolePair.canonicalOuterPairedHorizontalAt
  rw [W.normalizedOuterPairedAbelAt_eq_quarticScale ht n hn]
  ring


/-!
## Dimensionless outer-terminal exhaustion

The normalized outer Abel integral already owns the entire vertical
zero-distribution channel outside the canonical local radius. Add the exact
horizontal correction and subtract the fixed literal-vs-paired local
correction on the same r^6 scale.

The resulting finite scalar converges to r^6 times the canonical signed high
residual. This is the final representation recut before genuinely new
zero-distribution analysis.
-/

def QuarticFourSignedPolePair.quarticScaleCanonicalLocalCorrection
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) : ℝ :=
  (t/16)^6 * W.canonicalLiteralVsPairedLocalCorrection

def QuarticFourSignedPolePair.quarticScaleOuterTerminalAt
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (n : ℕ) : ℝ :=
  W.quarticScaleOuterPairedHorizontalAt n
    - W.quarticScaleCanonicalLocalCorrection

theorem QuarticFourSignedPolePair.normalizedPairedAbelPartial_eq_local_add_outer
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (n : ℕ)
    (hn :
      quarticSignedPoleCanonicalPhysicalHalfWidth t
        <= (n : ℝ)) :
    W.normalizedPairedAbelPartial n
      =
    (t/16)^6 * W.canonicalLocalPairedAbel
      + W.normalizedOuterPairedAbelAt n := by
  rw [W.normalizedPairedAbelPartial_eq_quarticScale ht n,
      W.normalizedOuterPairedAbelAt_eq_quarticScale ht n hn,
      W.pairedCenteredAbelPartial_eq_local_add_outer ht n hn]
  ring

theorem exists_quarticFourSignedPole_normalizedOuterPairedAbel_tendsto :
    ∃ T0 : ℝ, 1 <= T0 ∧
      ∀ {t : ℝ},
        (W : QuarticFourSignedPolePair t) ->
        T0 <= t ->
        Tendsto W.normalizedOuterPairedAbelAt atTop
          (𝓝
            (
              - (t/16)^6 * W.signedNMuPair
              - (t/16)^6 * W.canonicalLocalPairedAbel
            )) := by
  obtain ⟨Tbase,hTbase⟩ :=
    exists_quarticFourSignedPole_normalizedPairedAbel_tendsto
  let T0 : ℝ := max Tbase 1
  refine ⟨T0,le_max_right _ _,?_⟩
  intro t W ht
  have ht0 : 0 < t := by
    have h1 : 1 <= t := (le_max_right Tbase 1).trans ht
    linarith
  have htBase : Tbase <= t :=
    (le_max_left Tbase 1).trans ht
  have htotal := hTbase W htBase
  let N := quarticSignedPoleCanonicalLocalExhaustionIndex t
  have hN :
      quarticSignedPoleCanonicalPhysicalHalfWidth t < (N : ℝ) := by
    dsimp [N]
    exact quarticSignedPoleCanonicalLocalExhaustionIndex_spec t
  have hevent :
      ∀ᶠ n : ℕ in atTop,
        quarticSignedPoleCanonicalPhysicalHalfWidth t <= (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNN : (N : ℝ) <= (n : ℝ) := by exact_mod_cast hn
    exact hN.le.trans hNN
  have heq :
      ∀ᶠ n : ℕ in atTop,
        W.normalizedOuterPairedAbelAt n
          =
        W.normalizedPairedAbelPartial n
          - (t/16)^6 * W.canonicalLocalPairedAbel := by
    filter_upwards [hevent] with n hn
    rw [W.normalizedPairedAbelPartial_eq_local_add_outer ht0 n hn]
    ring
  have hsub :
      Tendsto
        (fun n : ℕ =>
          W.normalizedPairedAbelPartial n
            - (t/16)^6 * W.canonicalLocalPairedAbel)
        atTop
        (𝓝
          (
            - (t/16)^6 * W.signedNMuPair
            - (t/16)^6 * W.canonicalLocalPairedAbel
          )) :=
    htotal.sub_const _
  exact hsub.congr' heq.symm

theorem exists_quarticFourSignedPole_quarticScaleOuterPairedHorizontal_tendsto :
    ∃ T0 : ℝ, 1 <= T0 ∧
      ∀ {t : ℝ},
        (W : QuarticFourSignedPolePair t) ->
        T0 <= t ->
        Tendsto W.quarticScaleOuterPairedHorizontalAt atTop
          (𝓝 ((t/16)^6 * W.canonicalFarBoundaryCoupledCompensation)) := by
  obtain ⟨T0,hT01,hT0⟩ :=
    exists_quarticFourSignedPole_normalizedOuterPairedAbel_tendsto
  refine ⟨T0,hT01,?_⟩
  intro t W ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (hT01.trans ht)
  have houter := hT0 W ht
  have hscaled :
      Tendsto
        (fun n : ℕ =>
          -(1/2 : ℝ) * W.normalizedOuterPairedAbelAt n
            + W.quarticScaleHorizontalRemainder)
        atTop
        (𝓝
          (
            -(1/2 : ℝ) *
              (
                - (t/16)^6 * W.signedNMuPair
                - (t/16)^6 * W.canonicalLocalPairedAbel
              )
            + W.quarticScaleHorizontalRemainder
          )) :=
    (tendsto_const_nhds.mul houter).add_const _
  have htarget :
      -(1/2 : ℝ) *
          (
            - (t/16)^6 * W.signedNMuPair
            - (t/16)^6 * W.canonicalLocalPairedAbel
          )
        + W.quarticScaleHorizontalRemainder
      =
      (t/16)^6 * W.canonicalFarBoundaryCoupledCompensation := by
    unfold QuarticFourSignedPolePair.quarticScaleHorizontalRemainder
    rw [W.canonicalFarBoundaryCoupledCompensation_eq_completed_sub_localPaired ht0]
    unfold QuarticFourSignedPolePair.completedSignedResidual
      QuarticFourSignedPolePair.canonicalLocalPairedContribution
    ring
  unfold QuarticFourSignedPolePair.quarticScaleOuterPairedHorizontalAt
  rw [← htarget]
  exact hscaled

theorem exists_quarticFourSignedPole_quarticScaleOuterTerminal_tendsto :
    ∃ T0 : ℝ, 1 <= T0 ∧
      ∀ {t : ℝ},
        (W : QuarticFourSignedPolePair t) ->
        T0 <= t ->
        Tendsto W.quarticScaleOuterTerminalAt atTop
          (𝓝 ((t/16)^6 * W.canonicalSignedHighResidual)) := by
  obtain ⟨T0,hT01,hT0⟩ :=
    exists_quarticFourSignedPole_quarticScaleOuterPairedHorizontal_tendsto
  refine ⟨T0,hT01,?_⟩
  intro t W ht
  have houter := hT0 W ht
  have hsub :
      Tendsto
        (fun n : ℕ =>
          W.quarticScaleOuterPairedHorizontalAt n
            - W.quarticScaleCanonicalLocalCorrection)
        atTop
        (𝓝
          (
            (t/16)^6 * W.canonicalFarBoundaryCoupledCompensation
              - W.quarticScaleCanonicalLocalCorrection
          )) :=
    houter.sub_const _
  have htarget :
      (t/16)^6 * W.canonicalFarBoundaryCoupledCompensation
          - W.quarticScaleCanonicalLocalCorrection
        =
      (t/16)^6 * W.canonicalSignedHighResidual := by
    unfold QuarticFourSignedPolePair.quarticScaleCanonicalLocalCorrection
      QuarticFourSignedPolePair.canonicalSignedHighResidual
    ring
  unfold QuarticFourSignedPolePair.quarticScaleOuterTerminalAt
  rw [← htarget]
  exact hsub


/-!
## Finite-Q terminal interface

Because the dimensionless outer-terminal sequence converges to r^6 H_W, the
strict canonical high cut is equivalent to an eventual finite-Q bound with a
positive slack.  This removes improper limits from the statement a future
ordinary analytic proof must establish.
-/

def QuarticFourSignedPolePair.QuarticScaleOuterTerminalEventuallyBelowMargin
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (rho : Zeros)
    (EV : ℝ) : Prop :=
  ∃ eps : ℝ, 0 < eps ∧
    ∀ᶠ n : ℕ in atTop,
      W.quarticScaleOuterTerminalAt n
        <=
      (t/16)^6 * W.postSixthTerminalResidualMargin rho EV - eps

theorem QuarticFourSignedPolePair.quarticScaleOuterTerminalEventuallyBelowMargin_iff_highCut
    {t EV : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (rho : Zeros)
    (hlim :
      Tendsto W.quarticScaleOuterTerminalAt atTop
        (𝓝 ((t/16)^6 * W.canonicalSignedHighResidual))) :
    W.QuarticScaleOuterTerminalEventuallyBelowMargin rho EV
      ↔
    W.PostSixthCanonicalSignedHighCut rho EV := by
  let L : ℝ := (t/16)^6 * W.canonicalSignedHighResidual
  let M : ℝ := (t/16)^6 * W.postSixthTerminalResidualMargin rho EV
  have hr6 : 0 < (t/16)^6 := by positivity
  constructor
  · rintro ⟨eps,heps,hev⟩
    have hle :
        L <= M - eps := by
      apply le_of_tendsto hlim
      exact hev
    unfold QuarticFourSignedPolePair.PostSixthCanonicalSignedHighCut
    dsimp [L,M] at hle
    have hscaled :
        (t/16)^6 * W.canonicalSignedHighResidual
          <
        (t/16)^6 * W.postSixthTerminalResidualMargin rho EV := by
      linarith
    exact (mul_lt_mul_left hr6).mp hscaled
  · intro hcut
    unfold QuarticFourSignedPolePair.PostSixthCanonicalSignedHighCut at hcut
    have hscaled :
        L < M := by
      dsimp [L,M]
      exact (mul_lt_mul_left hr6).2 hcut
    let eps : ℝ := (M-L)/2
    have heps : 0 < eps := by
      dsimp [eps]
      linarith
    have htarget : L < M - eps := by
      dsimp [eps]
      linarith
    have hev :
        ∀ᶠ n : ℕ in atTop,
          W.quarticScaleOuterTerminalAt n < M - eps :=
      (tendsto_order.1 hlim).2 _ htarget
    refine ⟨eps,heps,?_⟩
    filter_upwards [hev] with n hn
    exact hn.le

def QuarticScaleOuterTerminalFiniteQUniformHighEstimate
    (CV T : ℝ) : Prop :=
  ∀ {t : ℝ},
    T < t ->
    ∀ {rho : Zeros},
      (rho : ℂ).im = t ->
      heightOf rho ≠ 0 ->
      ∃ W : QuarticFourSignedPolePair t,
        quarticSignedPoleStrengthFloor <= W.targetStrength
          ∧
        -(3/20 : ℝ) * Real.pi^6 <= W.signedProfileMomentSix
          ∧
        W.signedProfileMomentSix < 0
          ∧
        8/t < W.quantitativeTargetRadius
          ∧
        W.QuarticScaleOuterTerminalEventuallyBelowMargin
          rho (quarticSignedPoleCanonicalV4Error CV t)

theorem exists_quarticSignedPoleFixedHigh_finiteQOuterTerminalEstimate_excludes_offLine :
    ∃ CV T : ℝ,
      0 <= CV
        ∧ quarticPlattTrudgianCutoff <= T
        ∧
      (
        QuarticScaleOuterTerminalFiniteQUniformHighEstimate CV T
        ->
        ∀ {t : ℝ},
          T < t ->
          ∀ {rho : Zeros},
            (rho : ℂ).im = t ->
            heightOf rho ≠ 0 ->
            False
      ) := by
  obtain ⟨Tlim,hTlim1,hTlim⟩ :=
    exists_quarticFourSignedPole_quarticScaleOuterTerminal_tendsto
  obtain ⟨CV,Tbase,hCV,hPT,hcompile⟩ :=
    exists_quarticSignedPoleFixedHigh_compiles_selectedLiteralFarMinusMuHighCut
  let T : ℝ := max Tbase Tlim
  refine ⟨CV,T,hCV,?_,?_⟩
  · exact hPT.trans (le_max_left _ _)
  · intro hfinite t ht rho him hoff
    have htBase : Tbase < t :=
      lt_of_le_of_lt (le_max_left Tbase Tlim) ht
    have htLim : Tlim <= t :=
      (le_max_right Tbase Tlim).trans ht.le
    obtain ⟨W,hS,hM6lo,hM6neg,hband,hfiniteCut⟩ :=
      hfinite ht him hoff
    have ht0 : 0 < t := by
      have hPT200 := quarticPlattTrudgianCutoff_gt_twoHundred
      have hPTt : quarticPlattTrudgianCutoff < t :=
        lt_of_le_of_lt (hPT.trans (le_max_left _ _)) ht
      linarith
    have hlim := hTlim W htLim
    have hcanonical :
        W.PostSixthCanonicalSignedHighCut rho
          (quarticSignedPoleCanonicalV4Error CV t) :=
      (W.quarticScaleOuterTerminalEventuallyBelowMargin_iff_highCut
        ht0 rho hlim).1 hfiniteCut
    have hliteral :
        (1/2 : ℝ)
          *
          (
            W.canonicalLiteralFarPairSource
            -
            ∫ tau : ℝ,
              W.signedOrdinateTest tau * Zeta23.mu tau
          )
          <
        W.postSixthTerminalResidualMargin rho
          (quarticSignedPoleCanonicalV4Error CV t) :=
      (W.postSixthCanonicalSignedHighCut_iff_literalFar
        (by
          have hPT200 := quarticPlattTrudgianCutoff_gt_twoHundred
          have hPTt : quarticPlattTrudgianCutoff < t :=
            lt_of_le_of_lt (hPT.trans (le_max_left _ _)) ht
          linarith)
        rho).1 hcanonical
    exact
      hcompile htBase him hoff
        ⟨W,hS,hM6lo,hM6neg,hband,hliteral⟩


/-!
## Four-primitive scale cancellation

The normalized outer wall contains

  A4(q) = r^4 * D(t-r*q,t+r*q),   r=t/16.

A pointwise estimate on A4 is far too expensive.  But after four primitives in
the normalized variable, the apparent r^4 loss cancels *exactly* against the
affine change of variables and the cubic Cesaro kernel.

Define the fourth primitive anchored at the canonical normalized cut eta0:

  P4_q(Q)
    = ∫_[eta0,Q] ((Q-q)^3/6) * A4(q) dq.

Define its physical-halfwidth counterpart:

  P4_s(Q)
    = ∫_[r*eta0,r*Q]
        ((r*Q-s)^3/6) * D(t-s,t+s) ds.

Then P4_q(Q)=P4_s(Q) exactly.  This is the first nontrivial mechanism in the
current reduction that can supply the four missing inverse powers without a
pointwise r^-4 discrepancy estimate.

No bound on this primitive is asserted here.
-/

def QuarticFourSignedPolePair.outerSymmetricDiscrepancyFourthPrimitive
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (Q : ℝ) : ℝ :=
  ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
    ((Q-q)^3 / 6)
      * W.quarticScaleSymmetricWindowDiscrepancy q

def QuarticFourSignedPolePair.outerSymmetricDiscrepancyFourthPhysicalPrimitive
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (Q : ℝ) : ℝ :=
  let r := t/16
  let eta := quarticSignedPoleCanonicalLocalRadius
  ∫ s in (r*eta)..(r*Q),
    ((r*Q-s)^3 / 6)
      * zetaMuCumulativeDiscrepancy (t-s) (t+s)

theorem QuarticFourSignedPolePair.outerSymmetricDiscrepancyFourthPrimitive_eq_physical
    {t Q : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t) :
    W.outerSymmetricDiscrepancyFourthPrimitive Q
      =
    W.outerSymmetricDiscrepancyFourthPhysicalPrimitive Q := by
  let r : ℝ := t/16
  let eta : ℝ := quarticSignedPoleCanonicalLocalRadius
  let f : ℝ -> ℝ := fun s =>
    ((r*Q-s)^3 / 6)
      * zetaMuCumulativeDiscrepancy (t-s) (t+s)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hscale :=
    intervalIntegral.smul_integral_comp_mul_add
      (f:=f) (a:=eta) (b:=Q) r 0
  unfold QuarticFourSignedPolePair.outerSymmetricDiscrepancyFourthPrimitive
    QuarticFourSignedPolePair.outerSymmetricDiscrepancyFourthPhysicalPrimitive
    QuarticFourSignedPolePair.quarticScaleSymmetricWindowDiscrepancy
  dsimp [r,eta] at hscale ⊢
  rw [show
      (fun q : ℝ =>
        ((Q-q)^3 / 6)
          *
        ((t/16)^4
          * zetaMuCumulativeDiscrepancy
              (t-(t/16)*q)
              (t+(t/16)*q)))
      =
      fun q =>
        (t/16) *
          (
            (((t/16)*Q - (t/16)*q)^3 / 6)
              *
            zetaMuCumulativeDiscrepancy
              (t-(t/16)*q)
              (t+(t/16)*q)
          ) by
        funext q
        ring]
  rw [intervalIntegral.integral_const_mul]
  simpa [smul_eq_mul] using hscale

def QuarticFourSignedPolePair.OuterFourthPrimitiveUniformBound
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (B : ℝ) : Prop :=
  ∀ Q : ℝ,
    quarticSignedPoleCanonicalLocalRadius <= Q ->
    |W.outerSymmetricDiscrepancyFourthPhysicalPrimitive Q| <= B

theorem QuarticFourSignedPolePair.outerFourthPrimitiveUniformBound_normalized
    {t B Q : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hB : W.OuterFourthPrimitiveUniformBound B)
    (hQ : quarticSignedPoleCanonicalLocalRadius <= Q) :
    |W.outerSymmetricDiscrepancyFourthPrimitive Q| <= B := by
  rw [W.outerSymmetricDiscrepancyFourthPrimitive_eq_physical ht]
  exact hB Q hQ

/-!
Source firewall.

A future donor for OuterFourthPrimitiveUniformBound must be unconditional in
the RH proof context.  Conditional pointwise bounds for the classical
iterated argument functions S_n(t) may be useful as diagnostics, but importing
an RH-conditional S_n theorem here would be circular and therefore cannot pay
the Clay-facing analytic debt.
-/

def OuterFourthPrimitiveDonorBoundary : Prop :=
  True

theorem outerFourthPrimitiveDonorBoundary : OuterFourthPrimitiveDonorBoundary := by
  trivial


/-!
## Fourfold IBP specialization to the literal outer discrepancy

This theorem is the direct bridge from the finite-Q carrier to the canonical
anchored primitive ladder.  The only remaining measure-theoretic premise is
finite-interval integrability of the literal symmetric discrepancy itself.
No differentiability of the zero staircase is assumed.
-/

theorem QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_fourfold_ibp
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (n : ℕ)
    (hn :
      quarticSignedPoleCanonicalPhysicalHalfWidth t
        <= (n : ℝ))
    (hA :
      IntervalIntegrable
        W.quarticScaleSymmetricWindowDiscrepancy
        volume
        quarticSignedPoleCanonicalLocalRadius
        ((n : ℝ)/(t/16))) :
    W.normalizedOuterPairedAbelAt n
      =
    fourfoldIBPBoundary
      W.normalizedOrdinateCosineD1
      (compactCosineD2
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t))
      (compactCosineD3
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t))
      (compactCosineD4
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t))
      (anchoredPrimitive1
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius)
      (anchoredPrimitive2
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius)
      (anchoredPrimitive3
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius)
      (anchoredPrimitive4
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius)
      quarticSignedPoleCanonicalLocalRadius
      ((n : ℝ)/(t/16))
      +
    ∫ q in quarticSignedPoleCanonicalLocalRadius..((n : ℝ)/(t/16)),
      compactCosineD5
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t) q
        *
      anchoredPrimitive4
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius q := by
  rw [W.normalizedOuterPairedAbelAt_eq_literalSymmetric ht n hn]
  unfold QuarticFourSignedPolePair.normalizedOrdinateCosineD1
  exact
    compactCosineD1_fourfold_ibp_anchored
      (quarticFourSignedPoleCombinedProfile_continuous W.Rpos)
      (quarticFourSignedPoleCombinedProfile_compact W.Rpos)
      hA


/-!
## Quartic cap carrier for the physical fourth primitive

For physical half-widths s0 <= S define the cap

  w(y) = (max 0 (S - max s0 |y-t|))^4 / 24.

It is constant on the already-paid inner window |y-t| <= s0, quartic on the
annulus s0 <= |y-t| <= S, and zero outside the outer symmetric window.

The expected Fubini weld is

  physicalFourthPrimitive(S)
    =
  zetaWindowMinusMuPair (t-S) (t+S) w.

That equality is intentionally not asserted below yet; this section only
constructs the literal weighted-pair carrier and pays its elementary geometry.
-/

def quarticSymmetricCapWeight
    (t s0 S y : ℝ) : ℝ :=
  (max 0 (S - max s0 |y-t|))^4 / 24

theorem quarticSymmetricCapWeight_nonneg
    (t s0 S y : ℝ) :
    0 <= quarticSymmetricCapWeight t s0 S y := by
  unfold quarticSymmetricCapWeight
  positivity

theorem quarticSymmetricCapWeight_eq_inner
    {t s0 S y : ℝ}
    (hs0 : 0 <= s0)
    (hsS : s0 <= S)
    (hy : |y-t| <= s0) :
    quarticSymmetricCapWeight t s0 S y
      =
    (S-s0)^4 / 24 := by
  unfold quarticSymmetricCapWeight
  rw [max_eq_left hy]
  rw [max_eq_right]
  · rfl
  · linarith

theorem quarticSymmetricCapWeight_eq_annulus
    {t s0 S y : ℝ}
    (hs0y : s0 <= |y-t|)
    (hyS : |y-t| <= S) :
    quarticSymmetricCapWeight t s0 S y
      =
    (S-|y-t|)^4 / 24 := by
  unfold quarticSymmetricCapWeight
  rw [max_eq_right hs0y]
  rw [max_eq_right]
  · rfl
  · linarith

theorem quarticSymmetricCapWeight_eq_zero_of_outer
    {t s0 S y : ℝ}
    (hSy : S <= |y-t|) :
    quarticSymmetricCapWeight t s0 S y = 0 := by
  unfold quarticSymmetricCapWeight
  have hmax : S <= max s0 |y-t| :=
    hSy.trans (le_max_right _ _)
  rw [max_eq_left]
  · norm_num
  · linarith

theorem quarticSymmetricCapWeight_at_outer_right
    {t s0 S : ℝ}
    (hsS : s0 <= S) :
    quarticSymmetricCapWeight t s0 S (t+S) = 0 := by
  apply quarticSymmetricCapWeight_eq_zero_of_outer
  rw [show t+S-t = S by ring]
  exact le_abs_self S

theorem quarticSymmetricCapWeight_at_outer_left
    {t s0 S : ℝ}
    (hsS : s0 <= S) :
    quarticSymmetricCapWeight t s0 S (t-S) = 0 := by
  apply quarticSymmetricCapWeight_eq_zero_of_outer
  rw [show t-S-t = -S by ring, abs_neg]
  exact le_abs_self S

def QuarticFourSignedPolePair.physicalFourthCapPair
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (S : ℝ) : ℝ :=
  let s0 :=
    quarticSignedPoleCanonicalPhysicalHalfWidth t
  zetaWindowMinusMuPair
    (t-S) (t+S)
    (quarticSymmetricCapWeight t s0 S)

def QuarticFourSignedPolePair.physicalFourthCapWeight
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (S : ℝ) : ℝ -> ℝ :=
  quarticSymmetricCapWeight
    t quarticSignedPoleCanonicalPhysicalHalfWidth t S

theorem QuarticFourSignedPolePair.physicalFourthCapWeight_nonneg
    {t S y : ℝ}
    (W : QuarticFourSignedPolePair t) :
    0 <= W.physicalFourthCapWeight S y :=
  quarticSymmetricCapWeight_nonneg _ _ _ _


/-!
## Upper IBP boundary: rapid decay versus polynomial primitive growth

The upper Q-boundary does not need a sharp RvM estimate.  Any fixed polynomial
growth envelope for the four anchored primitives is enough because the
selected compact profile is C-infinity and its cosine derivative tower is
Schwartz-rapidly decaying.

We deliberately keep the lower eta0 boundary separate.
-/

def QuarticFourSignedPolePair.OuterPrimitivePolynomialEnvelope
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (B1 B2 B3 B4 : ℝ) : Prop :=
  ∀ Q : ℝ,
    max 1 quarticSignedPoleCanonicalLocalRadius <= Q ->
    |anchoredPrimitive1
      W.quarticScaleSymmetricWindowDiscrepancy
      quarticSignedPoleCanonicalLocalRadius Q|
      <= B1 * Q^2
    ∧
    |anchoredPrimitive2
      W.quarticScaleSymmetricWindowDiscrepancy
      quarticSignedPoleCanonicalLocalRadius Q|
      <= B2 * Q^3
    ∧
    |anchoredPrimitive3
      W.quarticScaleSymmetricWindowDiscrepancy
      quarticSignedPoleCanonicalLocalRadius Q|
      <= B3 * Q^4
    ∧
    |anchoredPrimitive4
      W.quarticScaleSymmetricWindowDiscrepancy
      quarticSignedPoleCanonicalLocalRadius Q|
      <= B4 * Q^5

theorem mul_abs_le_invSq_of_rapid_decay_and_poly
    {C P K B Q : ℝ}
    {m d : ℕ}
    (hQ : 1 <= Q)
    (hm : m = d + 2)
    (hK : 0 <= K)
    (hB : 0 <= B)
    (hC : |Q|^m * |C| <= K)
    (hP : |P| <= B * Q^d) :
    |C * P| <= K * B / Q^2 := by
  subst m
  have hQpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hQabs : |Q| = Q := abs_of_nonneg hQ.le
  rw [abs_mul,hQabs] at hC ⊢
  have hQpow : 0 < Q^(d+2) := pow_pos hQpos _
  have hC' : |C| <= K / Q^(d+2) := by
    rw [le_div_iff₀ hQpow]
    simpa [mul_comm] using hC
  calc
    |C| * |P|
      <= (K / Q^(d+2)) * (B * Q^d) := by
        exact mul_le_mul hC' hP (abs_nonneg _) (by positivity)
    _ = K * B / Q^2 := by
        field_simp [ne_of_gt hQpos]
        ring

theorem QuarticFourSignedPolePair.exists_upperIBPBoundary_invSq_bound
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    {B1 B2 B3 B4 : ℝ}
    (hB1 : 0 <= B1)
    (hB2 : 0 <= B2)
    (hB3 : 0 <= B3)
    (hB4 : 0 <= B4)
    (henv : W.OuterPrimitivePolynomialEnvelope B1 B2 B3 B4) :
    ∃ K : ℝ, 0 < K ∧
      ∀ Q : ℝ,
        max 1 quarticSignedPoleCanonicalLocalRadius <= Q ->
        |fourfoldIBPUpperBoundary
          W.normalizedOrdinateCosineD1
          (compactCosineD2
            (quarticFourSignedPoleCombinedProfile
              W.R W.muHalf W.muTwo t))
          (compactCosineD3
            (quarticFourSignedPoleCombinedProfile
              W.R W.muHalf W.muTwo t))
          (compactCosineD4
            (quarticFourSignedPoleCombinedProfile
              W.R W.muHalf W.muTwo t))
          (anchoredPrimitive1
            W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius)
          (anchoredPrimitive2
            W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius)
          (anchoredPrimitive3
            W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius)
          (anchoredPrimitive4
            W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius)
          Q|
        <= K / Q^2 := by
  let P :=
    quarticFourSignedPoleCombinedProfile
      W.R W.muHalf W.muTwo t
  have hPs : ContDiff ℝ (⊤ : ℕ∞) P := by
    dsimp [P]
    exact quarticFourSignedPoleCombinedProfile_contDiff_n W.Rpos ⊤
  have hPc : HasCompactSupport P := by
    dsimp [P]
    exact quarticFourSignedPoleCombinedProfile_compact W.Rpos
  obtain ⟨K1,hK1,hD1⟩ :=
    compactCosineD1_rapid_decay hPc hPs 4
  obtain ⟨K2,hK2,hD2⟩ :=
    compactCosineD2_rapid_decay hPc hPs 5
  obtain ⟨K3,hK3,hD3⟩ :=
    compactCosineD3_rapid_decay hPc hPs 6
  obtain ⟨K4,hK4,hD4⟩ :=
    compactCosineD4_rapid_decay hPc hPs 7
  let K := K1*B1 + K2*B2 + K3*B3 + K4*B4 + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K,hK,?_⟩
  intro Q hQ
  have hQ1 : 1 <= Q := (le_max_left 1 _).trans hQ
  obtain ⟨hP1,hP2,hP3,hP4⟩ := henv Q hQ
  have h1 :=
    mul_abs_le_invSq_of_rapid_decay_and_poly
      hQ1 rfl hK1.le hB1 (hD1 Q) hP1
  have h2 :=
    mul_abs_le_invSq_of_rapid_decay_and_poly
      hQ1 rfl hK2.le hB2 (hD2 Q) hP2
  have h3 :=
    mul_abs_le_invSq_of_rapid_decay_and_poly
      hQ1 rfl hK3.le hB3 (hD3 Q) hP3
  have h4 :=
    mul_abs_le_invSq_of_rapid_decay_and_poly
      hQ1 rfl hK4.le hB4 (hD4 Q) hP4
  unfold fourfoldIBPUpperBoundary
  have habs :=
    abs_add
      (W.normalizedOrdinateCosineD1 Q *
        anchoredPrimitive1 W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius Q
       -
       compactCosineD2 P Q *
        anchoredPrimitive2 W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius Q)
      (compactCosineD3 P Q *
        anchoredPrimitive3 W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius Q
       -
       compactCosineD4 P Q *
        anchoredPrimitive4 W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius Q)
  have hleft :=
    abs_sub
      (W.normalizedOrdinateCosineD1 Q *
        anchoredPrimitive1 W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius Q)
      (compactCosineD2 P Q *
        anchoredPrimitive2 W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius Q)
  have hright :=
    abs_sub
      (compactCosineD3 P Q *
        anchoredPrimitive3 W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius Q)
      (compactCosineD4 P Q *
        anchoredPrimitive4 W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius Q)
  dsimp [P] at h1 h2 h3 h4 ⊢
  have hsum :
      |W.normalizedOrdinateCosineD1 Q *
          anchoredPrimitive1 W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius Q
        -
        compactCosineD2
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t) Q *
          anchoredPrimitive2 W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius Q
        +
        (
          compactCosineD3
            (quarticFourSignedPoleCombinedProfile
              W.R W.muHalf W.muTwo t) Q *
            anchoredPrimitive3 W.quarticScaleSymmetricWindowDiscrepancy
              quarticSignedPoleCanonicalLocalRadius Q
          -
          compactCosineD4
            (quarticFourSignedPoleCombinedProfile
              W.R W.muHalf W.muTwo t) Q *
            anchoredPrimitive4 W.quarticScaleSymmetricWindowDiscrepancy
              quarticSignedPoleCanonicalLocalRadius Q
        )|
      <= (K1*B1 + K2*B2 + K3*B3 + K4*B4) / Q^2 := by
    calc
      _ <=
        |W.normalizedOrdinateCosineD1 Q *
          anchoredPrimitive1 W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius Q
        -
        compactCosineD2
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t) Q *
          anchoredPrimitive2 W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius Q|
        +
        |compactCosineD3
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t) Q *
          anchoredPrimitive3 W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius Q
        -
        compactCosineD4
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t) Q *
          anchoredPrimitive4 W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius Q| := habs
      _ <=
        (K1*B1 / Q^2 + K2*B2 / Q^2)
        + (K3*B3 / Q^2 + K4*B4 / Q^2) := by
          exact add_le_add
            (hleft.trans (add_le_add h1 h2))
            (hright.trans (add_le_add h3 h4))
      _ = (K1*B1 + K2*B2 + K3*B3 + K4*B4) / Q^2 := by ring
  exact hsum.trans <| by
    dsimp [K]
    have hQ2 : 0 < Q^2 := by positivity
    rw [div_le_div_iff₀ hQ2]
    nlinarith



/-!
## Anchoring correction on the original outer Abel source

The fourth physical primitive is anchored at the canonical local
radius. A donor giving a bounded *unanchored* fourth primitive
cannot be inserted into OuterFourthPrimitiveUniformBound without
its four endpoint jets. Retain the original finite-interval IBP
and its lower boundary exactly. The actual discrepancy remains
quarticScaleSymmetricWindowDiscrepancy, not a synthetic density.
-/

theorem QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_unanchored
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (n : ℕ)
    (hn : quarticSignedPoleCanonicalPhysicalHalfWidth t≤(n:ℝ))
    (P1 P2 P3 P4 : ℝ→ℝ)
    (h1 : AbsolutelyContinuousOnInterval P1 quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)))
    (h2 : AbsolutelyContinuousOnInterval P2 quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)))
    (h3 : AbsolutelyContinuousOnInterval P3 quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)))
    (h4 : AbsolutelyContinuousOnInterval P4 quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)))
    (hd1 : ∀ᵐ x : ℝ, x∈Set.uIcc quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)) →
      deriv P1 x=W.quarticScaleSymmetricWindowDiscrepancy x)
    (hd2 : ∀ᵐ x : ℝ, x∈Set.uIcc quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)) →
      deriv P2 x=P1 x)
    (hd3 : ∀ᵐ x : ℝ, x∈Set.uIcc quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)) →
      deriv P3 x=P2 x)
    (hd4 : ∀ᵐ x : ℝ, x∈Set.uIcc quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)) →
      deriv P4 x=P3 x) :
    W.normalizedOuterPairedAbelAt n =
      fourfoldIBPBoundary
        W.normalizedOrdinateCosineD1
        (compactCosineD2 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t))
        (compactCosineD3 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t))
        (compactCosineD4 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t))
        P1 P2 P3 P4 quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16)) +
      ∫ q in quarticSignedPoleCanonicalLocalRadius..((n:ℝ)/(t/16)),
        compactCosineD5 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q * P4 q := by
  rw [W.normalizedOuterPairedAbelAt_eq_literalSymmetric ht n hn]
  unfold QuarticFourSignedPolePair.normalizedOrdinateCosineD1
  exact compactCosineD1_fourfold_ibp_ac_ae
    (quarticFourSignedPoleCombinedProfile_continuous W.Rpos)
    (quarticFourSignedPoleCombinedProfile_compact W.Rpos)
    h1 h2 h3 h4 hd1 hd2 hd3 hd4

-- The explicit cubic gauge is the initial jet of an unanchored
-- primitive. These derivative identities are used in reanchoring;
-- neither boundedness nor a strict sign of the actual donor is assumed.
def outerPrimitiveJet1 (a c1 : ℝ) (q : ℝ) : ℝ := c1
def outerPrimitiveJet2 (a c1 c2 : ℝ) (q : ℝ) : ℝ := c2+c1*(q-a)
def outerPrimitiveJet3 (a c1 c2 c3 : ℝ) (q : ℝ) : ℝ :=
  c3+c2*(q-a)+c1*(q-a)^2/2
def outerPrimitiveJet4 (a c1 c2 c3 c4 : ℝ) (q : ℝ) : ℝ :=
  c4+c3*(q-a)+c2*(q-a)^2/2+c1*(q-a)^3/6

theorem outerPrimitiveJet_ladder (a c1 c2 c3 c4 q : ℝ) :
    HasDerivAt (outerPrimitiveJet1 a c1) 0 q ∧
    HasDerivAt (outerPrimitiveJet2 a c1 c2) (outerPrimitiveJet1 a c1 q) q ∧
    HasDerivAt (outerPrimitiveJet3 a c1 c2 c3) (outerPrimitiveJet2 a c1 c2 q) q ∧
    HasDerivAt (outerPrimitiveJet4 a c1 c2 c3 c4) (outerPrimitiveJet3 a c1 c2 c3 q) q := by
  unfold outerPrimitiveJet1 outerPrimitiveJet2 outerPrimitiveJet3 outerPrimitiveJet4
  refine ⟨hasDerivAt_const q c1,?_ ,?_ ,?_⟩
  · convert (hasDerivAt_const q c2).add
      (((hasDerivAt_id q).sub_const a).const_mul c1) using 1 <;> ring
  · have H := ((hasDerivAt_const q c3).add
      (((hasDerivAt_id q).sub_const a).const_mul c2)).add
      ((((hasDerivAt_id q).sub_const a).pow 2).const_mul c1 |>.div_const 2)
    convert H using 1 <;> ring
  · have H := (((hasDerivAt_const q c4).add
      (((hasDerivAt_id q).sub_const a).const_mul c3)).add
      ((((hasDerivAt_id q).sub_const a).pow 2).const_mul c2 |>.div_const 2)).add
      ((((hasDerivAt_id q).sub_const a).pow 3).const_mul c1 |>.div_const 6)
    convert H using 1 <;> ring

theorem outerPrimitiveJet_at_anchor (a c1 c2 c3 c4 : ℝ) :
    outerPrimitiveJet1 a c1 a=c1 ∧ outerPrimitiveJet2 a c1 c2 a=c2 ∧
    outerPrimitiveJet3 a c1 c2 c3 a=c3 ∧ outerPrimitiveJet4 a c1 c2 c3 c4 a=c4 := by
  simp [outerPrimitiveJet1,outerPrimitiveJet2,outerPrimitiveJet3,outerPrimitiveJet4]

-- Exact polynomial-gauge integral using the existing IBP compiler
-- on zero discrepancy. No new analytic receiver is introduced.
theorem outerPrimitiveJet_fourfold_correction {P : ℝ→ℝ}
    (hp : Continuous P) (hc : HasCompactSupport P)
    (a Q c1 c2 c3 c4 : ℝ) :
    (∫ q in a..Q,compactCosineD5 P q*outerPrimitiveJet4 a c1 c2 c3 c4 q) =
      -fourfoldIBPBoundary
        (compactCosineD1 P) (compactCosineD2 P) (compactCosineD3 P) (compactCosineD4 P)
        (outerPrimitiveJet1 a c1) (outerPrimitiveJet2 a c1 c2)
        (outerPrimitiveJet3 a c1 c2 c3) (outerPrimitiveJet4 a c1 c2 c3 c4) a Q := by
  have H := compactCosineD1_fourfold_ibp (P:=P) (A:=fun _ => (0:ℝ))
    (P1:=outerPrimitiveJet1 a c1) (P2:=outerPrimitiveJet2 a c1 c2)
    (P3:=outerPrimitiveJet3 a c1 c2 c3) (P4:=outerPrimitiveJet4 a c1 c2 c3 c4)
    hp hc (by simp : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume a Q)
    (by unfold outerPrimitiveJet1; fun_prop)
    (by unfold outerPrimitiveJet2; fun_prop)
    (by unfold outerPrimitiveJet3; fun_prop)
    (by unfold outerPrimitiveJet4; fun_prop)
    (fun q => (outerPrimitiveJet_ladder a c1 c2 c3 c4 q).1)
    (fun q => (outerPrimitiveJet_ladder a c1 c2 c3 c4 q).2.1)
    (fun q => (outerPrimitiveJet_ladder a c1 c2 c3 c4 q).2.2.1)
    (fun q => (outerPrimitiveJet_ladder a c1 c2 c3 c4 q).2.2.2)
  simp only [mul_zero,intervalIntegral.integral_zero] at H
  linarith

-- Even a bounded smooth primitive can acquire cubic growth after
-- anchoring. This exact endpoint witness is not a zeta discrepancy.
theorem outerPrimitive_bounded_donor_counterexample :
    |Real.sin (2*Real.pi)|≤1 ∧
      1 < |Real.sin (2*Real.pi)-outerPrimitiveJet4 0 (-1) 0 1 0 (2*Real.pi)| := by
  refine ⟨Real.abs_sin_le_one _,?_⟩
  rw [Real.sin_two_pi]
  unfold outerPrimitiveJet4
  have hp : 3<Real.pi := Real.pi_gt_three
  have h : 1 < (2*Real.pi)^3/6-2*Real.pi := by
    have H := mul_pos (show 0<2*Real.pi by positivity)
      (show 0<(2*Real.pi)^2/6-5 by nlinarith [sq_nonneg (Real.pi-3)])
    nlinarith
  have he : (0:ℝ)-(0+1*(2*Real.pi-0)+0*(2*Real.pi-0)^2/2+
      (-1)*(2*Real.pi-0)^3/6)=(2*Real.pi)^3/6-2*Real.pi := by ring
  rw [he,abs_of_pos (by linarith)]
  exact h

#print axioms QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_unanchored
#print axioms outerPrimitiveJet_ladder
#print axioms outerPrimitiveJet_at_anchor
#print axioms outerPrimitiveJet_fourfold_correction
#print axioms outerPrimitive_bounded_donor_counterexample



-- A finite actual-source bound that accepts an unanchored primitive.
-- The lower boundary is signed, so taking its absolute value here
-- would throw away the very information sought by G3.
theorem QuarticFourSignedPolePair.outerUnanchoredInterior_abs_le
    {t Q B : ℝ} (W : QuarticFourSignedPolePair t)
    (hQ : quarticSignedPoleCanonicalLocalRadius≤Q)
    (P4 : ℝ→ℝ)
    (h4 : AbsolutelyContinuousOnInterval P4 quarticSignedPoleCanonicalLocalRadius Q)
    (hB : ∀ q∈Set.uIcc quarticSignedPoleCanonicalLocalRadius Q, |P4 q|≤B) :
    |∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
        compactCosineD5 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q * P4 q|≤
      B*(∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
        |compactCosineD5 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q|) := by
  let P := quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t
  have hC := compactCosineD5_continuous
    (quarticFourSignedPoleCombinedProfile_continuous W.Rpos)
    (quarticFourSignedPoleCombinedProfile_compact W.Rpos)
  have hi : IntervalIntegrable (fun q => compactCosineD5 P q*P4 q)
      volume quarticSignedPoleCanonicalLocalRadius Q :=
    (hC.continuousOn.mul h4.continuousOn).intervalIntegrable
  have hm : IntervalIntegrable (fun q => B*|compactCosineD5 P q|)
      volume quarticSignedPoleCanonicalLocalRadius Q :=
    (hC.abs.intervalIntegrable _ _).const_mul B
  calc
    _ ≤ ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,|compactCosineD5 P q*P4 q| :=
      intervalIntegral.abs_integral_le_integral_abs hQ
    _ ≤ ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,B*|compactCosineD5 P q| := by
      apply intervalIntegral.integral_mono_on hQ hi.abs hm
      intro q hq
      rw [abs_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB q hq) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_const_mul

-- Exact signed best-local comparison, using the newly paid scalar
-- candidate. The actual outer residual still needs an independent
-- upper estimate at the original target.
theorem QuarticFourSignedPolePair.canonicalBestHighCut_iff_farAllowance
    {t : ℝ} (ht : 200≤t) (W : QuarticFourSignedPolePair t) (rho : Zeros) :
    (W.canonicalSignedHighResidual <
      2*W.combinedZeroHeightDefect rho-W.canonicalBestLocalBudget/2) ↔
    (W.canonicalLiteralFarPairSource <
      4*W.combinedZeroHeightDefect rho+
      (∫ tau : ℝ,W.signedOrdinateTest tau*Zeta23.mu tau)-W.canonicalBestLocalBudget) := by
  rw [W.canonicalSignedHighResidual_eq_literal_far_sub_mu ht]
  constructor <;> intro h <;> linarith

#print axioms QuarticFourSignedPolePair.outerUnanchoredInterior_abs_le
#print axioms QuarticFourSignedPolePair.canonicalBestHighCut_iff_farAllowance



/-!
## Actual physical two-ended primitive ladder

The donor is centeredZetaMuDiscrepancy, with its original half-open
Ncount and exact Gamma density, not an abstract S_n function. The
classical S_n normalization and asymptotic donor are separate; see
Fujii (2002), Thm 4, and Carneiro--Chirre--Milinovich (2019), sec 1.2.
-/

theorem centeredZetaMuDiscrepancy_fixed_base
    {b a x : ℝ} (ha : a≤b) (hx : a≤x) :
    centeredZetaMuDiscrepancy b x=
      zetaMuCumulativeDiscrepancy a x-zetaMuCumulativeDiscrepancy a b := by
  by_cases h : b≤x
  · rw [centeredZetaMuDiscrepancy_of_le h,
      zetaMuCumulativeDiscrepancy_add ha h]
    ring
  · exact (by
      rw [centeredZetaMuDiscrepancy_of_lt (lt_of_not_ge h),
        zetaMuCumulativeDiscrepancy_add hx (le_of_lt (lt_of_not_ge h))]
      ring)

theorem centeredZetaMuDiscrepancy_base_difference
    {b L R : ℝ} (hLR : L≤R) :
    centeredZetaMuDiscrepancy b R-centeredZetaMuDiscrepancy b L=
      zetaMuCumulativeDiscrepancy L R := by
  let a := min b L
  have hab : a≤b := min_le_left _ _
  have haL : a≤L := min_le_right _ _
  rw [centeredZetaMuDiscrepancy_fixed_base hab (haL.trans hLR),
    centeredZetaMuDiscrepancy_fixed_base hab haL,
    zetaMuCumulativeDiscrepancy_add haL hLR]
  ring

-- Local integrability on every finite interval, without a good-height
-- restriction, including windows crossing zero or the fixed base.
theorem centeredZetaMuDiscrepancy_intervalIntegrable_all (b A B : ℝ) :
    IntervalIntegrable (centeredZetaMuDiscrepancy b) volume A B := by
  wlog hAB : A≤B generalizing A B with hsym
  · exact (hsym B A (le_of_not_ge hAB)).symm
  let a := min b A
  have haA : a≤A := min_le_right _ _
  have hab : a≤b := min_le_left _ _
  have haB := haA.trans hAB
  have h1 := phi_mul_Ncount_intervalIntegrable haB
    (continuous_const.intervalIntegrable a B :
      IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a B)
  have h2 := phi_mul_zetaMuPrimitive_intervalIntegrable
    (continuous_const.intervalIntegrable a B :
      IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a B)
  have hD : IntervalIntegrable (zetaMuCumulativeDiscrepancy a) volume a B := by
    unfold zetaMuCumulativeDiscrepancy
    simpa only [one_mul] using h1.sub h2
  have hsub := hD.sub (continuous_const.intervalIntegrable a B :
    IntervalIntegrable (fun _ : ℝ => zetaMuCumulativeDiscrepancy a b) volume a B)
  have hm := hsub.mono_set (by
    rw [Set.uIoc_of_le hAB,Set.uIoc_of_le haB]
    intro x hx
    exact ⟨haA.trans_lt hx.1,hx.2⟩)
  refine hm.congr_ae ?_
  rw [Filter.EventuallyEq,MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with x hx
  rw [Set.uIoc_of_le hAB] at hx
  exact (centeredZetaMuDiscrepancy_fixed_base hab (haA.trans hx.1.le)).symm

def actualPhysicalDiscrepancyPrimitive (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => centeredZetaMuDiscrepancy b
  | k+1 => fun x => ∫ y in b..x, actualPhysicalDiscrepancyPrimitive b k y

theorem actualPhysicalDiscrepancyPrimitive_intervalIntegrable
    (b : ℝ) (k : ℕ) (A B : ℝ) :
    IntervalIntegrable (actualPhysicalDiscrepancyPrimitive b k) volume A B := by
  induction k generalizing A B with
  | zero => exact centeredZetaMuDiscrepancy_intervalIntegrable_all b A B
  | succ k ih =>
    change IntervalIntegrable (fun x => ∫ y in b..x, actualPhysicalDiscrepancyPrimitive b k y) volume A B
    exact (intervalIntegral.continuous_primitive (fun a c => by
      -- use the induction statement at arbitrary endpoints
      exact ih a c) b).intervalIntegrable A B

-- The complete two-ended lift, with alternating reflection sign.
-- Use natural k<=4 in the actual quartic consumer.
def actualPairedDiscrepancyPrimitive (b t : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  (t/16)^(4-k)*
    (actualPhysicalDiscrepancyPrimitive b k (t+(t/16)*q)-
      (-1:ℝ)^k*actualPhysicalDiscrepancyPrimitive b k (t-(t/16)*q))

theorem QuarticFourSignedPolePair.actualPairedDiscrepancyPrimitive_zero
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (b q : ℝ) (hq : 0≤q) :
    actualPairedDiscrepancyPrimitive b t 0 q=
      W.quarticScaleSymmetricWindowDiscrepancy q := by
  unfold actualPairedDiscrepancyPrimitive actualPhysicalDiscrepancyPrimitive
    QuarticFourSignedPolePair.quarticScaleSymmetricWindowDiscrepancy
  simp only [Nat.sub_zero,pow_zero,one_mul]
  rw [centeredZetaMuDiscrepancy_base_difference (by nlinarith)]

theorem actualPhysicalDiscrepancyPrimitive_step
    (b : ℝ) (k : ℕ) (L R : ℝ) :
    actualPhysicalDiscrepancyPrimitive b (k+1) R-
      actualPhysicalDiscrepancyPrimitive b (k+1) L=
      ∫ y in L..R, actualPhysicalDiscrepancyPrimitive b k y := by
  change (∫ y in b..R, actualPhysicalDiscrepancyPrimitive b k y)-
      (∫ y in b..L, actualPhysicalDiscrepancyPrimitive b k y)=_
  have H := intervalIntegral.integral_add_adjacent_intervals
    (actualPhysicalDiscrepancyPrimitive_intervalIntegrable b k b L)
    (actualPhysicalDiscrepancyPrimitive_intervalIntegrable b k L R)
  linarith

-- Integral transport (rather than pointwise derivatives of step
-- counts) pays the complete primitive recurrence, including negative
-- ordinates, arbitrary endpoints, and reflection.
theorem actualPairedDiscrepancyPrimitive_step {t : ℝ} (ht : 0<t)
    (b a Q : ℝ) (k : ℕ) (hk : k<4) :
    actualPairedDiscrepancyPrimitive b t (k+1) Q-
      actualPairedDiscrepancyPrimitive b t (k+1) a =
      ∫ q in a..Q, actualPairedDiscrepancyPrimitive b t k q := by
  let r : ℝ := t/16
  let F := actualPhysicalDiscrepancyPrimitive b k
  have hr : 0<r := by dsimp [r]; positivity
  have hp := intervalIntegral.smul_integral_comp_add_mul (f:=F) (a:=a) (b:=Q) r t
  have hm := intervalIntegral.smul_integral_comp_add_mul (f:=F) (a:=a) (b:=Q) (-r) t
  simp only [smul_eq_mul] at hp hm
  have hplus : r*(∫ q in a..Q,F (t+r*q))=
      ∫ y in (t+r*a)..(t+r*Q),F y := hp
  have hminus : (-r)*(∫ q in a..Q,F (t-r*q))=
      ∫ y in (t-r*a)..(t-r*Q),F y := by
    simpa only [neg_mul,sub_eq_add_neg] using hm
  have hFi (L R : ℝ) : IntervalIntegrable F volume L R :=
    actualPhysicalDiscrepancyPrimitive_intervalIntegrable b k L R
  have hAffine (c : ℝ) (hc : c≠0) :
      IntervalIntegrable (fun q => F (t+c*q)) volume a Q := by
    have H := ((hFi (t+c*a) (t+c*Q)).comp_add_left t).comp_mul_left (c:=c)
    have ha : (t+c*a-t)/c=a := by field_simp [hc] <;> ring
    have hQ : (t+c*Q-t)/c=Q := by field_simp [hc] <;> ring
    simpa only [ha,hQ] using H
  have hpi := hAffine r hr.ne'
  have hmi : IntervalIntegrable (fun q => F (t-r*q)) volume a Q := by
    simpa only [neg_mul,sub_eq_add_neg] using hAffine (-r) (neg_ne_zero.mpr hr.ne')
  unfold actualPairedDiscrepancyPrimitive
  change r^(4-(k+1))*(actualPhysicalDiscrepancyPrimitive b (k+1) (t+r*Q)-
    (-1:ℝ)^(k+1)*actualPhysicalDiscrepancyPrimitive b (k+1) (t-r*Q))-
    r^(4-(k+1))*(actualPhysicalDiscrepancyPrimitive b (k+1) (t+r*a)-
    (-1:ℝ)^(k+1)*actualPhysicalDiscrepancyPrimitive b (k+1) (t-r*a))=_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hpi (hmi.const_mul _),
    intervalIntegral.integral_const_mul]
  have H₁ := actualPhysicalDiscrepancyPrimitive_step b k (t+r*a) (t+r*Q)
  have H₂ := actualPhysicalDiscrepancyPrimitive_step b k (t-r*a) (t-r*Q)
  change _ = r^(4-k)*((∫ q in a..Q,F (t+r*q))-
    (-1:ℝ)^k*(∫ q in a..Q,F (t-r*q)))
  have he : 4-k=(4-(k+1))+1 := by omega
  rw [he,pow_succ r,pow_succ (-1:ℝ)]
  linear_combination r^(4-(k+1))*(H₁+(-1:ℝ)^k*H₂-hplus-(-1:ℝ)^k*hminus)

-- Direct actual-source finite bound for the existing normalized
-- symmetric discrepancy (both endpoints on the positive donor range).
theorem QuarticFourSignedPolePair.exists_pairedDiscrepancy_positiveWindow_cap :
    ∃ C : ℝ, 0≤C ∧
      ∀ {t q : ℝ}, (W : QuarticFourSignedPolePair t) →
        0<t → 0<q → 5≤t-(t/16)*q →
        |W.quarticScaleSymmetricWindowDiscrepancy q|≤
          2*C*(t/16)^4*Real.log (t+(t/16)*q+4) := by
  obtain ⟨C,hC,hD⟩ := exists_zetaMuWindowDiscrepancy_arbitrary_bound_at_five
  refine ⟨C,hC,?_⟩
  intro t q W ht hq hL
  have hr : 0<t/16 := by positivity
  have hLR : t-(t/16)*q<t+(t/16)*q := by nlinarith
  have hb := hD _ _ hL hLR
  have hl : Real.log (t-(t/16)*q+3)≤Real.log (t+(t/16)*q+4) :=
    Real.log_le_log (by linarith) (by linarith)
  unfold QuarticFourSignedPolePair.quarticScaleSymmetricWindowDiscrepancy
  rw [abs_mul,abs_of_nonneg (by positivity),zetaMuCumulativeDiscrepancy_endpoint]
  calc
    _≤(t/16)^4*(C*(Real.log (t-(t/16)*q+3)+Real.log (t+(t/16)*q+4))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _≤_ := by
      have H := mul_le_mul_of_nonneg_left (add_le_add_right hl _) (show 0≤(t/16)^4*C by positivity)
      nlinarith only [H]

#print axioms centeredZetaMuDiscrepancy_fixed_base
#print axioms centeredZetaMuDiscrepancy_base_difference
#print axioms centeredZetaMuDiscrepancy_intervalIntegrable_all
#print axioms actualPhysicalDiscrepancyPrimitive_intervalIntegrable
#print axioms QuarticFourSignedPolePair.actualPairedDiscrepancyPrimitive_zero
#print axioms actualPhysicalDiscrepancyPrimitive_step
#print axioms actualPairedDiscrepancyPrimitive_step
#print axioms QuarticFourSignedPolePair.exists_pairedDiscrepancy_positiveWindow_cap



theorem actualPairedDiscrepancyPrimitive_intervalIntegrable
    {t : ℝ} (ht : 0<t) (b : ℝ) (k : ℕ) (a Q : ℝ) :
    IntervalIntegrable (actualPairedDiscrepancyPrimitive b t k) volume a Q := by
  let r : ℝ := t/16
  let F := actualPhysicalDiscrepancyPrimitive b k
  have hr : 0<r := by dsimp [r]; positivity
  have hFi (L R : ℝ) : IntervalIntegrable F volume L R :=
    actualPhysicalDiscrepancyPrimitive_intervalIntegrable b k L R
  have hAffine (c : ℝ) (hc : c≠0) :
      IntervalIntegrable (fun q => F (t+c*q)) volume a Q := by
    have H := ((hFi (t+c*a) (t+c*Q)).comp_add_left t).comp_mul_left (c:=c)
    have ha : (t+c*a-t)/c=a := by field_simp [hc] <;> ring
    have hQ : (t+c*Q-t)/c=Q := by field_simp [hc] <;> ring
    simpa only [ha,hQ] using H
  have hpi := hAffine r hr.ne'
  have hmi : IntervalIntegrable (fun q => F (t-r*q)) volume a Q := by
    simpa only [neg_mul,sub_eq_add_neg] using hAffine (-r) (neg_ne_zero.mpr hr.ne')
  exact (hpi.sub (hmi.const_mul ((-1:ℝ)^k))).const_mul (r^(4-k))

theorem actualPairedDiscrepancyPrimitive_ac_ae
    {t : ℝ} (ht : 0<t) (b a Q : ℝ) (k : ℕ) (hk : k<4) :
    AbsolutelyContinuousOnInterval (actualPairedDiscrepancyPrimitive b t (k+1)) a Q ∧
      (∀ᵐ q : ℝ,q∈Set.uIcc a Q →
        deriv (actualPairedDiscrepancyPrimitive b t (k+1)) q=
          actualPairedDiscrepancyPrimitive b t k q) := by
  let F := actualPairedDiscrepancyPrimitive b t k
  let c := actualPairedDiscrepancyPrimitive b t (k+1) a
  have hi := actualPairedDiscrepancyPrimitive_intervalIntegrable ht b k a Q
  have ha : a∈Set.uIcc a Q := by simp [Set.mem_uIcc]
  have he : actualPairedDiscrepancyPrimitive b t (k+1)=
      fun q => c+∫ x in a..q,F x := by
    funext q
    dsimp [c,F]
    linarith [actualPairedDiscrepancyPrimitive_step ht b a q k hk]
  rw [he]
  constructor
  · have hc : ContDiff ℝ 1 (fun _ : ℝ => c) := contDiff_const
    exact hc.contDiffOn.absolutelyContinuousOnInterval.fun_add
      (hi.absolutelyContinuousOnInterval_intervalIntegral ha)
  · filter_upwards [hi.ae_hasDerivAt_integral] with q hq hmem
    exact ((hasDerivAt_const q c).add (hq hmem a ha)).deriv.trans (by simp)

-- The fixed-base primitive has a literal signed lower endpoint. Apply
-- the actual unanchored compiler directly, without a new donor premise.
def QuarticFourSignedPolePair.actualPairedOuterBoundary
    {t : ℝ} (W : QuarticFourSignedPolePair t) (b q : ℝ) : ℝ :=
  fourfoldIBPUpperBoundary
    W.normalizedOrdinateCosineD1
    (compactCosineD2 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t))
    (compactCosineD3 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t))
    (compactCosineD4 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t))
    (actualPairedDiscrepancyPrimitive b t 1) (actualPairedDiscrepancyPrimitive b t 2)
    (actualPairedDiscrepancyPrimitive b t 3) (actualPairedDiscrepancyPrimitive b t 4) q

theorem QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_actualPhysical
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (b : ℝ) (n : ℕ) (hn : quarticSignedPoleCanonicalPhysicalHalfWidth t≤(n:ℝ)) :
    W.normalizedOuterPairedAbelAt n=
      W.actualPairedOuterBoundary b ((n:ℝ)/(t/16))-
      W.actualPairedOuterBoundary b quarticSignedPoleCanonicalLocalRadius+
      ∫ q in quarticSignedPoleCanonicalLocalRadius..((n:ℝ)/(t/16)),
        compactCosineD5 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
          actualPairedDiscrepancyPrimitive b t 4 q := by
  let a := quarticSignedPoleCanonicalLocalRadius
  let Q := (n:ℝ)/(t/16)
  have ha : 0≤a := quarticSignedPoleCanonicalLocalRadius_pos.le
  have hQ : a≤Q := by
    dsimp [a,Q]
    rw [le_div_iff₀ (by positivity : 0<t/16)]
    simpa [quarticSignedPoleCanonicalPhysicalHalfWidth,mul_comm] using hn
  obtain ⟨h1,hd1⟩ := actualPairedDiscrepancyPrimitive_ac_ae ht b a Q 0 (by norm_num)
  obtain ⟨h2,hd2⟩ := actualPairedDiscrepancyPrimitive_ac_ae ht b a Q 1 (by norm_num)
  obtain ⟨h3,hd3⟩ := actualPairedDiscrepancyPrimitive_ac_ae ht b a Q 2 (by norm_num)
  obtain ⟨h4,hd4⟩ := actualPairedDiscrepancyPrimitive_ac_ae ht b a Q 3 (by norm_num)
  have hd1' : ∀ᵐ x : ℝ,x∈Set.uIcc a Q →
      deriv (actualPairedDiscrepancyPrimitive b t 1) x=
        W.quarticScaleSymmetricWindowDiscrepancy x := by
    filter_upwards [hd1] with x hx hmem
    have hxa : a≤x := (Set.uIcc_of_le hQ ▸ hmem).1
    exact (hx hmem).trans (W.actualPairedDiscrepancyPrimitive_zero ht b x (ha.trans hxa))
  rw [W.normalizedOuterPairedAbelAt_unanchored ht n hn
    (actualPairedDiscrepancyPrimitive b t 1) (actualPairedDiscrepancyPrimitive b t 2)
    (actualPairedDiscrepancyPrimitive b t 3) (actualPairedDiscrepancyPrimitive b t 4)
    h1 h2 h3 h4 hd1' hd2 hd3 hd4]
  rw [fourfoldIBPBoundary_eq_upper_sub_lower]
  rfl

-- Center-anchored physical primitives have zero initial jet at q=0,
-- but generally NOT at the canonical local radius.
theorem actualPhysicalDiscrepancyPrimitive_self (b : ℝ) (k : ℕ) :
    actualPhysicalDiscrepancyPrimitive b k b=0 := by
  cases k with
  | zero => exact centeredZetaMuDiscrepancy_self b
  | succ k => simp [actualPhysicalDiscrepancyPrimitive]

theorem actualPairedDiscrepancyPrimitive_center_zero (t : ℝ) (k : ℕ) :
    actualPairedDiscrepancyPrimitive t t k 0=0 := by
  simp [actualPairedDiscrepancyPrimitive,actualPhysicalDiscrepancyPrimitive_self]

-- Actual finite paired primitive estimate. Unlike a uniform fourth
-- primitive bound, this polynomial envelope follows from the existing
-- arbitrary-endpoint count. It is enough for finite convergence controls,
-- but not small enough to prove the strict target margin.
theorem actualPairedDiscrepancyPrimitive_le_poly
    {t M Q : ℝ} (ht : 0<t) (hM : 0≤M) (hQ : 0≤Q)
    (W : QuarticFourSignedPolePair t)
    (hA : ∀ q∈Set.Icc 0 Q, |W.quarticScaleSymmetricWindowDiscrepancy q|≤M) :
    ∀ k≤4,∀ q∈Set.Icc 0 Q,
      |actualPairedDiscrepancyPrimitive t t k q|≤M*q^k/(k.factorial:ℝ) := by
  intro k
  induction k with
  | zero =>
    intro hk q hq
    simpa only [W.actualPairedDiscrepancyPrimitive_zero ht t q hq.1,pow_zero,
      Nat.factorial_zero,Nat.cast_one,mul_one,div_one] using hA q hq
  | succ k ih =>
    intro hk q hq
    have hlt : k<4 := by omega
    have hi := actualPairedDiscrepancyPrimitive_intervalIntegrable ht t k 0 q
    have hp : IntervalIntegrable (fun v : ℝ => M*v^k/(k.factorial:ℝ)) volume 0 q :=
      (by fun_prop : Continuous (fun v : ℝ => M*v^k/(k.factorial:ℝ))).intervalIntegrable _ _
    rw [show actualPairedDiscrepancyPrimitive t t (k+1) q=
      ∫ v in 0..q,actualPairedDiscrepancyPrimitive t t k v by
        simpa only [actualPairedDiscrepancyPrimitive_center_zero,sub_zero] using
          actualPairedDiscrepancyPrimitive_step ht t 0 q k hlt]
    calc
      _≤∫ v in 0..q,|actualPairedDiscrepancyPrimitive t t k v| :=
        intervalIntegral.abs_integral_le_integral_abs hq.1
      _≤∫ v in 0..q,M*v^k/(k.factorial:ℝ) := by
        apply intervalIntegral.integral_mono_on hq.1 hi.abs hp
        intro v hv
        have hv' : v∈Set.Icc 0 q := Set.uIcc_of_le hq.1 ▸ hv
        exact ih (by omega) v ⟨hv'.1,hv'.2.trans hq.2⟩
      _=_ := by
        have H (v : ℝ) : HasDerivAt
            (fun x : ℝ => M*x^(k+1)/((k+1).factorial:ℝ))
            (M*v^k/(k.factorial:ℝ)) v := by
          have hfac : (0:ℝ)≠(k.factorial:ℝ) := by positivity
          have hkn : (0:ℝ)≠(k:ℝ)+1 := by positivity
          convert (((hasDerivAt_id v).pow (k+1)).const_mul M).div_const
            ((k+1).factorial:ℝ) using 1
          · simp [Nat.factorial_succ]
            field_simp [hfac,hkn] <;> ring
          · simp [Nat.factorial_succ]
            field_simp [hfac,hkn] <;> ring
        have H' := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun v _ => H v) hp
        simpa using H'

#print axioms actualPairedDiscrepancyPrimitive_intervalIntegrable
#print axioms actualPairedDiscrepancyPrimitive_ac_ae
#print axioms QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_actualPhysical
#print axioms actualPhysicalDiscrepancyPrimitive_self
#print axioms actualPairedDiscrepancyPrimitive_center_zero
#print axioms actualPairedDiscrepancyPrimitive_le_poly



-- Reflection parity collapses the physical fixed-base gauge to TWO
-- endpoint jets, not four independent coefficients. No RH premise.
def actualPairedPrimitiveGauge (b t : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  actualPairedDiscrepancyPrimitive b t k q-
    actualPairedDiscrepancyPrimitive t t k q

theorem actualPairedPrimitiveGauge_step
    {t : ℝ} (ht : 0<t) (b a Q : ℝ) (k : ℕ) (hk : k<4) :
    actualPairedPrimitiveGauge b t (k+1) Q-
      actualPairedPrimitiveGauge b t (k+1) a=
        ∫ q in a..Q,actualPairedPrimitiveGauge b t k q := by
  unfold actualPairedPrimitiveGauge
  rw [intervalIntegral.integral_sub
    (actualPairedDiscrepancyPrimitive_intervalIntegrable ht b k a Q)
    (actualPairedDiscrepancyPrimitive_intervalIntegrable ht t k a Q)]
  linarith [actualPairedDiscrepancyPrimitive_step ht b a Q k hk,
    actualPairedDiscrepancyPrimitive_step ht t a Q k hk]

theorem actualPairedPrimitiveGauge_even_zero (b t : ℝ) :
    actualPairedPrimitiveGauge b t 2 0=0 ∧
    actualPairedPrimitiveGauge b t 4 0=0 := by
  norm_num [actualPairedPrimitiveGauge,actualPairedDiscrepancyPrimitive]

theorem QuarticFourSignedPolePair.actualPairedPrimitiveGauge_zero
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t) (b q : ℝ)
    (hq : 0≤q) :
    actualPairedPrimitiveGauge b t 0 q=0 := by
  unfold actualPairedPrimitiveGauge
  rw [W.actualPairedDiscrepancyPrimitive_zero ht b q hq,
    W.actualPairedDiscrepancyPrimitive_zero ht t q hq,sub_self]

theorem QuarticFourSignedPolePair.actualPairedPrimitiveGauge_exact
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t) (b : ℝ) :
    let c1 := actualPairedPrimitiveGauge b t 1 0
    let c3 := actualPairedPrimitiveGauge b t 3 0
    ∀ q≥0,
      actualPairedPrimitiveGauge b t 1 q=c1 ∧
      actualPairedPrimitiveGauge b t 2 q=c1*q ∧
      actualPairedPrimitiveGauge b t 3 q=c3+c1*q^2/2 ∧
      actualPairedPrimitiveGauge b t 4 q=c3*q+c1*q^3/6 := by
  dsimp only
  let c1 := actualPairedPrimitiveGauge b t 1 0
  let c3 := actualPairedPrimitiveGauge b t 3 0
  have H0 (q : ℝ) (hq : 0≤q) := W.actualPairedPrimitiveGauge_zero ht b q hq
  have H1 (q : ℝ) (hq : 0≤q) : actualPairedPrimitiveGauge b t 1 q=c1 := by
    have h := actualPairedPrimitiveGauge_step ht b 0 q 0 (by norm_num)
    have e : (∫ v in (0:ℝ)..q,actualPairedPrimitiveGauge b t 0 v)=0 := by
      calc
        _ = ∫ v in (0:ℝ)..q,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro v hv
          exact H0 v (Set.uIcc_of_le hq ▸ hv).1
        _=0 := by simp
    rw [e] at h
    exact sub_eq_zero.mp h
  have H2 (q : ℝ) (hq : 0≤q) : actualPairedPrimitiveGauge b t 2 q=c1*q := by
    have h := actualPairedPrimitiveGauge_step ht b 0 q 1 (by norm_num)
    have e : (∫ v in (0:ℝ)..q,actualPairedPrimitiveGauge b t 1 v)=c1*q := by
      calc
        _ = ∫ v in (0:ℝ)..q,c1 := by
          apply intervalIntegral.integral_congr
          intro v hv
          exact H1 v (Set.uIcc_of_le hq ▸ hv).1
        _=_ := by simp [intervalIntegral.integral_const,mul_comm]
    rw [(actualPairedPrimitiveGauge_even_zero b t).1,e,sub_zero] at h
    exact h
  have H3 (q : ℝ) (hq : 0≤q) :
      actualPairedPrimitiveGauge b t 3 q=c3+c1*q^2/2 := by
    have h := actualPairedPrimitiveGauge_step ht b 0 q 2 (by norm_num)
    have e : (∫ v in (0:ℝ)..q,actualPairedPrimitiveGauge b t 2 v)=c1*q^2/2 := by
      calc
        _ = ∫ v in (0:ℝ)..q,c1*v := by
          apply intervalIntegral.integral_congr
          intro v hv
          exact H2 v (Set.uIcc_of_le hq ▸ hv).1
        _=_ := by
          have H (v : ℝ) : HasDerivAt (fun x : ℝ => c1*x^2/2) (c1*v) v := by
            convert (((hasDerivAt_id v).pow 2).const_mul c1).div_const 2 using 1 <;> ring
          have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun v _ => H v) ((by fun_prop : Continuous (fun v : ℝ => c1*v)).intervalIntegrable 0 q)
          simpa using hh
    rw [e] at h
    dsimp [c3]
    linarith
  have H4 (q : ℝ) (hq : 0≤q) :
      actualPairedPrimitiveGauge b t 4 q=c3*q+c1*q^3/6 := by
    have h := actualPairedPrimitiveGauge_step ht b 0 q 3 (by norm_num)
    have e : (∫ v in (0:ℝ)..q,actualPairedPrimitiveGauge b t 3 v)=c3*q+c1*q^3/6 := by
      calc
        _ = ∫ v in (0:ℝ)..q,c3+c1*v^2/2 := by
          apply intervalIntegral.integral_congr
          intro v hv
          exact H3 v (Set.uIcc_of_le hq ▸ hv).1
        _=_ := by
          have H (v : ℝ) : HasDerivAt (fun x : ℝ => c3*x+c1*x^3/6) (c3+c1*v^2/2) v := by
            convert ((hasDerivAt_id v).const_mul c3).add
              ((((hasDerivAt_id v).pow 3).const_mul c1).div_const 6) using 1 <;> ring
          have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun v _ => H v) ((by fun_prop : Continuous (fun v : ℝ => c3+c1*v^2/2)).intervalIntegrable 0 q)
          simpa using hh
    rw [(actualPairedPrimitiveGauge_even_zero b t).2,e,sub_zero] at h
    exact h
  intro q hq
  exact ⟨H1 q hq,H2 q hq,H3 q hq,H4 q hq⟩

-- Fixed positive left endpoint exposes precisely the classical S4
-- scale obstruction when the classical normalization is restored.
theorem actualPairedDiscrepancyPrimitive_four_fixed_left
    {t L b : ℝ} (ht : 0<t) :
    actualPairedDiscrepancyPrimitive b t 4 ((t-L)/(t/16)) =
      actualPhysicalDiscrepancyPrimitive b 4 (2*t-L)-
      actualPhysicalDiscrepancyPrimitive b 4 L := by
  have hr : t/16≠0 := by positivity
  unfold actualPairedDiscrepancyPrimitive
  norm_num
  rw [show t+t/16*((t-L)/(t/16))=2*t-L by field_simp [hr] <;> ring,
    show t-t/16*((t-L)/(t/16))=L by field_simp [hr] <;> ring]

-- Consume actual RvM on an arbitrary positive symmetric window. The
-- result is a growth bound, not a signed RH margin.
theorem QuarticFourSignedPolePair.exists_actualPairedPrimitive_positiveWindow_cap :
    ∃ C : ℝ,0≤C ∧
      ∀ {t Q : ℝ},(W : QuarticFourSignedPolePair t)→
        0<t→0≤Q→5≤t-(t/16)*Q→
        ∀ k≤4,∀ q∈Set.Icc 0 Q,
        |actualPairedDiscrepancyPrimitive t t k q|≤
          (2*C*(t/16)^4*Real.log (t+(t/16)*Q+4))*q^k/(k.factorial:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := QuarticFourSignedPolePair.exists_pairedDiscrepancy_positiveWindow_cap
  refine ⟨C,hC,?_⟩
  intro t Q W ht hQ hL
  have hr : 0<t/16 := by positivity
  have hlog0 : 0≤Real.log (t+(t/16)*Q+4) := Real.log_nonneg (by nlinarith)
  apply actualPairedDiscrepancyPrimitive_le_poly ht (by positivity) hQ W
  intro q hq
  by_cases hz : q=0
  · subst q
    rw [← W.actualPairedDiscrepancyPrimitive_zero ht t 0 (by norm_num),
      actualPairedDiscrepancyPrimitive_center_zero,abs_zero]
    positivity
  · have hqpos : 0<q := lt_of_le_of_ne hq.1 (Ne.symm hz)
    have hLq : 5≤t-(t/16)*q := by nlinarith [mul_le_mul_of_nonneg_left hq.2 hr.le]
    have hlog : Real.log (t+(t/16)*q+4)≤Real.log (t+(t/16)*Q+4) :=
      Real.log_le_log (by nlinarith [mul_nonneg hr.le hq.1]) (by nlinarith [mul_le_mul_of_nonneg_left hq.2 hr.le])
    exact (hbound W ht hqpos hLq).trans
      (mul_le_mul_of_nonneg_left hlog (by positivity))

#print axioms actualPairedPrimitiveGauge_step
#print axioms actualPairedPrimitiveGauge_even_zero
#print axioms QuarticFourSignedPolePair.actualPairedPrimitiveGauge_zero
#print axioms QuarticFourSignedPolePair.actualPairedPrimitiveGauge_exact
#print axioms actualPairedDiscrepancyPrimitive_four_fixed_left
#print axioms QuarticFourSignedPolePair.exists_actualPairedPrimitive_positiveWindow_cap



-- Extend the actual finite-window estimate across the negative-height
-- reflection seam, using the existing exact endpoint multiplicities.
theorem exists_centeredZetaMuDiscrepancy_fixedFive_log_bound :
    ∃ K : ℝ,0≤K ∧ ∀ x : ℝ,
      |centeredZetaMuDiscrepancy 5 x|≤K*(1+Real.log (|x|+4)) := by
  obtain ⟨C,hC,hD⟩ := exists_zetaMuWindowDiscrepancy_arbitrary_bound_at_five
  obtain ⟨A,hA,hN⟩ := exists_zetaZeroOrdinateMultiplicity_log_bound
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (-5:ℝ) 5)).exists_bound_of_continuousOn
    (zetaMuPrimitive_continuous (-5)).continuousOn
  let L := |zetaMuCumulativeDiscrepancy (-5) 5|
  let M : ℝ := (Zeta23.Ncount (-5) 5:ℝ)+|B|+L
  let K := M+L+C*Real.log 8+A*Real.log 7+C+A+1
  have hK : 0≤K := by
    dsimp [K,M,L]
    have h8 := Real.log_nonneg (by norm_num : (1:ℝ)≤8)
    have h7 := Real.log_nonneg (by norm_num : (1:ℝ)≤7)
    positivity
  refine ⟨K,hK,?_⟩
  intro x
  have hlog : 0≤Real.log (|x|+4) := Real.log_nonneg (by linarith [abs_nonneg x])
  have hcoeff : C+A≤K := by
    dsimp [K,M,L]
    have h8 := mul_nonneg hC (Real.log_nonneg (by norm_num : (1:ℝ)≤8))
    have h7 := mul_nonneg (by linarith : 0≤A) (Real.log_nonneg (by norm_num : (1:ℝ)≤7))
    linarith [Nat.cast_nonneg (Zeta23.Ncount (-5) 5),abs_nonneg B,
      abs_nonneg (zetaMuCumulativeDiscrepancy (-5) 5)]
  have hmul := mul_le_mul_of_nonneg_right hcoeff hlog
  by_cases hxpos : 5<x
  · rw [centeredZetaMuDiscrepancy_of_le hxpos.le,zetaMuCumulativeDiscrepancy_endpoint]
    have h := hD 5 x (by norm_num) hxpos
    norm_num at h
    rw [abs_of_pos (by linarith : 0<x)]
    have hconst : C*Real.log 8≤K := by
      dsimp [K,M,L]
      have h7 := mul_nonneg (by linarith : 0≤A) (Real.log_nonneg (by norm_num : (1:ℝ)≤7))
      linarith [Nat.cast_nonneg (Zeta23.Ncount (-5) 5),abs_nonneg B,
        abs_nonneg (zetaMuCumulativeDiscrepancy (-5) 5)]
    have hm := mul_le_mul_of_nonneg_right (show C≤K by linarith) (Real.log_nonneg (by linarith : 1≤x+4))
    linarith
  · by_cases hxneg : x< -5
    · rw [centeredZetaMuDiscrepancy_of_lt (by linarith : x<5),
        abs_neg,zetaMuCumulativeDiscrepancy_add hxneg.le (by norm_num : (-5:ℝ)≤5)]
      have h := abs_add (zetaMuCumulativeDiscrepancy x (-5)) (zetaMuCumulativeDiscrepancy (-5) 5)
      rw [zetaMuCumulativeDiscrepancy_endpoint,
        zetaMuWindowDiscrepancy_negativeSegment_reflected (t:=5) hxneg.le] at h
      have hpos := hD 5 (-x) (by norm_num) (by linarith)
      norm_num at hpos
      have hM5 := hN 5
      have hMx := hN x
      have hsub := abs_sub (zetaMuWindowDiscrepancy 5 (-x)+(zetaZeroOrdinateMultiplicity 5:ℝ))
        (zetaZeroOrdinateMultiplicity x:ℝ)
      have hadd := abs_add (zetaMuWindowDiscrepancy 5 (-x)) (zetaZeroOrdinateMultiplicity 5:ℝ)
      rw [abs_of_nonneg (by positivity : 0≤(zetaZeroOrdinateMultiplicity x:ℝ))] at hsub
      rw [abs_of_nonneg (by positivity : 0≤(zetaZeroOrdinateMultiplicity 5:ℝ))] at hadd
      rw [show |(5:ℝ)-1|+3=7 by norm_num] at hM5
      rw [abs_of_neg (by linarith : x-1<0),
        show -(x-1)+3= -x+4 by ring] at hMx
      rw [abs_of_neg (by linarith : x<0)]
      have hconst : L+C*Real.log 8+A*Real.log 7≤K := by
        dsimp [K,M,L]
        linarith [Nat.cast_nonneg (Zeta23.Ncount (-5) 5),abs_nonneg B,
          abs_nonneg (zetaMuCumulativeDiscrepancy (-5) 5)]
      rw [abs_of_neg (by linarith : x<0)] at hmul
      dsimp [L] at hconst
      linarith
    · have hx : x∈Set.Icc (-5:ℝ) 5 := ⟨le_of_not_gt hxneg,le_of_not_gt hxpos⟩
      rw [centeredZetaMuDiscrepancy_fixed_base (by norm_num : (-5:ℝ)≤5) hx.1]
      have hn := Zeta23.Ncount_add (a:= -5) (b:=x) (c:=5) hx.1 hx.2
      have hcnt : (Zeta23.Ncount (-5) x:ℝ)≤(Zeta23.Ncount (-5) 5:ℝ) := by
        exact_mod_cast (show Zeta23.Ncount (-5) x≤Zeta23.Ncount (-5) 5 by omega)
      have hB' : |zetaMuPrimitive (-5) x|≤|B| :=
        (by simpa only [Real.norm_eq_abs] using hB x hx).trans (le_abs_self B)
      have h1 := abs_sub (zetaMuCumulativeDiscrepancy (-5) x) (zetaMuCumulativeDiscrepancy (-5) 5)
      have h2 := abs_sub (Zeta23.Ncount (-5) x:ℝ) (zetaMuPrimitive (-5) x)
      rw [abs_of_nonneg (by positivity : 0≤(Zeta23.Ncount (-5) x:ℝ))] at h2
      have hM : |zetaMuCumulativeDiscrepancy (-5) x-zetaMuCumulativeDiscrepancy (-5) 5|≤M := by
        have he : zetaMuCumulativeDiscrepancy (-5) x=
            (Zeta23.Ncount (-5) x:ℝ)-zetaMuPrimitive (-5) x := rfl
        rw [he] at h1
        dsimp [M,L]
        linarith
      have hMK : M≤K := by
        dsimp [K]
        have h8 := mul_nonneg hC (Real.log_nonneg (by norm_num : (1:ℝ)≤8))
        have h7 := mul_nonneg (by linarith : 0≤A) (Real.log_nonneg (by norm_num : (1:ℝ)≤7))
        linarith [show 0≤L from abs_nonneg _]
      exact hM.trans (hMK.trans (by nlinarith [mul_nonneg hK hlog]))

-- Actual global log envelope, including the crossing of the origin.
theorem QuarticFourSignedPolePair.exists_pairedDiscrepancy_global_cap :
    ∃ K : ℝ,0≤K ∧
      ∀ {t q : ℝ},(W : QuarticFourSignedPolePair t)→0<t→0≤q→
        |W.quarticScaleSymmetricWindowDiscrepancy q|≤
          2*K*(t/16)^4*(1+Real.log (t+(t/16)*q+4)) := by
  obtain ⟨K,hK,hD⟩ := exists_centeredZetaMuDiscrepancy_fixedFive_log_bound
  refine ⟨K,hK,?_⟩
  intro t q W ht hq
  have hr : 0<t/16 := by positivity
  have hqr : 0≤(t/16)*q := mul_nonneg hr.le hq
  rw [← W.actualPairedDiscrepancyPrimitive_zero ht 5 q hq]
  unfold actualPairedDiscrepancyPrimitive actualPhysicalDiscrepancyPrimitive
  simp only [Nat.sub_zero,pow_zero,one_mul]
  rw [abs_mul,abs_of_nonneg (by positivity)]
  have hp := hD (t+(t/16)*q)
  have hm := hD (t-(t/16)*q)
  rw [abs_of_nonneg (by linarith : 0≤t+(t/16)*q)] at hp
  have hleft : |t-(t/16)*q|≤t+(t/16)*q := abs_le.mpr ⟨by linarith,by linarith⟩
  have hlog := Real.log_le_log (show 0<|t-(t/16)*q|+4 by positivity)
    (show |t-(t/16)*q|+4≤t+(t/16)*q+4 by linarith)
  have hm' := hm.trans (mul_le_mul_of_nonneg_left (add_le_add_left hlog 1) hK)
  calc
    _≤(t/16)^4*(|centeredZetaMuDiscrepancy 5 (t+(t/16)*q)|+
      |centeredZetaMuDiscrepancy 5 (t-(t/16)*q)|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _≤(t/16)^4*(K*(1+Real.log (t+(t/16)*q+4))+K*(1+Real.log (t+(t/16)*q+4))) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hm') (by positivity)
    _=_ := by ring

theorem QuarticFourSignedPolePair.exists_actualPairedPrimitive_global_cap :
    ∃ K : ℝ,0≤K ∧
      ∀ {t q : ℝ},(W : QuarticFourSignedPolePair t)→0<t→0≤q→
      ∀ k≤4,
        |actualPairedDiscrepancyPrimitive t t k q|≤
          (2*K*(t/16)^4*(1+Real.log (t+(t/16)*q+4)))*q^k/(k.factorial:ℝ) := by
  obtain ⟨K,hK,hD⟩ := QuarticFourSignedPolePair.exists_pairedDiscrepancy_global_cap
  refine ⟨K,hK,?_⟩
  intro t q W ht hq k hk
  have hr : 0<t/16 := by positivity
  have hlog : 0≤Real.log (t+(t/16)*q+4) := Real.log_nonneg (by nlinarith)
  have hM : 0≤2*K*(t/16)^4*(1+Real.log (t+(t/16)*q+4)) := by positivity
  apply actualPairedDiscrepancyPrimitive_le_poly ht hM hq W _ k hk q ⟨hq,le_rfl⟩
  intro v hv
  have hlogv := Real.log_le_log
    (show 0<t+(t/16)*v+4 by nlinarith [mul_nonneg hr.le hv.1])
    (show t+(t/16)*v+4≤t+(t/16)*q+4 by nlinarith [mul_le_mul_of_nonneg_left hv.2 hr.le])
  exact (hD W ht hv.1).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hlogv 1) (by positivity))

#print axioms exists_centeredZetaMuDiscrepancy_fixedFive_log_bound
#print axioms QuarticFourSignedPolePair.exists_pairedDiscrepancy_global_cap
#print axioms QuarticFourSignedPolePair.exists_actualPairedPrimitive_global_cap




theorem QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_eq_upperBoundary_add_fifthInterior
    {t : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (n : ℕ)
    (hn :
      quarticSignedPoleCanonicalPhysicalHalfWidth t
        <= (n : ℝ))
    (hA :
      IntervalIntegrable
        W.quarticScaleSymmetricWindowDiscrepancy
        volume
        quarticSignedPoleCanonicalLocalRadius
        ((n : ℝ)/(t/16))) :
    W.normalizedOuterPairedAbelAt n
      =
    fourfoldIBPUpperBoundary
      W.normalizedOrdinateCosineD1
      (compactCosineD2
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t))
      (compactCosineD3
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t))
      (compactCosineD4
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t))
      (anchoredPrimitive1
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius)
      (anchoredPrimitive2
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius)
      (anchoredPrimitive3
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius)
      (anchoredPrimitive4
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius)
      ((n : ℝ)/(t/16))
      +
    ∫ q in quarticSignedPoleCanonicalLocalRadius..((n : ℝ)/(t/16)),
      compactCosineD5
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t) q
        *
      anchoredPrimitive4
        W.quarticScaleSymmetricWindowDiscrepancy
        quarticSignedPoleCanonicalLocalRadius q := by
  rw [W.normalizedOuterPairedAbelAt_fourfold_ibp ht n hn hA]
  rw [fourfoldIBPBoundary_eq_upper_sub_lower]
  rw [fourfoldIBPLowerBoundary_anchored_eq_zero]
  ring


theorem QuarticFourSignedPolePair.tendsto_abs_upperIBPBoundary_zero
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    {B1 B2 B3 B4 : ℝ}
    (hB1 : 0 <= B1)
    (hB2 : 0 <= B2)
    (hB3 : 0 <= B3)
    (hB4 : 0 <= B4)
    (henv : W.OuterPrimitivePolynomialEnvelope B1 B2 B3 B4) :
    Tendsto
      (fun Q : ℝ =>
        |fourfoldIBPUpperBoundary
          W.normalizedOrdinateCosineD1
          (compactCosineD2
            (quarticFourSignedPoleCombinedProfile
              W.R W.muHalf W.muTwo t))
          (compactCosineD3
            (quarticFourSignedPoleCombinedProfile
              W.R W.muHalf W.muTwo t))
          (compactCosineD4
            (quarticFourSignedPoleCombinedProfile
              W.R W.muHalf W.muTwo t))
          (anchoredPrimitive1
            W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius)
          (anchoredPrimitive2
            W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius)
          (anchoredPrimitive3
            W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius)
          (anchoredPrimitive4
            W.quarticScaleSymmetricWindowDiscrepancy
            quarticSignedPoleCanonicalLocalRadius)
          Q|)
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ :=
    W.exists_upperIBPBoundary_invSq_bound
      hB1 hB2 hB3 hB4 henv
  have hinv :
      Tendsto (fun Q : ℝ => Q⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hsq :
      Tendsto (fun Q : ℝ => (Q⁻¹)^2) atTop (𝓝 0) :=
    hinv.pow 2
  have hg :
      Tendsto (fun Q : ℝ => K / Q^2) atTop (𝓝 0) := by
    have hm := tendsto_const_nhds.mul hsq
    simpa [div_eq_mul_inv, inv_pow] using hm
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun Q => abs_nonneg _
  · filter_upwards [
      eventually_ge_atTop
        (max 1 quarticSignedPoleCanonicalLocalRadius)
    ] with Q hQ
    exact hbound Q hQ
  · exact hg


/-!
## Scalar norm contract for the fifth-derivative interior

After fourfold IBP the only vertical interior is

  integral C_W^(5)(q) * P4_W(q) dq.

We expose the two scalar envelopes needed to bound it:

* B4 bounds the anchored fourth discrepancy primitive;
* K5 bounds the finite outer L1 mass of the fifth cosine derivative.

The resulting product B4*K5 is the complete kernel-side cost.
-/

def QuarticFourSignedPolePair.OuterAnchoredFourthPrimitiveUniformBound
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (B4 : ℝ) : Prop :=
  ∀ q : ℝ,
    quarticSignedPoleCanonicalLocalRadius <= q ->
    |anchoredPrimitive4
      W.quarticScaleSymmetricWindowDiscrepancy
      quarticSignedPoleCanonicalLocalRadius q|
      <= B4

def QuarticFourSignedPolePair.FifthDerivativeOuterL1Envelope
    {t : ℝ}
    (W : QuarticFourSignedPolePair t)
    (K5 : ℝ) : Prop :=
  ∀ Q : ℝ,
    quarticSignedPoleCanonicalLocalRadius <= Q ->
    (∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
      |compactCosineD5
        (quarticFourSignedPoleCombinedProfile
          W.R W.muHalf W.muTwo t) q|)
      <= K5

theorem QuarticFourSignedPolePair.fifthInterior_abs_le_B4_mul_intervalL1
    {t B4 Q : ℝ}
    (W : QuarticFourSignedPolePair t)
    (hQ : quarticSignedPoleCanonicalLocalRadius <= Q)
    (hB4nonneg : 0 <= B4)
    (hB4 : W.OuterAnchoredFourthPrimitiveUniformBound B4) :
    |
      ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
        compactCosineD5
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t) q
          *
        anchoredPrimitive4
          W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius q
    |
      <=
    B4 *
      (∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
        |compactCosineD5
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t) q|) := by
  let P : ℝ -> ℝ :=
    quarticFourSignedPoleCombinedProfile
      W.R W.muHalf W.muTwo t
  let A : ℝ -> ℝ :=
    W.quarticScaleSymmetricWindowDiscrepancy
  let P4 : ℝ -> ℝ :=
    anchoredPrimitive4 A quarticSignedPoleCanonicalLocalRadius
  have hPcont : Continuous P :=
    quarticFourSignedPoleCombinedProfile_continuous W.Rpos
  have hPc : HasCompactSupport P :=
    quarticFourSignedPoleCombinedProfile_compact W.Rpos
  have hC5cont : Continuous (compactCosineD5 P) :=
    compactCosineD5_continuous hPcont hPc
  have hAint :
      IntervalIntegrable A volume
        quarticSignedPoleCanonicalLocalRadius Q :=
    W.quarticScaleSymmetricWindowDiscrepancy_intervalIntegrable
      hQ
  obtain ⟨_h1ac,_h2ac,_h3ac,hP4ac⟩ :=
    anchoredPrimitive_ladder_ac hAint
  have hP4cont :
      ContinuousOn P4
        (Set.uIcc quarticSignedPoleCanonicalLocalRadius Q) :=
    hP4ac.continuousOn
  have hprodI :
      IntervalIntegrable
        (fun q => compactCosineD5 P q * P4 q)
        volume quarticSignedPoleCanonicalLocalRadius Q :=
    (hC5cont.continuousOn.mul hP4cont).intervalIntegrable
  have hC5absI :
      IntervalIntegrable
        (fun q => |compactCosineD5 P q|)
        volume quarticSignedPoleCanonicalLocalRadius Q :=
    hC5cont.abs.intervalIntegrable _ _
  have hmajorI :
      IntervalIntegrable
        (fun q => B4 * |compactCosineD5 P q|)
        volume quarticSignedPoleCanonicalLocalRadius Q :=
    hC5absI.const_mul B4
  calc
    |
      ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
        compactCosineD5 P q * P4 q
    |
      <=
    ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
      |compactCosineD5 P q * P4 q| :=
        intervalIntegral.abs_integral_le_integral_abs hQ
    _ <=
    ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
      B4 * |compactCosineD5 P q| := by
        apply intervalIntegral.integral_mono_on
          hQ hprodI.abs hmajorI
        intro q hq
        rw [abs_mul]
        have hprim : |P4 q| <= B4 := by
          apply hB4 q
          exact (Set.uIcc_of_le hQ ▸ hq).1
        exact mul_le_mul_of_nonneg_left
          hprim (abs_nonneg _)
    _ =
    B4 *
      (∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
        |compactCosineD5 P q|) := by
        rw [intervalIntegral.integral_const_mul]

theorem QuarticFourSignedPolePair.fifthInterior_abs_le_B4_mul_K5
    {t B4 K5 Q : ℝ}
    (W : QuarticFourSignedPolePair t)
    (hQ : quarticSignedPoleCanonicalLocalRadius <= Q)
    (hB4nonneg : 0 <= B4)
    (hK5nonneg : 0 <= K5)
    (hB4 : W.OuterAnchoredFourthPrimitiveUniformBound B4)
    (hK5 : W.FifthDerivativeOuterL1Envelope K5) :
    |
      ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
        compactCosineD5
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t) q
          *
        anchoredPrimitive4
          W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius q
    |
      <= B4 * K5 := by
  have hinner :=
    W.fifthInterior_abs_le_B4_mul_intervalL1
      hQ hB4nonneg hB4
  have hmass := hK5 Q hQ
  exact hinner.trans
    (mul_le_mul_of_nonneg_left hmass hB4nonneg)

theorem QuarticFourSignedPolePair.normalizedOuterPairedAbelAt_abs_le_boundary_add_B4K5
    {t B4 K5 : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hB4nonneg : 0 <= B4)
    (hK5nonneg : 0 <= K5)
    (hB4 : W.OuterAnchoredFourthPrimitiveUniformBound B4)
    (hK5 : W.FifthDerivativeOuterL1Envelope K5)
    (n : ℕ)
    (hn :
      quarticSignedPoleCanonicalPhysicalHalfWidth t <= (n : ℝ))
    (hA :
      IntervalIntegrable
        W.quarticScaleSymmetricWindowDiscrepancy
        volume
        quarticSignedPoleCanonicalLocalRadius
        ((n : ℝ)/(t/16))) :
    |W.normalizedOuterPairedAbelAt n|
      <=
    |
      fourfoldIBPUpperBoundary
        W.normalizedOrdinateCosineD1
        (compactCosineD2
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t))
        (compactCosineD3
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t))
        (compactCosineD4
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t))
        (anchoredPrimitive1
          W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius)
        (anchoredPrimitive2
          W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius)
        (anchoredPrimitive3
          W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius)
        (anchoredPrimitive4
          W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius)
        ((n : ℝ)/(t/16))
    |
      + B4*K5 := by
  rw [W.normalizedOuterPairedAbelAt_eq_upperBoundary_add_fifthInterior
    ht n hn hA]
  have hQ :
      quarticSignedPoleCanonicalLocalRadius
        <= (n : ℝ)/(t/16) := by
    rw [le_div_iff₀ (by positivity : 0 < t/16)]
    exact hn
  have hinter :=
    W.fifthInterior_abs_le_B4_mul_K5
      hQ hB4nonneg hK5nonneg hB4 hK5
  exact (abs_add _ _).trans (add_le_add_left hinter _)


def QuarticFourSignedPolePair.fifthDerivativeGlobalL1Mass
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) : ℝ :=
  ∫ q : ℝ,
    |compactCosineD5
      (quarticFourSignedPoleCombinedProfile
        W.R W.muHalf W.muTwo t) q|

theorem QuarticFourSignedPolePair.fifthDerivativeGlobalL1Mass_nonneg
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) :
    0 <= W.fifthDerivativeGlobalL1Mass := by
  unfold QuarticFourSignedPolePair.fifthDerivativeGlobalL1Mass
  positivity

theorem QuarticFourSignedPolePair.fifthDerivativeOuterL1Envelope_global
    {t : ℝ}
    (W : QuarticFourSignedPolePair t) :
    W.FifthDerivativeOuterL1Envelope
      W.fifthDerivativeGlobalL1Mass := by
  intro Q hQ
  let P : ℝ -> ℝ :=
    quarticFourSignedPoleCombinedProfile
      W.R W.muHalf W.muTwo t
  have hP2 :
      ContDiff ℝ 2 P :=
    quarticFourSignedPoleCombinedProfile_contDiff_two W.Rpos
  have hPc : HasCompactSupport P :=
    quarticFourSignedPoleCombinedProfile_compact W.Rpos
  have hC5 : Integrable (compactCosineD5 P) :=
    compactCosineD5_integrable hP2 hPc
  have hC5abs : Integrable (fun q : ℝ => |compactCosineD5 P q|) :=
    hC5.abs
  unfold QuarticFourSignedPolePair.fifthDerivativeGlobalL1Mass
  dsimp [P] at hC5abs ⊢
  rw [intervalIntegral.integral_of_le hQ]
  apply setIntegral_mono_set
  · exact hC5abs.integrableOn
  · filter_upwards with q
    exact abs_nonneg _
  · exact Filter.Eventually.of_forall fun q hq =>
      Set.mem_univ q

theorem QuarticFourSignedPolePair.fifthInterior_abs_le_primitive_mul_globalL1
    {t B4 Q : ℝ}
    (W : QuarticFourSignedPolePair t)
    (hQ : quarticSignedPoleCanonicalLocalRadius <= Q)
    (hB4nonneg : 0 <= B4)
    (hB4 : W.OuterAnchoredFourthPrimitiveUniformBound B4) :
    |
      ∫ q in quarticSignedPoleCanonicalLocalRadius..Q,
        compactCosineD5
          (quarticFourSignedPoleCombinedProfile
            W.R W.muHalf W.muTwo t) q
          *
        anchoredPrimitive4
          W.quarticScaleSymmetricWindowDiscrepancy
          quarticSignedPoleCanonicalLocalRadius q
    |
      <= B4 * W.fifthDerivativeGlobalL1Mass := by
  exact
    W.fifthInterior_abs_le_B4_mul_K5
      hQ hB4nonneg
      W.fifthDerivativeGlobalL1Mass_nonneg
      hB4
      W.fifthDerivativeOuterL1Envelope_global


theorem QuarticFourSignedPolePair.exists_normalizedOuterPairedAbel_invSq_add_fourthPrimitive_bound
    {t BP B1 B2 B3 B4 : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hBP : 0 <= BP)
    (hB1 : 0 <= B1)
    (hB2 : 0 <= B2)
    (hB3 : 0 <= B3)
    (hB4 : 0 <= B4)
    (hprim : W.OuterAnchoredFourthPrimitiveUniformBound BP)
    (henv : W.OuterPrimitivePolynomialEnvelope B1 B2 B3 B4) :
    ∃ Kboundary : ℝ, 0 < Kboundary ∧
      ∀ n : ℕ,
        quarticSignedPoleCanonicalPhysicalHalfWidth t <= (n : ℝ) ->
        max 1 quarticSignedPoleCanonicalLocalRadius
          <= (n : ℝ)/(t/16) ->
        |W.normalizedOuterPairedAbelAt n|
          <=
        Kboundary / (((n : ℝ)/(t/16))^2)
          + BP * W.fifthDerivativeGlobalL1Mass := by
  obtain ⟨Kboundary,hKboundary,hboundary⟩ :=
    W.exists_upperIBPBoundary_invSq_bound
      hB1 hB2 hB3 hB4 henv
  refine ⟨Kboundary,hKboundary,?_⟩
  intro n hn hQlarge
  have hQ :
      quarticSignedPoleCanonicalLocalRadius
        <= (n : ℝ)/(t/16) :=
    (le_max_right 1 quarticSignedPoleCanonicalLocalRadius).trans hQlarge
  have hA :
      IntervalIntegrable
        W.quarticScaleSymmetricWindowDiscrepancy
        volume
        quarticSignedPoleCanonicalLocalRadius
        ((n : ℝ)/(t/16)) :=
    W.quarticScaleSymmetricWindowDiscrepancy_intervalIntegrable hQ
  have hraw :=
    W.normalizedOuterPairedAbelAt_abs_le_boundary_add_B4K5
      ht hBP
      W.fifthDerivativeGlobalL1Mass_nonneg
      hprim
      W.fifthDerivativeOuterL1Envelope_global
      n hn hA
  have hbd :=
    hboundary ((n : ℝ)/(t/16)) hQlarge
  exact hraw.trans (add_le_add_right hbd _)


/-!
## Weld anchored P4 to the literal physical quartic-cap primitive

The generic anchored/Cesaro identity now closes the last same-object gap in
the fourfold route.
-/

theorem QuarticFourSignedPolePair.anchoredFourth_eq_normalizedFourthPrimitive
    {t Q : ℝ}
    (W : QuarticFourSignedPolePair t)
    (hQ : quarticSignedPoleCanonicalLocalRadius <= Q) :
    anchoredPrimitive4
      W.quarticScaleSymmetricWindowDiscrepancy
      quarticSignedPoleCanonicalLocalRadius Q
      =
    W.outerSymmetricDiscrepancyFourthPrimitive Q := by
  have hA :
      IntervalIntegrable
        W.quarticScaleSymmetricWindowDiscrepancy
        volume
        quarticSignedPoleCanonicalLocalRadius Q :=
    W.quarticScaleSymmetricWindowDiscrepancy_intervalIntegrable hQ
  rw [anchoredPrimitive4_eq_cubic_cesaro hQ hA]
  rfl

theorem QuarticFourSignedPolePair.anchoredFourth_eq_physicalFourthPrimitive
    {t Q : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hQ : quarticSignedPoleCanonicalLocalRadius <= Q) :
    anchoredPrimitive4
      W.quarticScaleSymmetricWindowDiscrepancy
      quarticSignedPoleCanonicalLocalRadius Q
      =
    W.outerSymmetricDiscrepancyFourthPhysicalPrimitive Q := by
  rw [W.anchoredFourth_eq_normalizedFourthPrimitive hQ]
  exact W.outerSymmetricDiscrepancyFourthPrimitive_eq_physical ht

theorem QuarticFourSignedPolePair.outerFourthPrimitiveUniformBound_to_anchored
    {t B4 : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hB4 : W.OuterFourthPrimitiveUniformBound B4) :
    W.OuterAnchoredFourthPrimitiveUniformBound B4 := by
  intro Q hQ
  rw [W.anchoredFourth_eq_physicalFourthPrimitive ht hQ]
  exact hB4 Q hQ

theorem QuarticFourSignedPolePair.exists_normalizedOuterPairedAbel_invSq_add_physicalFourthPrimitive_bound
    {t BP B1 B2 B3 B4 : ℝ}
    (ht : 0 < t)
    (W : QuarticFourSignedPolePair t)
    (hBP : 0 <= BP)
    (hB1 : 0 <= B1)
    (hB2 : 0 <= B2)
    (hB3 : 0 <= B3)
    (hB4 : 0 <= B4)
    (hprim : W.OuterFourthPrimitiveUniformBound BP)
    (henv : W.OuterPrimitivePolynomialEnvelope B1 B2 B3 B4) :
    ∃ Kboundary : ℝ, 0 < Kboundary ∧
      ∀ n : ℕ,
        quarticSignedPoleCanonicalPhysicalHalfWidth t <= (n : ℝ) ->
        max 1 quarticSignedPoleCanonicalLocalRadius
          <= (n : ℝ)/(t/16) ->
        |W.normalizedOuterPairedAbelAt n|
          <=
        Kboundary / (((n : ℝ)/(t/16))^2)
          + BP * W.fifthDerivativeGlobalL1Mass := by
  exact
    W.exists_normalizedOuterPairedAbel_invSq_add_fourthPrimitive_bound
      ht hBP hB1 hB2 hB3 hB4
      (W.outerFourthPrimitiveUniformBound_to_anchored ht hprim)
      henv


/-!
## Sharpened local debt and exact reverse far allowance

Use the original canonical exhaustion and signed fourth/sixth data. The
post-sixth budget improvement is a real nonnegative saving, not an
independent proof of the strict global signed inequality.
-/

def QuarticFourSignedPolePair.canonicalG1EighthCap
    {t : ℝ} (W : QuarticFourSignedPolePair t) : ℝ :=
  let eta := quarticSignedPoleCanonicalLocalRadius
  let r := quarticSignedPoleLocalHalfWidth t eta
  (((Real.pi+1)^2 * W.fourthLipschitz) *
      quarticSignedPoleLocalEighthPhysicalEnvelope t eta / (t/16)^10) *
    (zetaZeroConfig.N (t-r-1) (t+r) : ℝ)

theorem QuarticFourSignedPolePair.canonicalG1EighthCap_nonneg
    {t : ℝ} (ht : 0 < t) (W : QuarticFourSignedPolePair t) :
    0 <= W.canonicalG1EighthCap := by
  have hK : 0 <= W.fourthLipschitz :=
    W.signedProfileAbsMomentSix_nonneg.trans W.signedProfileAbsMomentSix_le_fourthLipschitz
  have henv := quarticSignedPoleLocalEighthPhysicalEnvelope_nonneg
    ht.le quarticSignedPoleCanonicalLocalRadius_pos.le
  unfold QuarticFourSignedPolePair.canonicalG1EighthCap
  dsimp
  positivity

theorem QuarticFourSignedPolePair.canonicalScaledLocalBudget_le_old_sub_saving
    {t EV : ℝ} (ht : 200 <= t) (W : QuarticFourSignedPolePair t)
    (hM6lo : -(3/20 : ℝ) * Real.pi^6 <= W.signedProfileMomentSix)
    (hM6neg : W.signedProfileMomentSix < 0)
    (hV : |quarticSignedPoleRvMVerticalFourthDiscrepancy t
      (quarticSignedPoleLocalHalfWidth t quarticSignedPoleCanonicalLocalRadius)| <= EV)
    (k : ℝ) (hk : 0 <= k) :
    W.canonicalScaledLocalBudget k <=
      W.postSixthTerminalLocalM6Budget EV - (1-k)*W.canonicalG1EighthCap := by
  let n := quarticSignedPoleCanonicalLocalExhaustionIndex t
  have ht0 : 0 < t := by linarith
  have hn := quarticSignedPoleCanonicalLocalExhaustionIndex_spec t
  have hphase := W.literalLocalFourthPhaseMomentAt_ge_corrected_scalar ht n hn hV
  have hcoef : 0 <= W.targetStrength / (6 * (t/16)^6) := by positivity
  have hlead := mul_le_mul_of_nonneg_left hphase hcoef
  have hM6abs : |W.signedProfileMomentSix| <= (3/20 : ℝ)*Real.pi^6 := by
    rw [abs_of_neg hM6neg]
    nlinarith
  have hsix := W.literalLocalSignedSixthHarmonicAt_le_cap_expandedWindowN
    ht0 quarticSignedPoleCanonicalLocalRadius_pos.le
    (by positivity : 0 <= (3/20 : ℝ)*Real.pi^6) hM6abs n
  have heighth := W.literalLocalEighthDebtAt_le_G1_expandedWindowN
    ht0 quarticSignedPoleCanonicalLocalRadius_pos.le n
  have hscaled := mul_le_mul_of_nonneg_left heighth hk
  unfold QuarticFourSignedPolePair.canonicalScaledLocalBudget
    QuarticFourSignedPolePair.literalScaledLocalBudgetAt
    QuarticFourSignedPolePair.postSixthTerminalLocalM6Budget
    QuarticFourSignedPolePair.canonicalG1EighthCap
  dsimp [n] at hlead hsix hscaled ⊢
  nlinarith

def QuarticFourSignedPolePair.canonicalScaledLocalSlack
    {t : ℝ} (W : QuarticFourSignedPolePair t) (k : ℝ) : ℝ :=
  W.canonicalScaledLocalBudget k - W.canonicalLiteralLocalExact

theorem QuarticFourSignedPolePair.canonicalTightLocalSlack_nonneg
    {t : ℝ} (ht : 200 <= t) (W : QuarticFourSignedPolePair t) :
    0 <= W.canonicalScaledLocalSlack (375/448) := by
  unfold QuarticFourSignedPolePair.canonicalScaledLocalSlack
  linarith [W.canonicalLiteralLocalExact_le_tightBudget ht]

theorem QuarticFourSignedPolePair.canonicalScaledHighCut_iff_completed
    {t : ℝ} (ht : 200 <= t) (W : QuarticFourSignedPolePair t)
    (rho : Zeros) (k : ℝ) :
    (W.canonicalSignedHighResidual <
      2*W.combinedZeroHeightDefect rho - W.canonicalScaledLocalBudget k/2)
    ↔
    (W.completedSignedResidual + W.canonicalScaledLocalSlack k/2 <
      2*W.combinedZeroHeightDefect rho) := by
  rw [W.canonicalSignedHighResidual_eq_completed_sub_localHalf (by linarith : 0 < t)]
  unfold QuarticFourSignedPolePair.canonicalScaledLocalSlack
  constructor <;> intro h <;> linarith

theorem QuarticFourSignedPolePair.canonicalScaledHighCut_iff_farAllowance
    {t : ℝ} (ht : 200 <= t) (W : QuarticFourSignedPolePair t)
    (rho : Zeros) (k : ℝ) :
    (W.canonicalSignedHighResidual <
      2*W.combinedZeroHeightDefect rho - W.canonicalScaledLocalBudget k/2)
    ↔
    (W.canonicalLiteralFarPairSource <
      4*W.combinedZeroHeightDefect rho +
        (∫ tau : ℝ, W.signedOrdinateTest tau * Zeta23.mu tau) -
        W.canonicalScaledLocalBudget k) := by
  rw [W.canonicalSignedHighResidual_eq_literal_far_sub_mu ht]
  constructor <;> intro h <;> linarith



/-!
## Adopted zero-line calibration versus independent signed proof

External theorem: Alpöge/Claude, Sernau et al. compact rewrite
72fead102f663d5c7a407964a13dc0cf9d977207. MIT independent verification:
https://math.mit.edu/~drew/shortgrh/ . The pinned import belongs to the
existing DASHI GRHEPAlpogeUnconditionalExact owner, not a new axiom or a
cross-version olean. The lemmas below accept its actual zero-line
projection. They are not independent RH proofs.
-/

open Zeta23Bridge.LiteralWeilTwoRadiusHeightDetector

-- Exact original height coordinate readout from the pinned principal
-- donor's real-part theorem; no modified definition of Zeros.
theorem actualZeroHeight_of_actualZeroLine
    (hline : ∀ rho : Zeros,(rho:ℂ).re=1/2) :
    ∀ rho : Zeros,heightOf rho=0 := by
  intro rho
  unfold heightOf
  rw [hline rho]
  ring

#print axioms actualZeroHeight_of_actualZeroLine

theorem QuarticFourSignedPolePair.combinedZeroHeightDefect_onLine
    {t : ℝ} (W : QuarticFourSignedPolePair t) (rho : Zeros)
    (h : heightOf rho=0) : W.combinedZeroHeightDefect rho=0 := by
  unfold QuarticFourSignedPolePair.combinedZeroHeightDefect
    QuarticFourSignedPolePair.physicalCombinedHeightDefect
  rw [h]
  simp [heightDefect_self]

theorem QuarticFourSignedPolePair.completedSignedResidual_onLine
    {t : ℝ} (ht : 200≤t) (W : QuarticFourSignedPolePair t)
    (hline : ∀ rho : Zeros, heightOf rho=0) :
    W.completedSignedResidual=0 := by
  rw [W.completedSignedResidual_eq_combinedCluster ht,
    W.combinedCluster_eq_tsum (by linarith : 0<t)]
  simp_rw [W.combinedZeroHeightDefect_onLine _ (hline _)]
  simp

theorem QuarticFourSignedPolePair.canonicalFarPair_onLine
    {t : ℝ} (ht : 200≤t) (W : QuarticFourSignedPolePair t)
    (hline : ∀ rho : Zeros, heightOf rho=0) :
    W.canonicalLiteralFarPairSource-
      (∫ tau : ℝ,W.signedOrdinateTest tau*Zeta23.mu tau)=
      -W.canonicalLiteralLocalExact := by
  have H := W.canonicalSignedHighResidual_eq_completed_sub_localHalf
    (by linarith : 0<t)
  rw [W.completedSignedResidual_onLine ht hline,
    W.canonicalSignedHighResidual_eq_literal_far_sub_mu ht] at H
  linarith

theorem QuarticFourSignedPolePair.signedNMuPair_onLine
    {t : ℝ} (ht : 200≤t) (W : QuarticFourSignedPolePair t)
    (hline : ∀ rho : Zeros, heightOf rho=0) :
    W.signedNMuPair= -2*W.signedHorizontalRemainder := by
  have H := W.completedSignedResidual_onLine ht hline
  unfold QuarticFourSignedPolePair.completedSignedResidual at H
  linarith

-- Strict best-local cut is not a universal signed negative margin:
-- on the established zero line it would require negative local slack.
theorem QuarticFourSignedPolePair.not_canonicalBestHighCut_onLine
    {t : ℝ} (ht : 200≤t) (W : QuarticFourSignedPolePair t)
    (rho : Zeros) (hline : ∀ rho : Zeros, heightOf rho=0) :
    ¬ W.canonicalLiteralFarPairSource <
      4*W.combinedZeroHeightDefect rho+
        (∫ tau : ℝ,W.signedOrdinateTest tau*Zeta23.mu tau)-
        W.canonicalBestLocalBudget := by
  have H := W.canonicalFarPair_onLine ht hline
  have hs := W.canonicalTenthLocalSlack_nonneg ht
  rw [W.combinedZeroHeightDefect_onLine rho (hline rho)]
  intro h
  linarith

-- This exactly evaluates the signed outer limit including its horizontal
-- contribution. It is a donor calibration, not an independent strict bound.
theorem exists_actualOuterAbel_onLine_limit :
    ∃ T : ℝ,200≤T ∧
      ∀ {t : ℝ},(W : QuarticFourSignedPolePair t)→T≤t→
      (∀ rho : Zeros,heightOf rho=0)→
      Tendsto W.normalizedOuterPairedAbelAt atTop
        (𝓝 (2*(t/16)^6*W.signedHorizontalRemainder-
          (t/16)^6*W.canonicalLocalPairedAbel)) := by
  obtain ⟨T0,hT0,h⟩ := exists_quarticFourSignedPole_normalizedOuterPairedAbel_tendsto
  refine ⟨max 200 T0,le_max_left _ _,?_⟩
  intro t W ht hline
  have H := h W ((le_max_right 200 T0).trans ht)
  rw [W.signedNMuPair_onLine ((le_max_left 200 T0).trans ht) hline] at H
  convert H using 1 <;> ring

/-!
## Antipodal five observation of the actual primitive

Johl Brown / DASHI: pointed antipodal depth and signed residual
reopening (#1581, #1567); finite iteration convention from
ConwayChainedArrowFiniteBridgeExact (#1473). The finite-difference
identity itself is classical: no identification with the original
E8/ternary orbit chart or with literal tetration.
-/

def pairedFourthFive (F : ℝ→ℝ) (q h : ℝ) : ℝ :=
  F (q-2*h)-4*F (q-h)+6*F q-4*F (q+h)+F (q+2*h)

theorem pairedFourthFive_cubic_zero (a b c d q h : ℝ) :
    pairedFourthFive (fun x => a+b*x+c*x^2+d*x^3) q h=0 := by
  unfold pairedFourthFive
  ring

theorem pairedFourthFive_quartic (q h : ℝ) :
    pairedFourthFive (fun x => x^4/24) q h=h^4 := by
  unfold pairedFourthFive
  ring

theorem QuarticFourSignedPolePair.actualPairedFourthFive_base_invariant
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (b q h : ℝ) (hh : 0≤h) (hq : 2*h≤q) :
    pairedFourthFive (actualPairedDiscrepancyPrimitive b t 4) q h=
      pairedFourthFive (actualPairedDiscrepancyPrimitive t t 4) q h := by
  let c1 := actualPairedPrimitiveGauge b t 1 0
  let c3 := actualPairedPrimitiveGauge b t 3 0
  have H (v : ℝ) (hv : 0≤v) :
      actualPairedDiscrepancyPrimitive b t 4 v-
        actualPairedDiscrepancyPrimitive t t 4 v=c3*v+c1*v^3/6 :=
    (W.actualPairedPrimitiveGauge_exact ht b v hv).2.2.2
  have h1 := H (q-2*h) (by linarith)
  have h2 := H (q-h) (by linarith)
  have h3 := H q (by linarith)
  have h4 := H (q+h) (by linarith)
  have h5 := H (q+2*h) (by linarith)
  unfold pairedFourthFive
  linear_combination h1-4*h2+6*h3-4*h4+h5

-- Ordinary finite iteration of the difference operator. The actual
-- physical primitive recurrence provides the first integration layer.
def pairedForwardDiff (h : ℝ) : ℕ → (ℝ→ℝ) → ℝ→ℝ
  | 0,F => F
  | n+1,F => fun q => pairedForwardDiff h n F (q+h)-pairedForwardDiff h n F q

theorem pairedForwardDiff_four_eq_five (F : ℝ→ℝ) (q h : ℝ) :
    pairedForwardDiff h 4 F (q-2*h)=pairedFourthFive F q h := by
  simp only [pairedForwardDiff,pairedFourthFive]
  rw [show q-2*h+h=q-h by ring,
    show q-h+h=q by ring,show q+h+h=q+2*h by ring]
  ring

theorem actualPairedForwardDiff_one_integral
    {t : ℝ} (ht : 0<t) (b h q : ℝ) (k : ℕ) (hk : k<4) :
    pairedForwardDiff h 1 (actualPairedDiscrepancyPrimitive b t (k+1)) q=
      ∫ v in q..q+h,actualPairedDiscrepancyPrimitive b t k v :=
  actualPairedDiscrepancyPrimitive_step ht b q (q+h) k hk

-- On the exact two-jet gauge, opposite observations recover orientation.
-- h>0, evaluate the odd gauge at h and 2h. No division by a zero mode.
theorem pairedGauge_two_positive_reopen {h c1 c3 : ℝ} (hh : h≠0)
    (g1 g2 : ℝ) (h1 : g1=c3*h+c1*h^3/6)
    (h2 : g2=c3*(2*h)+c1*(2*h)^3/6) :
    c1=(g2-2*g1)/h^3 ∧ c3=(8*g1-g2)/(6*h) := by
  constructor <;> rw [h1,h2] <;> field_simp [hh] <;> ring

#print axioms QuarticFourSignedPolePair.combinedZeroHeightDefect_onLine
#print axioms QuarticFourSignedPolePair.completedSignedResidual_onLine
#print axioms QuarticFourSignedPolePair.canonicalFarPair_onLine
#print axioms QuarticFourSignedPolePair.signedNMuPair_onLine
#print axioms QuarticFourSignedPolePair.not_canonicalBestHighCut_onLine
#print axioms exists_actualOuterAbel_onLine_limit
#print axioms pairedFourthFive_cubic_zero
#print axioms pairedFourthFive_quartic
#print axioms QuarticFourSignedPolePair.actualPairedFourthFive_base_invariant
#print axioms pairedForwardDiff_four_eq_five
#print axioms actualPairedForwardDiff_one_integral
#print axioms pairedGauge_two_positive_reopen



-- Polynomial growth of the actual center-based primitives pays the
-- upper endpoint, using the *existing* compact cosine rapid decay.
theorem QuarticFourSignedPolePair.exists_actualPairedOuterBoundary_invSq
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t) :
    ∃ B : ℝ,0≤B ∧ ∀ q≥1,
      |W.actualPairedOuterBoundary t q|≤B/q^2 := by
  obtain ⟨K,hK,hcap⟩ := QuarticFourSignedPolePair.exists_actualPairedPrimitive_global_cap
  let r : ℝ := t/16
  let M : ℝ := 2*K*r^4*(t+r+5)
  have hr : 0<r := by dsimp [r]; positivity
  have hM : 0≤M := by dsimp [M]; positivity
  have hpoly (q : ℝ) (hq : 1≤q) (k : ℕ) (hk : k≤4) :
      |actualPairedDiscrepancyPrimitive t t k q|≤M*q^(k+1) := by
    have hlog := Real.log_le_sub_one_of_pos (show 0<t+r*q+4 by positivity)
    have hh : 1+Real.log (t+r*q+4)≤(t+r+5)*q := by
      nlinarith [mul_nonneg (show 0≤t+4 by positivity) (show 0≤q-1 by linarith)]
    have hfac : (1:ℝ)≤(k.factorial:ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    have hfacpos : 0<(k.factorial:ℝ) := by positivity
    have hbound := hcap W ht (by linarith : 0≤q) k hk
    change _≤2*K*r^4*(1+Real.log (t+r*q+4))*q^k/(k.factorial:ℝ) at hbound
    calc
      _≤_ := hbound
      _≤2*K*r^4*((t+r+5)*q)*q^k/(k.factorial:ℝ) := by gcongr
      _≤2*K*r^4*((t+r+5)*q)*q^k := by
        apply (div_le_iff₀ hfacpos).2
        exact le_mul_of_one_le_right (by positivity) hfac
      _=M*q^(k+1) := by dsimp [M]; rw [pow_succ]; ring
  let P := quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t
  have hp : ContDiff ℝ (⊤ : ℕ∞) P :=
    quarticFourSignedPoleCombinedProfile_contDiff_n W.Rpos ⊤
  have hc : HasCompactSupport P := quarticFourSignedPoleCombinedProfile_compact W.Rpos
  obtain ⟨K1,hK1,h1⟩ := compactCosineD1_rapid_decay hc hp 4
  obtain ⟨K2,hK2,h2⟩ := compactCosineD2_rapid_decay hc hp 5
  obtain ⟨K3,hK3,h3⟩ := compactCosineD3_rapid_decay hc hp 6
  obtain ⟨K4,hK4,h4⟩ := compactCosineD4_rapid_decay hc hp 7
  refine ⟨(K1+K2+K3+K4)*M,by positivity,?_⟩
  intro q hq
  have b1 := mul_abs_le_invSq_of_rapid_decay_and_poly hq rfl hK1.le hM
    (h1 q) (hpoly q hq 1 (by norm_num))
  have b2 := mul_abs_le_invSq_of_rapid_decay_and_poly hq rfl hK2.le hM
    (h2 q) (hpoly q hq 2 (by norm_num))
  have b3 := mul_abs_le_invSq_of_rapid_decay_and_poly hq rfl hK3.le hM
    (h3 q) (hpoly q hq 3 (by norm_num))
  have b4 := mul_abs_le_invSq_of_rapid_decay_and_poly hq rfl hK4.le hM
    (h4 q) (hpoly q hq 4 (by norm_num))
  unfold QuarticFourSignedPolePair.actualPairedOuterBoundary
    fourfoldIBPUpperBoundary QuarticFourSignedPolePair.normalizedOrdinateCosineD1
  dsimp [P] at *
  have hs := abs_sub
    (compactCosineD1 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 1 q-
     compactCosineD2 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 2 q+
     compactCosineD3 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 3 q)
    (compactCosineD4 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 4 q)
  have ha := abs_add
    (compactCosineD1 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 1 q-
     compactCosineD2 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 2 q)
    (compactCosineD3 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 3 q)
  have hb := abs_sub
    (compactCosineD1 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 1 q)
    (compactCosineD2 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 2 q)
  linarith only [hs,ha,hb,b1,b2,b3,b4,
    show K1*M/q^2+K2*M/q^2+K3*M/q^2+K4*M/q^2=(K1+K2+K3+K4)*M/q^2 by ring]

theorem QuarticFourSignedPolePair.actualPairedOuterBoundary_tendsto_zero
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t) :
    Tendsto (W.actualPairedOuterBoundary t) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := W.exists_actualPairedOuterBoundary_invSq ht
  have hinv : Tendsto (fun q : ℝ=>q⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hg : Tendsto (fun q : ℝ=>K/q^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,inv_pow] using
      (tendsto_const_nhds.mul (hinv.pow 2) :
        Tendsto (fun q : ℝ=>K*(q⁻¹)^2) atTop (𝓝 (K*0^2)))
  have hnorm : Tendsto (fun q=>|W.actualPairedOuterBoundary t q|) atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun _=>abs_nonneg _
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
      exact hb q hq
    · exact hg
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hnorm)

-- Exact signed fifth-interior exhaustion on the original selected W.
-- No small absolute S4 estimate is required.
def QuarticFourSignedPolePair.actualFifthInteriorAt
    {t : ℝ} (W : QuarticFourSignedPolePair t) (n : ℕ) : ℝ :=
  ∫ q in quarticSignedPoleCanonicalLocalRadius..((n:ℝ)/(t/16)),
    compactCosineD5 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
      actualPairedDiscrepancyPrimitive t t 4 q

theorem exists_actualFifthInterior_tendsto :
    ∃ T : ℝ,1≤T ∧
      ∀ {t : ℝ},(W : QuarticFourSignedPolePair t)→T≤t→
        Tendsto W.actualFifthInteriorAt atTop
          (𝓝 (W.actualPairedOuterBoundary t quarticSignedPoleCanonicalLocalRadius-
            (t/16)^6*W.signedNMuPair-(t/16)^6*W.canonicalLocalPairedAbel)) := by
  obtain ⟨T,hT,hA⟩ := exists_quarticFourSignedPole_normalizedOuterPairedAbel_tendsto
  refine ⟨T,hT,?_⟩
  intro t W ht
  have ht0 : 0<t := by linarith [hT.trans ht]
  have hQ : Tendsto (fun n : ℕ=>(n:ℝ)/(t/16)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have hb := (W.actualPairedOuterBoundary_tendsto_zero ht0).comp hQ
  have h := ((hA W ht).sub hb).add_const
    (W.actualPairedOuterBoundary t quarticSignedPoleCanonicalLocalRadius)
  have he : ∀ᶠ n : ℕ in atTop,
    W.actualFifthInteriorAt n=
      W.normalizedOuterPairedAbelAt n-
        W.actualPairedOuterBoundary t ((n:ℝ)/(t/16))+
        W.actualPairedOuterBoundary t quarticSignedPoleCanonicalLocalRadius := by
    filter_upwards [eventually_ge_atTop (quarticSignedPoleCanonicalLocalExhaustionIndex t)] with n hn
    have hN := quarticSignedPoleCanonicalLocalExhaustionIndex_spec t
    have hcut : quarticSignedPoleCanonicalPhysicalHalfWidth t≤(n:ℝ) :=
      hN.le.trans (by exact_mod_cast hn)
    have H := W.normalizedOuterPairedAbelAt_actualPhysical ht0 t n hcut
    unfold QuarticFourSignedPolePair.actualFifthInteriorAt
    linarith
  have H := h.congr' he.symm
  convert H using 1 <;> ring

theorem exists_actualFifthInterior_onLine_tendsto :
    ∃ T : ℝ,200≤T ∧
      ∀ {t : ℝ},(W : QuarticFourSignedPolePair t)→T≤t→
        (∀ rho : Zeros,heightOf rho=0)→
        Tendsto W.actualFifthInteriorAt atTop
          (𝓝 (W.actualPairedOuterBoundary t quarticSignedPoleCanonicalLocalRadius+
            2*(t/16)^6*W.signedHorizontalRemainder-
            (t/16)^6*W.canonicalLocalPairedAbel)) := by
  obtain ⟨T0,hT0,h⟩ := exists_actualFifthInterior_tendsto
  refine ⟨max 200 T0,le_max_left _ _,?_⟩
  intro t W ht hline
  have H := h W ((le_max_right 200 T0).trans ht)
  rw [W.signedNMuPair_onLine ((le_max_left 200 T0).trans ht) hline] at H
  convert H using 1 <;> ring

#print axioms QuarticFourSignedPolePair.exists_actualPairedOuterBoundary_invSq
#print axioms QuarticFourSignedPolePair.actualPairedOuterBoundary_tendsto_zero
#print axioms exists_actualFifthInterior_tendsto
#print axioms exists_actualFifthInterior_onLine_tendsto



/-! Exact scalar hinge/cap pieces of the actual weighted folded source.
The remaining formal Fubini weld is finite atomic sums plus the original
continuous mu integral; the mathematical layer-cake proof is recorded in
the RH roadmap. No zero distribution hypothesis is used in the kernels. -/

theorem quarticSymmetricCapWeight_eq_tail_integral
    {t s0 S y : ℝ} (hs : s0≤S) :
    quarticSymmetricCapWeight t s0 S y =
      ∫ v in (min S (max s0 |y-t|))..S,(S-v)^3/6 := by
  let a := min S (max s0 |y-t|)
  have hd (v : ℝ) : HasDerivAt (fun x : ℝ => -(S-x)^4/24) ((S-v)^3/6) v := by
    convert ((((hasDerivAt_const v S).sub (hasDerivAt_id v)).pow 4).neg).div_const 24 using 1 <;> ring
  have hi : IntervalIntegrable (fun v : ℝ => (S-v)^3/6) volume a S :=
    (by fun_prop : Continuous (fun v : ℝ => (S-v)^3/6)).intervalIntegrable _ _
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi
  change _ = ∫ v in a..S,(S-v)^3/6
  rw [H]
  unfold quarticSymmetricCapWeight
  by_cases h : max s0 |y-t|≤S
  · dsimp [a]
    rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · have h' : S≤max s0 |y-t| := le_of_not_ge h
    dsimp [a]
    rw [min_eq_left h',max_eq_left (sub_nonpos.mpr h')]
    ring

-- Four centered boxes of width h: exact cumulative spline multiplier.
def pairedFourBoxCDF (h x : ℝ) : ℝ :=
  ((max 0 (x+2*h))^4-4*(max 0 (x+h))^4+
    6*(max 0 x)^4-4*(max 0 (x-h))^4+(max 0 (x-2*h))^4)/(24*h^4)

theorem pairedFourthFive_hinge_eq_CDF (q s h : ℝ) (hh : h≠0) :
    pairedFourthFive (fun v => (max 0 (v-s))^4/24) q h =
      h^4*pairedFourBoxCDF h (q-s) := by
  unfold pairedFourthFive pairedFourBoxCDF
  rw [show q-2*h-s=q-s-2*h by ring,
    show q-h-s=q-s-h by ring,
    show q+h-s=q-s+h by ring,show q+2*h-s=q-s+2*h by ring]
  field_simp [hh] <;> ring

theorem pairedFourBoxCDF_zero {h x : ℝ} (hh : 0<h) (hx : x≤ -2*h) :
    pairedFourBoxCDF h x=0 := by
  unfold pairedFourBoxCDF
  rw [max_eq_left (by linarith : x+2*h≤0),
    max_eq_left (by linarith : x+h≤0),max_eq_left (by linarith : x≤0),
    max_eq_left (by linarith : x-h≤0),max_eq_left (by linarith : x-2*h≤0)]
  norm_num

theorem pairedFourBoxCDF_one {h x : ℝ} (hh : 0<h) (hx : 2*h≤x) :
    pairedFourBoxCDF h x=1 := by
  unfold pairedFourBoxCDF
  rw [max_eq_right (by linarith : 0≤x+2*h),
    max_eq_right (by linarith : 0≤x+h),max_eq_right (by linarith : 0≤x),
    max_eq_right (by linarith : 0≤x-h),max_eq_right (by linarith : 0≤x-2*h)]
  field_simp [hh.ne'] <;> ring

private theorem pairedPositivePart_four (x : ℝ) :
    (max 0 x)^4+(max 0 (-x))^4=x^4 := by
  by_cases h : 0≤x
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    ring
  · have h' : x≤0 := le_of_not_ge h
    rw [max_eq_left h',max_eq_right (neg_nonneg.mpr h')]
    ring

theorem pairedFourBoxCDF_reflection {h : ℝ} (hh : h≠0) (x : ℝ) :
    pairedFourBoxCDF h (-x)+pairedFourBoxCDF h x=1 := by
  unfold pairedFourBoxCDF
  rw [show -x+2*h= -(x-2*h) by ring,show -x+h= -(x-h) by ring,
    show -x-h= -(x+h) by ring,show -x-2*h= -(x+2*h) by ring]
  field_simp [hh] <;>
    linear_combination (pairedPositivePart_four (x+2*h))-
      4*(pairedPositivePart_four (x+h))+6*(pairedPositivePart_four x)-
      4*(pairedPositivePart_four (x-h))+(pairedPositivePart_four (x-2*h))

-- This is the literal weighted zero/density source that will be equal
-- to the finite five-stencil after the layer-cake Fubini weld.
def QuarticFourSignedPolePair.actualFourBoxPair
    {t : ℝ} (W : QuarticFourSignedPolePair t) (q h : ℝ) : ℝ :=
  let r := t/16
  r^4*zetaWindowMinusMuPair (t-r*(q+2*h)) (t+r*(q+2*h))
    (fun y => pairedFourBoxCDF h (q-|y-t|/r))

#print axioms quarticSymmetricCapWeight_eq_tail_integral
#print axioms pairedFourthFive_hinge_eq_CDF
#print axioms pairedFourBoxCDF_zero
#print axioms pairedFourBoxCDF_one
#print axioms pairedFourBoxCDF_reflection



/-! The existing finite atomic Abel identity pays the physical cap by
three adjacent intervals, without a new Fubini or Stieltjes receiver.
The cap is polynomial on the wings and constant on the middle. -/

theorem quarticSymmetricCapWeight_continuous (t s0 S : ℝ) :
    Continuous (quarticSymmetricCapWeight t s0 S) := by
  unfold quarticSymmetricCapWeight
  fun_prop

theorem quarticSymmetricCapPair_eq_integral
    {t s0 S : ℝ} (h0 : 0≤s0) (hS : s0≤S) :
    zetaWindowMinusMuPair (t-S) (t+S) (quarticSymmetricCapWeight t s0 S)=
      ∫ s in s0..S,(S-s)^3/6*zetaMuCumulativeDiscrepancy (t-s) (t+s) := by
  let A := t-S
  let L := t-s0
  let R := t+s0
  let B := t+S
  let D := zetaMuCumulativeDiscrepancy
  let w : ℝ→ℝ := fun s=>(S-s)^3/6
  let c : ℝ := (S-s0)^4/24
  let pL : ℝ→ℝ := fun x=>(S-t+x)^4/24
  let pR : ℝ→ℝ := fun x=>(S+t-x)^4/24
  have hAL : A≤L := by dsimp [A,L]; linarith
  have hLR : L≤R := by dsimp [L,R]; linarith
  have hRB : R≤B := by dsimp [R,B]; linarith
  have hp := quarticSymmetricCapWeight_continuous t s0 S
  have hcL : ∀ x∈Set.Icc A L,quarticSymmetricCapWeight t s0 S x=pL x := by
    intro x hx
    have hx' : x≤t := by dsimp [L] at hx; linarith [hx.2]
    rw [quarticSymmetricCapWeight_eq_annulus
      (by rw [abs_of_nonpos (by linarith : x-t≤0)]; dsimp [L] at hx; linarith [hx.2])
      (by rw [abs_of_nonpos (by linarith : x-t≤0)]; dsimp [A] at hx; linarith [hx.1]),
      abs_of_nonpos (by linarith : x-t≤0)]
    dsimp [pL]; ring
  have hcR : ∀ x∈Set.Icc R B,quarticSymmetricCapWeight t s0 S x=pR x := by
    intro x hx
    have hx' : t≤x := by dsimp [R] at hx; linarith [hx.1]
    rw [quarticSymmetricCapWeight_eq_annulus
      (by rw [abs_of_nonneg (by linarith : 0≤x-t)]; dsimp [R] at hx; linarith [hx.1])
      (by rw [abs_of_nonneg (by linarith : 0≤x-t)]; dsimp [B] at hx; linarith [hx.2]),
      abs_of_nonneg (by linarith : 0≤x-t)]
    dsimp [pR]; ring
  have hcM : ∀ x∈Set.Icc L R,quarticSymmetricCapWeight t s0 S x=c := by
    intro x hx
    apply quarticSymmetricCapWeight_eq_inner h0 hS
    rw [abs_le]
    exact ⟨by dsimp [L] at hx; linarith [hx.1],by dsimp [R] at hx; linarith [hx.2]⟩
  have hderL (x : ℝ) : HasDerivAt pL (w (t-x)) x := by
    dsimp [pL,w]
    convert ((((hasDerivAt_const x (S-t)).add (hasDerivAt_id x)).pow 4).div_const 24) using 1 <;> ring
  have hderR (x : ℝ) : HasDerivAt pR (-w (x-t)) x := by
    dsimp [pR,w]
    convert ((((hasDerivAt_const x (S+t)).sub (hasDerivAt_id x)).pow 4).div_const 24) using 1 <;> ring
  have hwL : IntervalIntegrable (fun x=>w (t-x)) volume A L :=
    (by dsimp [w]; fun_prop : Continuous (fun x=>w (t-x))).intervalIntegrable _ _
  have hwR : IntervalIntegrable (fun x=>w (x-t)) volume R B :=
    (by dsimp [w]; fun_prop : Continuous (fun x=>w (x-t))).intervalIntegrable _ _
  have hw : IntervalIntegrable w volume s0 S :=
    (by dsimp [w]; fun_prop : Continuous w).intervalIntegrable _ _
  have hcInt : (∫ s in s0..S,w s)=c := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _=>show HasDerivAt (fun v : ℝ=>-(S-v)^4/24) (w x) x by
        dsimp [w]
        convert ((((hasDerivAt_const x S).sub (hasDerivAt_id x)).pow 4).neg.div_const 24) using 1 <;> ring) hw
    rw [H]; dsimp [c]; ring
  have hl := zetaWindowMinusMuPair_eq_discrepancyAbel hAL (fun x _=>hderL x) hwL
  have hr := zetaWindowMinusMuPair_eq_discrepancyAbel hRB (fun x _=>hderR x) hwR.neg
  have hLc : pL L=c := by dsimp [pL,L,c]; ring
  have hRb : pR B=0 := by dsimp [pR,B]; ring
  rw [hLc] at hl
  rw [hRb,zero_mul,zero_sub] at hr
  have hlSub :
      (∫ x in A..L,w (t-x)*D A x)=
      ∫ s in s0..S,w s*D A (t-s) := by
    symm
    simpa only [A,L,sub_sub_cancel] using
      (intervalIntegral.integral_comp_sub_mul
        (f:=fun x=>w (t-x)*D A x) (a:=s0) (b:=S)
        (c:=(1:ℝ)) (by norm_num) t)
  have hrSub :
      (∫ x in R..B,(-w (x-t))*D R x)=
        -(∫ s in s0..S,w s*D R (t+s)) := by
    have H := intervalIntegral.integral_comp_add_left
      (f:=fun x=>(-w (x-t))*D R x) (a:=s0) (b:=S) t
    rw [← H]
    simp only [R,B,add_sub_cancel_left,neg_mul,intervalIntegral.integral_neg]
  -- All integration obligations are literal finite Ncount and continuous mu
  -- on the same intervals, using the existing atomic integrability owner.
  have hprod {a b : ℝ} (hab : a≤b) {v : ℝ→ℝ}
      (hv : IntervalIntegrable v volume a b) :
      IntervalIntegrable (fun x=>v x*D a x) volume a b := by
    dsimp [D]
    unfold zetaMuCumulativeDiscrepancy
    simpa only [mul_sub] using
      (phi_mul_Ncount_intervalIntegrable hab hv).sub
        (phi_mul_zetaMuPrimitive_intervalIntegrable hv)
  have hiL : IntervalIntegrable (fun s=>w s*D A (t-s)) volume s0 S := by
    have H := (hprod hAL hwL).comp_sub_left t
    simpa only [A,L,sub_sub_cancel] using H
  have hiR : IntervalIntegrable (fun s=>w s*D R (t+s)) volume s0 S := by
    have H := (hprod hRB hwR).comp_add_left t
    simpa only [R,B,add_sub_cancel_left] using H
  have hiC : IntervalIntegrable (fun s=>w s*D A R) volume s0 S := hw.mul_const _
  have he : (∫ s in s0..S,w s*D (t-s) (t+s))=
      c*D A R-(∫ s in s0..S,w s*D A (t-s))+
        (∫ s in s0..S,w s*D R (t+s)) := by
    rw [← hcInt,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hiC hiL,
      ← intervalIntegral.integral_add (hiC.sub hiL) hiR]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s∈Set.Icc s0 S := Set.uIcc_of_le hS ▸ hs
    have h1 := zetaMuCumulativeDiscrepancy_add
      (A:=A) (B:=t-s) (C:=R) (by dsimp [A]; linarith [hs'.2])
      (by dsimp [R]; linarith [hs'.1])
    have h2 := zetaMuCumulativeDiscrepancy_add
      (A:=t-s) (B:=R) (C:=t+s) (by dsimp [R]; linarith [hs'.1])
      (by dsimp [R]; linarith [hs'.1])
    dsimp [D]
    rw [h2]
    rw [h1]
    ring
  change zetaWindowMinusMuPair A B (quarticSymmetricCapWeight t s0 S)=_
  rw [zetaWindowMinusMuPair_split hAL (hLR.trans hRB) hp,
    zetaWindowMinusMuPair_split hLR hRB hp,
    zetaWindowMinusMuPair_congr_Icc hAL hcL,
    zetaWindowMinusMuPair_congr_Icc hLR hcM,
    zetaWindowMinusMuPair_congr_Icc hRB hcR,
    zetaWindowMinusMuPair_const hLR c,hl,hr,hlSub,hrSub,neg_neg,he]
  dsimp [D] at *
  rw [zetaMuCumulativeDiscrepancy_add hAL hLR]
  ring

theorem QuarticFourSignedPolePair.physicalFourthCapPair_eq_primitive
    {t Q : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (hQ : quarticSignedPoleCanonicalLocalRadius≤Q) :
    W.physicalFourthCapPair ((t/16)*Q)=
      W.outerSymmetricDiscrepancyFourthPrimitive Q := by
  rw [W.outerSymmetricDiscrepancyFourthPrimitive_eq_physical ht]
  unfold QuarticFourSignedPolePair.physicalFourthCapPair
    QuarticFourSignedPolePair.outerSymmetricDiscrepancyFourthPhysicalPrimitive
  have h0 : 0≤(t/16)*quarticSignedPoleCanonicalLocalRadius :=
    mul_nonneg (by positivity) quarticSignedPoleCanonicalLocalRadius_pos.le
  have hS := mul_le_mul_of_nonneg_left hQ (show 0≤t/16 by positivity)
  change zetaWindowMinusMuPair _ _
    (quarticSymmetricCapWeight t ((t/16)*quarticSignedPoleCanonicalLocalRadius) ((t/16)*Q))=_
  exact quarticSymmetricCapPair_eq_integral h0 hS

#print axioms quarticSymmetricCapWeight_continuous
#print axioms quarticSymmetricCapPair_eq_integral
#print axioms QuarticFourSignedPolePair.physicalFourthCapPair_eq_primitive



-- Center base: use the literal recurrence, not a hypothetical fourth
-- primitive, to access the already-proved cubic Cesaro identity.
theorem QuarticFourSignedPolePair.actualPairedPrimitive_four_center_cesaro
    {t q : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t) (hq : 0≤q) :
    actualPairedDiscrepancyPrimitive t t 4 q=
      ∫ v in 0..q,(q-v)^3/6*W.quarticScaleSymmetricWindowDiscrepancy v := by
  let A := W.quarticScaleSymmetricWindowDiscrepancy
  let P := actualPairedDiscrepancyPrimitive t t
  have step (k : ℕ) (hk : k<4) (v : ℝ) :
      P (k+1) v=∫ x in 0..v,P k x := by
    simpa only [P,actualPairedDiscrepancyPrimitive_center_zero,sub_zero] using
      actualPairedDiscrepancyPrimitive_step ht t 0 v k hk
  have h1 (v : ℝ) (hv : 0≤v) : P 1 v=anchoredPrimitive1 A 0 v := by
    rw [step 0 (by norm_num),anchoredPrimitive1]
    apply intervalIntegral.integral_congr
    intro x hx
    exact W.actualPairedDiscrepancyPrimitive_zero ht t x (Set.uIcc_of_le hv ▸ hx).1
  have h2 (v : ℝ) (hv : 0≤v) : P 2 v=anchoredPrimitive2 A 0 v := by
    rw [step 1 (by norm_num),anchoredPrimitive2]
    apply intervalIntegral.integral_congr
    intro x hx
    exact h1 x (Set.uIcc_of_le hv ▸ hx).1
  have h3 (v : ℝ) (hv : 0≤v) : P 3 v=anchoredPrimitive3 A 0 v := by
    rw [step 2 (by norm_num),anchoredPrimitive3]
    apply intervalIntegral.integral_congr
    intro x hx
    exact h2 x (Set.uIcc_of_le hv ▸ hx).1
  have h4 : P 4 q=anchoredPrimitive4 A 0 q := by
    rw [step 3 (by norm_num),anchoredPrimitive4]
    apply intervalIntegral.integral_congr
    intro x hx
    exact h3 x (Set.uIcc_of_le hq ▸ hx).1
  have hi : IntervalIntegrable A volume 0 q := by
    refine (actualPairedDiscrepancyPrimitive_intervalIntegrable ht t 0 0 q).congr_ae ?_
    rw [Filter.EventuallyEq,MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hx
    rw [Set.uIoc_of_le hq] at hx
    exact W.actualPairedDiscrepancyPrimitive_zero ht t x hx.1.le
  exact h4.trans (anchoredPrimitive4_eq_cubic_cesaro hq hi)

-- Literal cap pairing in the center-base chart, in normalized coordinates.
def normalizedCenterCap (t r v y : ℝ) : ℝ :=
  (max 0 (v-|y-t|/r))^4/24

theorem normalizedCenterCap_continuous (t r v : ℝ) :
    Continuous (normalizedCenterCap t r v) := by
  unfold normalizedCenterCap
  fun_prop

theorem normalizedCenterCap_eq_physical
    {t r v y : ℝ} (hr : 0<r) :
    r^4*normalizedCenterCap t r v y=quarticSymmetricCapWeight t 0 (r*v) y := by
  unfold normalizedCenterCap quarticSymmetricCapWeight
  rw [max_eq_right (abs_nonneg _)]
  have h : r*max 0 (v-|y-t|/r)=max 0 (r*v-|y-t|) := by
    by_cases H : 0≤v-|y-t|/r
    · rw [max_eq_right H,max_eq_right (by
        have H' := mul_nonneg hr.le H
        have he : r*(v-|y-t|/r)=r*v-|y-t| := by field_simp [hr.ne'] <;> ring
        rwa [he] at H')]
      field_simp [hr.ne'] <;> ring
    · rw [max_eq_left (le_of_not_ge H),max_eq_left (by
        have H' := mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_ge H)
        have he : r*(v-|y-t|/r)=r*v-|y-t| := by field_simp [hr.ne'] <;> ring
        rwa [he] at H')]
      ring
  rw [← h,mul_pow]
  ring

theorem QuarticFourSignedPolePair.actualPairedPrimitive_four_center_cap
    {t v : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t) (hv : 0≤v) :
    actualPairedDiscrepancyPrimitive t t 4 v=
      (t/16)^4*zetaWindowMinusMuPair (t-(t/16)*v) (t+(t/16)*v)
        (normalizedCenterCap t (t/16) v) := by
  let r := t/16
  have hr : 0<r := by dsimp [r]; positivity
  let f : ℝ→ℝ := fun s=>(r*v-s)^3/6*zetaMuCumulativeDiscrepancy (t-s) (t+s)
  have H := quarticSymmetricCapPair_eq_integral
    (t:=t) (s0:=0) (S:=r*v) (by norm_num) (mul_nonneg hr.le hv)
  have hs := intervalIntegral.smul_integral_comp_mul_add (f:=f) (a:=0) (b:=v) r 0
  simp only [mul_zero,add_zero,smul_eq_mul] at hs
  have he : (fun q=> (v-q)^3/6*W.quarticScaleSymmetricWindowDiscrepancy q)=
      fun q=>r*f (r*q) := by
    funext q
    unfold QuarticFourSignedPolePair.quarticScaleSymmetricWindowDiscrepancy
    dsimp [r,f]
    ring
  rw [W.actualPairedPrimitive_four_center_cesaro ht hv,he,
    intervalIntegral.integral_const_mul,hs,← H]
  rw [← zetaWindowMinusMuPair_smul _ _ _ (normalizedCenterCap_continuous t r v)]
  congr 1
  funext y
  exact (normalizedCenterCap_eq_physical (t:=t) (v:=v) (y:=y) hr).symm

theorem normalizedCenterCap_zero_outside
    {t r v y : ℝ} (hr : 0<r) (hy : r*v≤|y-t|) :
    normalizedCenterCap t r v y=0 := by
  unfold normalizedCenterCap
  rw [max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).2 (by simpa [mul_comm] using hy)))]
  norm_num

-- Re-evaluate all five caps on one common outer window, where every
-- newly admitted endpoint receives exactly zero weight.
theorem QuarticFourSignedPolePair.actualPairedPrimitive_four_common_cap
    {t v V : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (hv : 0≤v) (hV : v≤V) :
    actualPairedDiscrepancyPrimitive t t 4 v=
      (t/16)^4*zetaWindowMinusMuPair (t-(t/16)*V) (t+(t/16)*V)
        (normalizedCenterCap t (t/16) v) := by
  let r := t/16
  have hr : 0<r := by dsimp [r]; positivity
  have hh := mul_le_mul_of_nonneg_left hV hr.le
  have hv' := mul_nonneg hr.le hv
  rw [W.actualPairedPrimitive_four_center_cap ht hv]
  congr 1
  symm
  apply zetaWindowMinusMuPair_zero_extend
    (show t-r*V≤t-r*v by linarith)
    (show t-r*v≤t+r*v by linarith)
    (show t+r*v≤t+r*V by linarith)
    (normalizedCenterCap_continuous t r v)
  · intro y hy
    apply normalizedCenterCap_zero_outside hr
    exact le_trans (by linarith [hy.2]) (neg_le_abs (y-t))
  · intro y hy
    apply normalizedCenterCap_zero_outside hr
    exact le_trans (by linarith [hy.1]) (le_abs_self (y-t))

-- The exact actual five-box observation. No shell approximation and
-- no independent zero-count estimate occurs in this equality.
theorem QuarticFourSignedPolePair.actualPairedFourthFive_eq_fourBoxPair
    {t q h : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (b : ℝ) (hh : 0<h) (hq : 2*h≤q) :
    pairedFourthFive (actualPairedDiscrepancyPrimitive b t 4) q h=
      h^4*W.actualFourBoxPair q h := by
  rw [W.actualPairedFourthFive_base_invariant ht b q h hh.le hq]
  let r := t/16
  let V := q+2*h
  let A := t-r*V
  let B := t+r*V
  let K := normalizedCenterCap t r
  let J := zetaWindowMinusMuPair A B
  have hc (v : ℝ) := normalizedCenterCap_continuous t r v
  have H (v : ℝ) (hv : 0≤v) (hV : v≤V) :
      actualPairedDiscrepancyPrimitive t t 4 v=r^4*J (K v) :=
    W.actualPairedPrimitive_four_common_cap ht hv hV
  have h1 := H (q-2*h) (by linarith) (by dsimp [V]; linarith)
  have h2 := H (q-h) (by linarith) (by dsimp [V]; linarith)
  have h3 := H q (by linarith) (by dsimp [V]; linarith)
  have h4 := H (q+h) (by linarith) (by dsimp [V]; linarith)
  have h5 := H (q+2*h) (by linarith) (by dsimp [V]; linarith)
  let f1 := K (q-2*h)
  let f2 := fun y=>4*K (q-h) y
  let f3 := fun y=>6*K q y
  let f4 := fun y=>4*K (q+h) y
  let f5 := K (q+2*h)
  have hf1 : Continuous f1 := hc _
  have hf2 : Continuous f2 := continuous_const.mul (hc _)
  have hf3 : Continuous f3 := continuous_const.mul (hc _)
  have hf4 : Continuous f4 := continuous_const.mul (hc _)
  have hf5 : Continuous f5 := hc _
  have he : (fun y=>f1 y-f2 y+f3 y-f4 y+f5 y)=
      fun y=>h^4*pairedFourBoxCDF h (q-|y-t|/r) := by
    funext y
    have H := pairedFourthFive_hinge_eq_CDF q (|y-t|/r) h hh.ne'
    simpa only [pairedFourthFive,normalizedCenterCap,K,f1,f2,f3,f4,f5] using H
  have hj : J (fun y=>f1 y-f2 y+f3 y-f4 y+f5 y)=
      J f1-J f2+J f3-J f4+J f5 := by
    dsimp [J]
    rw [zetaWindowMinusMuPair_add _ _ (((hf1.sub hf2).add hf3).sub hf4) hf5,
      zetaWindowMinusMuPair_sub _ _ ((hf1.sub hf2).add hf3) hf4,
      zetaWindowMinusMuPair_add _ _ (hf1.sub hf2) hf3,
      zetaWindowMinusMuPair_sub _ _ hf1 hf2]
  have hcont : Continuous (fun y=>pairedFourBoxCDF h (q-|y-t|/r)) := by
    unfold pairedFourBoxCDF
    fun_prop
  rw [he] at hj
  dsimp [J] at hj
  rw [zetaWindowMinusMuPair_smul _ _ _ hcont] at hj
  dsimp [f1,f2,f3,f4,f5] at hj
  rw [zetaWindowMinusMuPair_smul _ _ _ (hc _),
    zetaWindowMinusMuPair_smul _ _ _ (hc _),
    zetaWindowMinusMuPair_smul _ _ _ (hc _)] at hj
  unfold pairedFourthFive
  rw [h1,h2,h3,h4,h5]
  unfold QuarticFourSignedPolePair.actualFourBoxPair
  dsimp [J,A,B,V,K,r] at *
  linear_combination -(t/16)^4*hj

#print axioms QuarticFourSignedPolePair.actualPairedPrimitive_four_center_cesaro
#print axioms normalizedCenterCap_continuous
#print axioms normalizedCenterCap_eq_physical
#print axioms QuarticFourSignedPolePair.actualPairedPrimitive_four_center_cap
#print axioms normalizedCenterCap_zero_outside
#print axioms QuarticFourSignedPolePair.actualPairedPrimitive_four_common_cap
#print axioms QuarticFourSignedPolePair.actualPairedFourthFive_eq_fourBoxPair



-- Exact smooth-density shell moment. The four-box symmetry removes
-- the constant density contribution; this moment pays the Lipschitz
-- error at order h^2 instead of an O(h) absolute shell charge.
theorem pairedFourBoxCDF_neg_inner {h x : ℝ} (hh : 0<h)
    (hx : 0≤x) (hxh : x≤h) :
    pairedFourBoxCDF h (-x)=((2*h-x)^4-4*(h-x)^4)/(24*h^4) := by
  unfold pairedFourBoxCDF
  rw [max_eq_right (by linarith : 0≤ -x+2*h),
    max_eq_right (by linarith : 0≤ -x+h),
    max_eq_left (by linarith : -x≤0),
    max_eq_left (by linarith : -x-h≤0),
    max_eq_left (by linarith : -x-2*h≤0)]
  ring

theorem pairedFourBoxCDF_neg_outer {h x : ℝ} (hh : 0<h)
    (hx : h≤x) (hxh : x≤2*h) :
    pairedFourBoxCDF h (-x)=(2*h-x)^4/(24*h^4) := by
  unfold pairedFourBoxCDF
  rw [max_eq_right (by linarith : 0≤ -x+2*h),
    max_eq_left (by linarith : -x+h≤0),
    max_eq_left (by linarith : -x≤0),
    max_eq_left (by linarith : -x-h≤0),
    max_eq_left (by linarith : -x-2*h≤0)]
  ring

theorem pairedFourBoxCDF_neg_nonneg {h x : ℝ} (hh : 0<h)
    (hx : 0≤x) (hxh : x≤2*h) :
    0≤pairedFourBoxCDF h (-x) := by
  by_cases H : x≤h
  · rw [pairedFourBoxCDF_neg_inner hh hx H]
    have hp : 0≤h-x := by linarith
    have h2 : 2*(h-x)≤2*h-x := by linarith
    have h4 := pow_le_pow_left₀ (by positivity : 0≤2*(h-x)) h2 4
    apply div_nonneg _ (by positivity)
    nlinarith [pow_nonneg hp 4]
  · rw [pairedFourBoxCDF_neg_outer hh (le_of_not_ge H) hxh]
    positivity

-- Primitive of x*(a-x)^4, with an exact two-term expression.
private theorem pairedBoxMoment_antideriv (a x : ℝ) :
    HasDerivAt (fun v : ℝ=> (a-v)^6/6-a*(a-v)^5/5)
      (x*(a-x)^4) x := by
  have H := ((((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 6).div_const 6).sub
    (((((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 5).const_mul a).div_const 5)
  convert H using 1 <;> ring

theorem pairedFourBoxCDF_half_first_moment {h : ℝ} (hh : 0<h) :
    (∫ x in (0:ℝ)..(2*h),x*pairedFourBoxCDF h (-x))=h^2/12 := by
  let f : ℝ→ℝ := fun x=>x*pairedFourBoxCDF h (-x)
  have hf : Continuous f := by
    dsimp [f,pairedFourBoxCDF]; fun_prop
  have h1 : (∫ x in (0:ℝ)..h,f x)=
      (∫ x in (0:ℝ)..h,x*((2*h-x)^4-4*(h-x)^4))/(24*h^4) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := Set.uIcc_of_le hh.le ▸ hx
    dsimp [f]
    rw [pairedFourBoxCDF_neg_inner hh hx'.1 hx'.2]
    ring
  have h2 : (∫ x in h..(2*h),f x)=
      (∫ x in h..(2*h),x*(2*h-x)^4)/(24*h^4) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := Set.uIcc_of_le (show h≤2*h by linarith) ▸ hx
    dsimp [f]
    rw [pairedFourBoxCDF_neg_outer hh hx'.1 hx'.2]
    ring
  have hp (a L R : ℝ) :
      (∫ x in L..R,x*(a-x)^4)=
      ((a-R)^6/6-a*(a-R)^5/5)-((a-L)^6/6-a*(a-L)^5/5) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _=>pairedBoxMoment_antideriv a x)
      ((by fun_prop : Continuous (fun x : ℝ=>x*(a-x)^4)).intervalIntegrable L R)
  change (∫ x in 0..(2*h),f x)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 h) (hf.intervalIntegrable h (2*h)),h1,h2]
  have he : (fun x : ℝ=>x*((2*h-x)^4-4*(h-x)^4))=
      fun x=>x*(2*h-x)^4-4*(x*(h-x)^4) := by funext x; ring
  rw [he,intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x : ℝ=>x*(2*h-x)^4)).intervalIntegrable 0 h)
      ((by fun_prop : Continuous (fun x : ℝ=>4*(x*(h-x)^4))).intervalIntegrable 0 h),
      intervalIntegral.integral_const_mul,hp,hp,hp]
  field_simp [hh.ne'] <;> ring

-- The complete smooth folded shell correction, after exact reflection,
-- is bounded using the first moment, not the absolute shell mass.
theorem pairedFourBox_signedDensity_shell_bound
    {h M : ℝ} (hh : 0<h) (hM : 0≤M)
    (g : ℝ→ℝ) (hg : Continuous g)
    (hLip : ∀ x∈Set.Icc 0 (2*h),|g x-g (-x)|≤2*M*x) :
    |∫ x in (0:ℝ)..(2*h),pairedFourBoxCDF h (-x)*(g x-g (-x))|≤M*h^2/6 := by
  let f : ℝ→ℝ := fun x=>pairedFourBoxCDF h (-x)
  have hf : Continuous f := by dsimp [f,pairedFourBoxCDF]; fun_prop
  have hi : IntervalIntegrable (fun x=>f x*(g x-g (-x))) volume 0 (2*h) :=
    (hf.mul (hg.sub (hg.comp continuous_neg))).intervalIntegrable _ _
  have hm : IntervalIntegrable (fun x=>2*M*(x*f x)) volume 0 (2*h) :=
    (continuous_const.mul (continuous_id.mul hf)).intervalIntegrable _ _
  change |∫ x in 0..(2*h),f x*(g x-g (-x))|≤_
  calc
    _≤∫ x in 0..(2*h),|f x*(g x-g (-x))| :=
      intervalIntegral.abs_integral_le_integral_abs (by positivity)
    _≤∫ x in 0..(2*h),2*M*(x*f x) := by
      apply intervalIntegral.integral_mono_on (by positivity) hi.abs hm
      intro x hx
      have hx' := Set.uIcc_of_le (show 0≤2*h by positivity) ▸ hx
      have hpos : 0≤f x := pairedFourBoxCDF_neg_nonneg hh hx'.1 hx'.2
      rw [abs_mul,abs_of_nonneg hpos]
      calc
        _≤f x*(2*M*x) := mul_le_mul_of_nonneg_left (hLip x hx') hpos
        _=_ := by ring
    _=_ := by
      rw [intervalIntegral.integral_const_mul]
      dsimp [f]
      rw [pairedFourBoxCDF_half_first_moment hh]
      ring

#print axioms pairedFourBoxCDF_neg_inner
#print axioms pairedFourBoxCDF_neg_outer
#print axioms pairedFourBoxCDF_neg_nonneg
#print axioms pairedFourBoxCDF_half_first_moment
#print axioms pairedFourBox_signedDensity_shell_bound



/-! Signed shell-wave correction. The full-shell error has opposite sign
to the density-coordinate d_h of the preceding section. Cutoff-crossing
shells use the clipped wave, not a full interior Taylor expansion. -/

def pairedShellWaveError (h s : ℝ) (C1 : ℝ→ℝ) : ℝ :=
  ∫ x in (0:ℝ)..(2*h),
    pairedFourBoxCDF h (-x)*(C1 (s-x)-C1 (s+x))

theorem pairedShellWaveError_abs_le
    {h M s : ℝ} (hh : 0<h) (hM : 0≤M)
    (C1 : ℝ→ℝ) (hc : Continuous C1)
    (hLip : ∀ x∈Set.Icc 0 (2*h),|C1 (s+x)-C1 (s-x)|≤2*M*x) :
    |pairedShellWaveError h s C1|≤M*h^2/6 := by
  have H := pairedFourBox_signedDensity_shell_bound hh hM
    (fun x=>C1 (s+x)) (hc.comp (continuous_const.add continuous_id))
    (by intro x hx; simpa only [sub_eq_add_neg] using hLip x hx)
  unfold pairedShellWaveError
  have he : (fun x=>pairedFourBoxCDF h (-x)*(C1 (s-x)-C1 (s+x)))=
      fun x=> -(pairedFourBoxCDF h (-x)*(C1 (s+x)-C1 (s-x))) := by
    funext x; ring
  rw [he,intervalIntegral.integral_neg,abs_neg]
  simpa only [sub_eq_add_neg] using H

-- Exact cubic tail moment; the antiderivative is the polynomial
-- obtained from x^3(a-x)^4 by the substitution v=a-x.
private theorem pairedBoxThirdMoment_antideriv (a x : ℝ) :
    HasDerivAt
      (fun v : ℝ=> -(a^3*(a-v)^5/5-3*a^2*(a-v)^6/6+
        3*a*(a-v)^7/7-(a-v)^8/8))
      (x^3*(a-x)^4) x := by
  have H := (((((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 5).const_mul (a^3)).div_const 5).sub
    (((((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 6).const_mul (3*a^2)).div_const 6)
  have H' := (H.add
    (((((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 7).const_mul (3*a)).div_const 7)).sub
    ((((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 8).div_const 8)
  convert H'.neg using 1 <;> ring

theorem pairedFourBoxCDF_half_third_moment {h : ℝ} (hh : 0<h) :
    (∫ x in (0:ℝ)..(2*h),x^3*pairedFourBoxCDF h (-x))=3*h^4/80 := by
  let f : ℝ→ℝ := fun x=>x^3*pairedFourBoxCDF h (-x)
  have hf : Continuous f := by dsimp [f,pairedFourBoxCDF]; fun_prop
  have h1 : (∫ x in (0:ℝ)..h,f x)=
      (∫ x in (0:ℝ)..h,x^3*((2*h-x)^4-4*(h-x)^4))/(24*h^4) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := Set.uIcc_of_le hh.le ▸ hx
    dsimp [f]
    rw [pairedFourBoxCDF_neg_inner hh hx'.1 hx'.2]
    ring
  have h2 : (∫ x in h..(2*h),f x)=
      (∫ x in h..(2*h),x^3*(2*h-x)^4)/(24*h^4) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := Set.uIcc_of_le (show h≤2*h by linarith) ▸ hx
    dsimp [f]
    rw [pairedFourBoxCDF_neg_outer hh hx'.1 hx'.2]
    ring
  let A (a v : ℝ) := -(a^3*(a-v)^5/5-3*a^2*(a-v)^6/6+
        3*a*(a-v)^7/7-(a-v)^8/8)
  have hp (a L R : ℝ) :
      (∫ x in L..R,x^3*(a-x)^4)=A a R-A a L :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _=>pairedBoxThirdMoment_antideriv a x)
      ((by fun_prop : Continuous (fun x : ℝ=>x^3*(a-x)^4)).intervalIntegrable L R)
  change (∫ x in 0..(2*h),f x)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 h) (hf.intervalIntegrable h (2*h)),h1,h2]
  have he : (fun x : ℝ=>x^3*((2*h-x)^4-4*(h-x)^4))=
      fun x=>x^3*(2*h-x)^4-4*(x^3*(h-x)^4) := by funext x; ring
  rw [he,intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x : ℝ=>x^3*(2*h-x)^4)).intervalIntegrable 0 h)
      ((by fun_prop : Continuous (fun x : ℝ=>4*(x^3*(h-x)^4))).intervalIntegrable 0 h),
      intervalIntegral.integral_const_mul,hp,hp,hp]
  dsimp [A]
  field_simp [hh.ne'] <;> ring

-- This is a scalar consumer of the actual centered cubic Taylor
-- estimate on C'; it does not assume or establish a zeta-source sign.
theorem pairedShellWaveError_fourth_bound
    {h M s d : ℝ} (hh : 0<h) (hM : 0≤M)
    (C1 : ℝ→ℝ) (hc : Continuous C1)
    (hTaylor : ∀ x∈Set.Icc 0 (2*h),
      |C1 (s-x)-C1 (s+x)+2*x*d|≤M*x^3/3) :
    |pairedShellWaveError h s C1+h^2*d/6|≤M*h^4/80 := by
  let f : ℝ→ℝ := fun x=>pairedFourBoxCDF h (-x)
  have hf : Continuous f := by dsimp [f,pairedFourBoxCDF]; fun_prop
  let v : ℝ→ℝ := fun x=>C1 (s-x)-C1 (s+x)
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hx : Continuous (fun x : ℝ=>2*d*(x*f x)) := continuous_const.mul (continuous_id.mul hf)
  have he : (∫ x in (0:ℝ)..(2*h),f x*(v x+2*x*d))=
      pairedShellWaveError h s C1+h^2*d/6 := by
    have H : (fun x=>f x*(v x+2*x*d))=fun x=>f x*v x+2*d*(x*f x) := by
      funext x; ring
    rw [H,intervalIntegral.integral_add ((hf.mul hv).intervalIntegrable _ _)
      (hx.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    unfold pairedShellWaveError
    dsimp [f,v]
    rw [pairedFourBoxCDF_half_first_moment hh]
    ring
  rw [← he]
  have hi : IntervalIntegrable (fun x=>f x*(v x+2*x*d)) volume 0 (2*h) :=
    (by fun_prop : Continuous (fun x=>f x*(v x+2*x*d))).intervalIntegrable _ _
  have hm : IntervalIntegrable (fun x=>M/3*(x^3*f x)) volume 0 (2*h) :=
    (by fun_prop : Continuous (fun x=>M/3*(x^3*f x))).intervalIntegrable _ _
  calc
    _≤∫ x in 0..(2*h),|f x*(v x+2*x*d)| :=
      intervalIntegral.abs_integral_le_integral_abs (by positivity)
    _≤∫ x in 0..(2*h),M/3*(x^3*f x) := by
      apply intervalIntegral.integral_mono_on (by positivity) hi.abs hm
      intro x hx'
      have hx'' := Set.uIcc_of_le (show 0≤2*h by positivity) ▸ hx'
      have hpos : 0≤f x := pairedFourBoxCDF_neg_nonneg hh hx''.1 hx''.2
      rw [abs_mul,abs_of_nonneg hpos]
      have H := mul_le_mul_of_nonneg_left (hTaylor x hx'') hpos
      dsimp [v] at *
      nlinarith only [H]
    _=_ := by
      rw [intervalIntegral.integral_const_mul]
      dsimp [f]
      rw [pairedFourBoxCDF_half_third_moment hh]
      ring

theorem pairedShellWaveError_two_width
    {h M d e1 e2 : ℝ}
    (H1 : |e1+h^2*d/6|≤M*h^4/80)
    (H2 : |e2+(h/2)^2*d/6|≤M*(h/2)^4/80) :
    |(4*e2-e1)/3|≤M*h^4/192 := by
  have he : 4*e2-e1=4*(e2+(h/2)^2*d/6)-(e1+h^2*d/6) := by ring
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),he]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).2
  have H := abs_sub (4*(e2+(h/2)^2*d/6)) (e1+h^2*d/6)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at H
  linarith

#print axioms pairedShellWaveError_abs_le
#print axioms pairedFourBoxCDF_half_third_moment
#print axioms pairedShellWaveError_fourth_bound
#print axioms pairedShellWaveError_two_width



/-! Collapse the actual fifth-interior cap to the original wave plus
four endpoint jets. The finite interval is deliberately retained. -/

def compactCosineCapJet (P : ℝ→ℝ) (q s : ℝ) : ℝ :=
  compactCosineTransform P q
    -compactCosineD1 P q*(q-s)
    +compactCosineD2 P q*(q-s)^2/2
    -compactCosineD3 P q*(q-s)^3/6
    +compactCosineD4 P q*(q-s)^4/24

theorem compactCosineCapJet_deriv {P : ℝ→ℝ}
    (hp : Continuous P) (hc : HasCompactSupport P) (q s : ℝ) :
    HasDerivAt (fun x=>compactCosineCapJet P x s)
      (compactCosineD5 P q*(q-s)^4/24) q := by
  let D := (hasDerivAt_id q).sub_const s
  have h0 := compactCosineTransform_hasDerivAt hp hc q
  have h1 := (compactCosineD1_deriv hp hc q).mul D
  have h2 := ((compactCosineD2_deriv hp hc q).mul (D.pow 2)).div_const 2
  have h3 := ((compactCosineD3_deriv hp hc q).mul (D.pow 3)).div_const 6
  have h4 := ((compactCosineD4_deriv hp hc q).mul (D.pow 4)).div_const 24
  unfold compactCosineCapJet
  convert (((h0.sub h1).add h2).sub h3).add h4 using 1 <;> ring

theorem compactCosineCapJet_self (P : ℝ→ℝ) (s : ℝ) :
    compactCosineCapJet P s s=compactCosineTransform P s := by
  simp [compactCosineCapJet]

theorem compactCosineFifth_cap_eq_jet
    {P : ℝ→ℝ} (hp : Continuous P) (hc : HasCompactSupport P)
    {a Q s : ℝ} (haQ : a≤Q) (hs : s≤Q) :
    (∫ q in a..Q,compactCosineD5 P q*(max 0 (q-s))^4/24)=
      compactCosineCapJet P Q s-compactCosineCapJet P (max a s) s := by
  have hi (L R : ℝ) :
      IntervalIntegrable (fun q=>compactCosineD5 P q*(max 0 (q-s))^4/24)
        volume L R :=
    (((compactCosineD5_continuous hp hc).mul
      ((continuous_const.max (continuous_id.sub continuous_const)).pow 4)).div_const 24).intervalIntegrable _ _
  have H (L : ℝ) :
      (∫ q in L..Q,compactCosineD5 P q*(q-s)^4/24)=
        compactCosineCapJet P Q s-compactCosineCapJet P L s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun q _=>compactCosineCapJet_deriv hp hc q s)
      (((compactCosineD5_continuous hp hc).mul
        ((continuous_id.sub continuous_const).pow 4)).div_const 24).intervalIntegrable _ _
  by_cases h : s≤a
  · rw [max_eq_left h,← H a]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [max_eq_right (sub_nonneg.mpr (h.trans (Set.uIcc_of_le haQ ▸ hq).1))]
  · have has : a≤s := le_of_not_ge h
    rw [max_eq_right has,← H s,
      ← intervalIntegral.integral_add_adjacent_intervals (hi a s) (hi s Q)]
    have hz : (∫ q in a..s,compactCosineD5 P q*(max 0 (q-s))^4/24)=0 := by
      calc
        _=∫ q in a..s,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro q hq
          rw [max_eq_left (sub_nonpos.mpr (Set.uIcc_of_le has ▸ hq).2)]
          ring
        _=0 := by simp
    rw [hz,zero_add]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [max_eq_right (sub_nonneg.mpr (Set.uIcc_of_le hs ▸ hq).1)]

theorem QuarticFourSignedPolePair.actualFifthAtomCap_eq_waveJet
    {t : ℝ} (W : QuarticFourSignedPolePair t) {a Q s : ℝ}
    (haQ : a≤Q) (hs : s≤Q) :
    (∫ q in a..Q,
      compactCosineD5 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
        (max 0 (q-s))^4/24)=
      compactCosineCapJet (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) Q s-
      compactCosineCapJet (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) (max a s) s :=
  compactCosineFifth_cap_eq_jet
    (quarticFourSignedPoleCombinedProfile_continuous W.Rpos)
    (quarticFourSignedPoleCombinedProfile_compact W.Rpos) haQ hs

#print axioms compactCosineCapJet_deriv
#print axioms compactCosineCapJet_self
#print axioms compactCosineFifth_cap_eq_jet
#print axioms QuarticFourSignedPolePair.actualFifthAtomCap_eq_waveJet



-- Full interior shell adjoint using only two polynomial pieces.
-- The two primitive values at h match exactly, so their boundary
-- terms cancel before any norm is taken.
def pairedFourBoxTailInner (h x : ℝ) : ℝ :=
  ((2*h-x)^4-4*(h-x)^4)/(24*h^4)

def pairedFourBoxTailOuter (h x : ℝ) : ℝ :=
  (2*h-x)^4/(24*h^4)

def pairedFourBoxDensityInner (h x : ℝ) : ℝ :=
  ((2*h-x)^3-4*(h-x)^3)/(6*h^4)

def pairedFourBoxDensityOuter (h x : ℝ) : ℝ :=
  (2*h-x)^3/(6*h^4)

theorem pairedFourBoxTailInner_deriv (h x : ℝ) :
    HasDerivAt (pairedFourBoxTailInner h) (-pairedFourBoxDensityInner h x) x := by
  have d1 := (((hasDerivAt_const x (2*h)).sub (hasDerivAt_id x)).pow 4)
  have d2 := (((hasDerivAt_const x h).sub (hasDerivAt_id x)).pow 4).const_mul 4
  unfold pairedFourBoxTailInner pairedFourBoxDensityInner
  convert (d1.sub d2).div_const (24*h^4) using 1 <;> ring

theorem pairedFourBoxTailOuter_deriv (h x : ℝ) :
    HasDerivAt (pairedFourBoxTailOuter h) (-pairedFourBoxDensityOuter h x) x := by
  have d := (((hasDerivAt_const x (2*h)).sub (hasDerivAt_id x)).pow 4)
  unfold pairedFourBoxTailOuter pairedFourBoxDensityOuter
  convert d.div_const (24*h^4) using 1 <;> ring

theorem pairedFourBoxTail_endpoints {h : ℝ} (hh : 0<h) :
    pairedFourBoxTailInner h 0=1/2 ∧
    pairedFourBoxTailInner h h=pairedFourBoxTailOuter h h ∧
    pairedFourBoxTailOuter h (2*h)=0 := by
  unfold pairedFourBoxTailInner pairedFourBoxTailOuter
  constructor
  · field_simp [hh.ne'] <;> ring
  · constructor <;> ring

theorem pairedShellWaveError_eq_waveAverage
    {h s : ℝ} (hh : 0<h) (C C1 : ℝ→ℝ)
    (hd : ∀ x,HasDerivAt C (C1 x) x) (hc1 : Continuous C1) :
    pairedShellWaveError h s C1=
      C s-
      ((∫ x in (0:ℝ)..h,pairedFourBoxDensityInner h x*(C (s-x)+C (s+x)))+
       (∫ x in h..(2*h),pairedFourBoxDensityOuter h x*(C (s-x)+C (s+x)))) := by
  let V : ℝ→ℝ := fun x=>C (s-x)+C (s+x)
  let V1 : ℝ→ℝ := fun x=>C1 (s+x)-C1 (s-x)
  have hdV (x : ℝ) : HasDerivAt V (V1 x) x := by
    have hL := (hd (s-x)).comp x ((hasDerivAt_const x s).sub (hasDerivAt_id x))
    have hR := (hd (s+x)).comp x ((hasDerivAt_const x s).add (hasDerivAt_id x))
    dsimp [V,V1]
    convert hL.add hR using 1 <;> ring
  have hcV : Continuous V := continuous_iff_continuousAt.2 fun x=>(hdV x).continuousAt
  have hcV1 : Continuous V1 := by dsimp [V1]; fun_prop
  let H := pairedFourBoxTailInner h
  let K := pairedFourBoxTailOuter h
  let B := pairedFourBoxDensityInner h
  let D := pairedFourBoxDensityOuter h
  have hH : Continuous H := by dsimp [H,pairedFourBoxTailInner]; fun_prop
  have hK : Continuous K := by dsimp [K,pairedFourBoxTailOuter]; fun_prop
  have hB : Continuous B := by dsimp [B,pairedFourBoxDensityInner]; fun_prop
  have hD : Continuous D := by dsimp [D,pairedFourBoxDensityOuter]; fun_prop
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=H) (v:=V) (u':=fun x=> -B x) (v':=V1)
    (a:=(0:ℝ)) (b:=h)
    (fun x _=>pairedFourBoxTailInner_deriv h x)
    (fun x _=>hdV x)
    (hB.neg.intervalIntegrable _ _) (hcV1.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=K) (v:=V) (u':=fun x=> -D x) (v':=V1)
    (a:=h) (b:=2*h)
    (fun x _=>pairedFourBoxTailOuter_deriv h x)
    (fun x _=>hdV x)
    (hD.neg.intervalIntegrable _ _) (hcV1.intervalIntegrable _ _)
  have hf : Continuous (fun x=>pairedFourBoxCDF h (-x)*(C1 (s-x)-C1 (s+x))) := by
    unfold pairedFourBoxCDF
    fun_prop
  have hi1 : (∫ x in (0:ℝ)..h,pairedFourBoxCDF h (-x)*(C1 (s-x)-C1 (s+x)))=
      -(∫ x in (0:ℝ)..h,H x*V1 x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := Set.uIcc_of_le hh.le ▸ hx
    rw [pairedFourBoxCDF_neg_inner hh hx'.1 hx'.2]
    dsimp [H,V1,pairedFourBoxTailInner]
    ring
  have hi2 : (∫ x in h..(2*h),pairedFourBoxCDF h (-x)*(C1 (s-x)-C1 (s+x)))=
      -(∫ x in h..(2*h),K x*V1 x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := Set.uIcc_of_le (show h≤2*h by linarith) ▸ hx
    rw [pairedFourBoxCDF_neg_outer hh hx'.1 hx'.2]
    dsimp [K,V1,pairedFourBoxTailOuter]
    ring
  unfold pairedShellWaveError
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 h) (hf.intervalIntegrable h (2*h)),hi1,hi2]
  simp only [neg_mul,intervalIntegral.integral_neg] at h1 h2
  obtain ⟨ha,hb,hc⟩ := pairedFourBoxTail_endpoints hh
  change H 0=1/2 at ha
  change H h=K h at hb
  change K (2*h)=0 at hc
  rw [ha,hb] at h1
  rw [hc,zero_mul] at h2
  have hv0 : V 0=2*C s := by dsimp [V]; rw [sub_zero,add_zero]; ring
  rw [hv0] at h1
  change _=C s-((∫ x in 0..h,B x*V x)+(∫ x in h..(2*h),D x*V x))
  linarith only [h1,h2]

theorem QuarticFourSignedPolePair.actualShellWaveError_eq_waveAverage
    {t : ℝ} (W : QuarticFourSignedPolePair t) {h : ℝ} (hh : 0<h) (s : ℝ) :
    let P := quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t
    let C := compactCosineTransform P
    pairedShellWaveError h s (compactCosineD1 P)=
      C s-
      ((∫ x in (0:ℝ)..h,pairedFourBoxDensityInner h x*(C (s-x)+C (s+x)))+
       (∫ x in h..(2*h),pairedFourBoxDensityOuter h x*(C (s-x)+C (s+x)))) := by
  dsimp only
  exact pairedShellWaveError_eq_waveAverage hh _ _
    (compactCosineTransform_hasDerivAt
      (quarticFourSignedPoleCombinedProfile_continuous W.Rpos)
      (quarticFourSignedPoleCombinedProfile_compact W.Rpos))
    (compactCosineD1_continuous
      (quarticFourSignedPoleCombinedProfile_continuous W.Rpos)
      (quarticFourSignedPoleCombinedProfile_compact W.Rpos))

#print axioms pairedFourBoxTailInner_deriv
#print axioms pairedFourBoxTailOuter_deriv
#print axioms pairedFourBoxTail_endpoints
#print axioms pairedShellWaveError_eq_waveAverage
#print axioms QuarticFourSignedPolePair.actualShellWaveError_eq_waveAverage



/-! The complete actual fifth interior, not a single atom. The common
window cap is zero on each newly admitted endpoint; the only interchange
is the already explicit finite atom/compact rectangle calculation. -/

def QuarticFourSignedPolePair.actualFifthJetTest
    {t : ℝ} (W : QuarticFourSignedPolePair t) (a Q y : ℝ) : ℝ :=
  let P := quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t
  let s := |y-t|/(t/16)
  compactCosineCapJet P Q s-compactCosineCapJet P (max a s) s

theorem QuarticFourSignedPolePair.actualFifthInterior_eq_jetPair
    {t a Q : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (ha : 0≤a) (haQ : a≤Q) :
    (∫ q in a..Q,
      compactCosineD5 (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) q*
        actualPairedDiscrepancyPrimitive t t 4 q)=
      (t/16)^4*zetaWindowMinusMuPair (t-(t/16)*Q) (t+(t/16)*Q)
        (W.actualFifthJetTest a Q) := by
  let r := t/16
  let P := quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t
  let A := t-r*Q
  let B := t+r*Q
  let F : ℝ→ℝ→ℝ := fun q y=>compactCosineD5 P q*normalizedCenterCap t r q y
  have hr : 0<r := by dsimp [r]; positivity
  have hAB : A≤B := by dsimp [A,B]; nlinarith [mul_nonneg hr.le (ha.trans haQ)]
  have hP := quarticFourSignedPoleCombinedProfile_continuous W.Rpos
  have hPc := quarticFourSignedPoleCombinedProfile_compact W.Rpos
  have hF : Continuous (Function.uncurry F) := by
    dsimp [F,normalizedCenterCap,Function.uncurry]
    exact ((compactCosineD5_continuous hP hPc).comp continuous_fst).mul (by fun_prop)
  have H :
      (∫ q in a..Q,compactCosineD5 P q*actualPairedDiscrepancyPrimitive t t 4 q)=
        ∫ q in a..Q,r^4*zetaWindowMinusMuPair A B (F q) := by
    apply intervalIntegral.integral_congr
    intro q hq
    have hq' := Set.uIcc_of_le haQ ▸ hq
    rw [W.actualPairedPrimitive_four_common_cap ht (ha.trans hq'.1) hq'.2]
    dsimp [F,A,B,r]
    rw [zetaWindowMinusMuPair_smul _ _ _ (normalizedCenterCap_continuous _ _ _)]
    ring
  change _=r^4*zetaWindowMinusMuPair A B _
  rw [H,intervalIntegral.integral_const_mul,
    zetaWindowMinusMuPair_intervalIntegral_swap haQ hAB F hF]
  congr 1
  apply zetaWindowMinusMuPair_congr_Icc hAB
  intro y hy
  have hs : |y-t|/r≤Q := by
    apply (div_le_iff₀ hr).2
    rw [abs_le]
    exact ⟨by dsimp [A] at hy; linarith [hy.1],
      by dsimp [B] at hy; linarith [hy.2]⟩
  unfold QuarticFourSignedPolePair.actualFifthJetTest
  have H' := W.actualFifthAtomCap_eq_waveJet (s:=|y-t|/r) haQ hs
  have hE : (fun q=>F q y)=fun q=>compactCosineD5 P q*(max 0 (q-|y-t|/r))^4/24 := by
    funext q
    dsimp [F,normalizedCenterCap]
    ring
  rw [hE]
  exact H'

theorem QuarticFourSignedPolePair.actualFifthInteriorAt_eq_jetPair
    {t : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t)
    (n : ℕ) (hn : quarticSignedPoleCanonicalPhysicalHalfWidth t≤(n:ℝ)) :
    W.actualFifthInteriorAt n=
      (t/16)^4*zetaWindowMinusMuPair (t-(n:ℝ)) (t+(n:ℝ))
        (W.actualFifthJetTest quarticSignedPoleCanonicalLocalRadius ((n:ℝ)/(t/16))) := by
  have hr : 0<t/16 := by positivity
  have hQ : quarticSignedPoleCanonicalLocalRadius≤(n:ℝ)/(t/16) := by
    rw [le_div_iff₀ hr]
    unfold quarticSignedPoleCanonicalPhysicalHalfWidth at hn
    exact hn
  unfold QuarticFourSignedPolePair.actualFifthInteriorAt
  rw [W.actualFifthInterior_eq_jetPair ht quarticSignedPoleCanonicalLocalRadius_pos.le hQ]
  rw [mul_div_cancel₀ _ hr.ne']

-- Direct original local cutoff correction: the lower jet is exactly
-- the wave on its outer carrier, not a new density approximation.
theorem QuarticFourSignedPolePair.actualFifthJetTest_outer
    {t : ℝ} (W : QuarticFourSignedPolePair t) {a Q y : ℝ}
    (h : a≤|y-t|/(t/16)) :
    W.actualFifthJetTest a Q y=
      compactCosineCapJet (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t)
        Q (|y-t|/(t/16))-
      compactCosineTransform (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t)
        (|y-t|/(t/16)) := by
  unfold QuarticFourSignedPolePair.actualFifthJetTest
  rw [max_eq_right h,compactCosineCapJet_self]

#print axioms QuarticFourSignedPolePair.actualFifthInterior_eq_jetPair
#print axioms QuarticFourSignedPolePair.actualFifthInteriorAt_eq_jetPair
#print axioms QuarticFourSignedPolePair.actualFifthJetTest_outer



-- The actual upper jet is a radial polynomial. Keep the signed
-- discrepancy in Abel form instead of applying total zero mass.
def compactCosineCapJetRadialD (P : ℝ→ℝ) (Q s : ℝ) : ℝ :=
  compactCosineD1 P Q-compactCosineD2 P Q*(Q-s)+
  compactCosineD3 P Q*(Q-s)^2/2-compactCosineD4 P Q*(Q-s)^3/6

theorem compactCosineCapJet_radial_deriv (P : ℝ→ℝ) (Q s : ℝ) :
    HasDerivAt (compactCosineCapJet P Q) (compactCosineCapJetRadialD P Q s) s := by
  let d := (hasDerivAt_const s Q).sub (hasDerivAt_id s)
  have h1 := d.const_mul (compactCosineD1 P Q)
  have h2 := ((d.pow 2).const_mul (compactCosineD2 P Q)).div_const 2
  have h3 := ((d.pow 3).const_mul (compactCosineD3 P Q)).div_const 6
  have h4 := ((d.pow 4).const_mul (compactCosineD4 P Q)).div_const 24
  unfold compactCosineCapJet compactCosineCapJetRadialD
  convert ((((hasDerivAt_const s (compactCosineTransform P Q)).sub h1).add h2).sub h3).add h4 using 1 <;> ring

-- Direct two-wing specialization of the existing signed Abel theorem.
-- The split at t retains the central atom in the left half-open window.
theorem zetaWindowMinusMuPair_foldedAbel
    {t r Q : ℝ} (hr : 0<r) (hQ : 0≤Q)
    (f d : ℝ→ℝ) (hf : ∀ s,HasDerivAt f (d s) s) (hd : Continuous d) :
    zetaWindowMinusMuPair (t-r*Q) (t+r*Q) (fun y=>f (|y-t|/r))=
      f Q*zetaMuCumulativeDiscrepancy (t-r*Q) (t+r*Q)-
      ∫ s in 0..Q,d s*zetaMuCumulativeDiscrepancy (t-r*s) (t+r*s) := by
  let A := t-r*Q
  let B := t+r*Q
  let D := zetaMuCumulativeDiscrepancy
  let L : ℝ→ℝ := fun y=>f ((t-y)/r)
  let R : ℝ→ℝ := fun y=>f ((y-t)/r)
  let dl : ℝ→ℝ := fun y=>d ((t-y)/r)*(-1/r)
  let dr : ℝ→ℝ := fun y=>d ((y-t)/r)*(1/r)
  have hAT : A≤t := by dsimp [A]; nlinarith [mul_nonneg hr.le hQ]
  have hTB : t≤B := by dsimp [B]; nlinarith [mul_nonneg hr.le hQ]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s=>(hf s).continuousAt
  have hc : Continuous (fun y:ℝ=>f (|y-t|/r)) := hfc.comp (by fun_prop)
  have hL (y : ℝ) : HasDerivAt L (dl y) y := by
    have h := ((hasDerivAt_const y t).sub (hasDerivAt_id y)).div_const r
    simpa [L,dl] using (hf ((t-y)/r)).comp y h
  have hR (y : ℝ) : HasDerivAt R (dr y) y := by
    have h := ((hasDerivAt_id y).sub_const t).div_const r
    simpa [R,dr] using (hf ((y-t)/r)).comp y h
  have hdL : Continuous dl := by dsimp [dl]; fun_prop
  have hdR : Continuous dr := by dsimp [dr]; fun_prop
  have HL := zetaWindowMinusMuPair_eq_discrepancyAbel hAT
    (fun y _=>hL y) (hdL.intervalIntegrable A t)
  have HR := zetaWindowMinusMuPair_eq_discrepancyAbel hTB
    (fun y _=>hR y) (hdR.intervalIntegrable t B)
  have eL : L t=f 0 := by simp [L]
  have eR : R B=f Q := by
    dsimp [R,B]
    rw [show (t+r*Q-t)/r=Q by field_simp [hr.ne'] <;> ring]
  rw [eL] at HL
  rw [eR] at HR
  have hleft : (∫ y in A..t,dl y*D A y)=
      -(∫ s in 0..Q,d s*D A (t-r*s)) := by
    let g : ℝ→ℝ := fun y=>dl y*D A y
    have H := intervalIntegral.smul_integral_comp_add_mul (f:=g) (a:=0) (b:=Q) (-r) t
    simp only [smul_eq_mul,mul_zero,add_zero,neg_mul,← sub_eq_add_neg] at H
    have he : (fun s=>g (t-r*s))=fun s=> (-1/r)*(d s*D A (t-r*s)) := by
      funext s
      dsimp [g,dl]
      rw [show (t-(t-r*s))/r=s by field_simp [hr.ne'] <;> ring]
      ring
    rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_symm t A] at H
    change _=_
    dsimp [g,A] at H ⊢
    field_simp [hr.ne'] at H
    linarith
  have hright : (∫ y in t..B,dr y*D t y)=
      ∫ s in 0..Q,d s*D t (t+r*s) := by
    let g : ℝ→ℝ := fun y=>dr y*D t y
    have H := intervalIntegral.smul_integral_comp_add_mul (f:=g) (a:=0) (b:=Q) r t
    simp only [smul_eq_mul,mul_zero,add_zero] at H
    have he : (fun s=>g (t+r*s))=fun s=> (1/r)*(d s*D t (t+r*s)) := by
      funext s
      dsimp [g,dr]
      rw [show (t+r*s-t)/r=s by field_simp [hr.ne'] <;> ring]
      ring
    rw [he,intervalIntegral.integral_const_mul] at H
    dsimp [g,B] at H ⊢
    field_simp [hr.ne'] at H
    linarith
  have hprod {a b : ℝ} (hab : a≤b) {v : ℝ→ℝ}
      (hv : IntervalIntegrable v volume a b) :
      IntervalIntegrable (fun y=>v y*D a y) volume a b := by
    dsimp [D]
    unfold zetaMuCumulativeDiscrepancy
    simpa only [mul_sub] using
      (phi_mul_Ncount_intervalIntegrable hab hv).sub
        (phi_mul_zetaMuPrimitive_intervalIntegrable hv)
  have hAffine (c : ℝ) (hc : c≠0) {g : ℝ→ℝ}
      (hg : IntervalIntegrable g volume t (t+c*Q)) :
      IntervalIntegrable (fun s=>g (t+c*s)) volume 0 Q := by
    have H := (hg.comp_add_left t).comp_mul_left (c:=c)
    have he : (t+c*Q-t)/c=Q := by field_simp [hc] <;> ring
    simpa only [sub_self,zero_div,he] using H
  have hlInt : IntervalIntegrable (fun s=>d s*D A (t-r*s)) volume 0 Q := by
    let g : ℝ→ℝ := fun y=>d ((t-y)/r)*D A y
    have hg : IntervalIntegrable g volume A t :=
      hprod hAT ((hd.comp (by fun_prop)).intervalIntegrable _ _)
    have H := hAffine (-r) (neg_ne_zero.mpr hr.ne')
      (by simpa only [neg_mul,← sub_eq_add_neg,A] using hg.symm)
    apply H.congr_ae
    filter_upwards with s
    dsimp [g]
    rw [neg_mul,← sub_eq_add_neg,show (t-(t-r*s))/r=s by field_simp [hr.ne'] <;> ring]
  have hrInt : IntervalIntegrable (fun s=>d s*D t (t+r*s)) volume 0 Q := by
    let g : ℝ→ℝ := fun y=>d ((y-t)/r)*D t y
    have hg : IntervalIntegrable g volume t B :=
      hprod hTB ((hd.comp (by fun_prop)).intervalIntegrable _ _)
    have H := hAffine r hr.ne' hg
    apply H.congr_ae
    filter_upwards with s
    dsimp [g]
    rw [show (t+r*s-t)/r=s by field_simp [hr.ne'] <;> ring]
  have hdI := hd.intervalIntegrable 0 Q
  have hconst := hdI.mul_const (D A t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _=>hf s) hdI
  have he : (∫ s in 0..Q,d s*D (t-r*s) (t+r*s))=
      (f Q-f 0)*D A t-(∫ s in 0..Q,d s*D A (t-r*s))+
      (∫ s in 0..Q,d s*D t (t+r*s)) := by
    rw [← hFTC,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hconst hlInt,
      ← intervalIntegral.integral_add (hconst.sub hlInt) hrInt]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := Set.uIcc_of_le hQ ▸ hs
    have hA : A≤t-r*s := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_left hs'.2 hr.le]
    have hT : t-r*s≤t := by nlinarith [mul_nonneg hr.le hs'.1]
    have hB : t≤t+r*s := by nlinarith [mul_nonneg hr.le hs'.1]
    have e1 := zetaMuCumulativeDiscrepancy_add hA hT
    have e2 := zetaMuCumulativeDiscrepancy_add hT hB
    dsimp [D]
    rw [e2,e1]
    ring
  change zetaWindowMinusMuPair A B _=_
  rw [zetaWindowMinusMuPair_split hAT hTB hc,
    zetaWindowMinusMuPair_congr_Icc hAT
      (psi:=L) (by intro y hy; dsimp [L]; rw [abs_of_nonpos (by linarith [hy.2])]; congr 2 <;> ring),
    zetaWindowMinusMuPair_congr_Icc hTB
      (psi:=R) (by intro y hy; dsimp [R]; rw [abs_of_nonneg (by linarith [hy.1])]),
    HL,HR,hleft,hright,he,zetaMuCumulativeDiscrepancy_add hAT hTB]
  ring

theorem QuarticFourSignedPolePair.actualUpperJetPair_eq_signedAbel
    {t Q : ℝ} (ht : 0<t) (W : QuarticFourSignedPolePair t) (hQ : 0≤Q) :
    let P := quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t
    let r := t/16
    r^4*zetaWindowMinusMuPair (t-r*Q) (t+r*Q)
      (fun y=>compactCosineCapJet P Q (|y-t|/r))=
      compactCosineTransform P Q*W.quarticScaleSymmetricWindowDiscrepancy Q-
        ∫ s in 0..Q,compactCosineCapJetRadialD P Q s*
          W.quarticScaleSymmetricWindowDiscrepancy s := by
  dsimp only
  rw [zetaWindowMinusMuPair_foldedAbel (by positivity : 0<t/16) hQ _ _
    (compactCosineCapJet_radial_deriv _ Q)
    (by unfold compactCosineCapJetRadialD; fun_prop),compactCosineCapJet_self]
  unfold QuarticFourSignedPolePair.quarticScaleSymmetricWindowDiscrepancy
  have he : (fun s=>compactCosineCapJetRadialD
      (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) Q s*
      ((t/16)^4*zetaMuCumulativeDiscrepancy (t-(t/16)*s) (t+(t/16)*s)))=
      fun s=>(t/16)^4*(compactCosineCapJetRadialD
      (quarticFourSignedPoleCombinedProfile W.R W.muHalf W.muTwo t) Q s*
      zetaMuCumulativeDiscrepancy (t-(t/16)*s) (t+(t/16)*s)) := by
    funext s; ring
  rw [he,intervalIntegral.integral_const_mul]
  ring

#print axioms compactCosineCapJet_radial_deriv
#print axioms zetaWindowMinusMuPair_foldedAbel
#print axioms QuarticFourSignedPolePair.actualUpperJetPair_eq_signedAbel

end Synthesis
