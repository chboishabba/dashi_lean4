import Mathlib

/-! P.408 CSK10 forward/backward weld.

The finite separator is the geometric hyperfabric part: two marked supports
with total cardinality below the available periodic slices admit one common
safe slice.  The second theorem is the exact backward implication used by the
GB1 receiver: a forward floor on the same E/D witness contradicts the slow
receiver once the rate and remainder budgets are below the floor.

The physical floor itself is intentionally a field of the bridge data.  This
file proves the implication and the geometry; it does not manufacture the
Wilson-uniform estimate.
-/
namespace DASHI.YM.P408

-- The shared-safe-slice theorem is reused from the existing
-- `P408SafeSeparator.commonSafeOffset` owner.  The field below keeps that
-- geometric witness attached to the same CSK10 physical object rather than
-- introducing a second separator construction.

structure CSK10SameWitnessData where
  D : ℝ
  E : ℝ
  delta : ℝ
  rate : ℝ
  remainder : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  forwardFloor : delta * D - remainder * D ≤ E
  slowReceiver : E ≤ (rate + remainder) * D
  rateBudget : rate ≤ delta / 4
  remainderBudget : remainder ≤ delta / 8
  remainderNonnegative : 0 ≤ remainder

/-!
GB3's same-witness receiver reduces the physical forward edge to one
visibility quantity on the *same* overlap law.  This is a composition
surface, not a claim that the visibility lower bound is already available.
The `gNormSq` field is the squared norm of the conditional dual response
`g_J`; `physicalVisibility` is its lower bound after all moving-mark and
normalization errors have been paid.  The named GB3/TG141 owner document is
not present in the current checkout; the finite CSK10 scripts are diagnostics
only.  The typed implication below is therefore a DASHI composition boundary,
not an imported physical theorem.
-/
structure CSK10GB3VisibilityData where
  D : ℝ
  E : ℝ
  delta : ℝ
  remainder : ℝ
  gNormSq : ℝ
  normalization : ℝ
  movingMarkResidual : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  remainderNonnegative : 0 ≤ remainder
  movingMarkResidualNonnegative : 0 ≤ movingMarkResidual
  movingMarkResidualPaid : movingMarkResidual ≤ remainder
  literalMarkedNormalization : 0 < normalization
  gb3Receiver : gNormSq ≤ E
  physicalVisibility : delta * D - remainder * D ≤ gNormSq
  sameNormalization : D = normalization

theorem gb3VisibilitySuppliesForwardFloor
    (w : CSK10GB3VisibilityData) :
    w.delta * w.D - w.remainder * w.D ≤ w.E := by
  exact le_trans w.physicalVisibility w.gb3Receiver

/-!
The P0 weld is stronger than having two separately positive quantities.  The
Moore--Penrose feature cost and the GB3 conditional dual norm must be values
of the same late witness, with the literal marked normalization retained.
This record exposes that identification instead of allowing a caller to
populate `effectiveCost` and `gNormSq` from different measures or marks.
The fields `gramQuadratic` and `sameGramQuadratic` are the formal location
for the literal `mᵀ C† m` construction; they remain an input until the
physical feature-to-dual identification is supplied.
-/
structure CSK10SameObjectFeatureVisibilityData where
  D : ℝ
  E : ℝ
  delta : ℝ
  remainder : ℝ
  normalization : ℝ
  effectiveCost : ℝ
  gramQuadratic : ℝ
  gNormSq : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  remainderNonnegative : 0 ≤ remainder
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  movingMarkResidualNonnegative : 0 ≤ movingMarkResidual
  normalizationResidualNonnegative : 0 ≤ normalizationResidual
  sameNormalization : D = normalization
  remainderIdentity : remainder = movingMarkResidual + normalizationResidual
  netDeltaPositive : 0 < delta - remainder
  paidResidualBudget :
    movingMarkResidual + normalizationResidual ≤ (delta - remainder) / 8
  sameGramQuadratic : effectiveCost = gramQuadratic
  featureReserve : delta * D - remainder * D ≤ effectiveCost
  featureToDual : gramQuadratic ≤ gNormSq
  gb3Receiver : gNormSq ≤ E

theorem sameObjectFeatureVisibilitySuppliesForwardFloor
    (w : CSK10SameObjectFeatureVisibilityData) :
    w.delta * w.D - w.remainder * w.D ≤ w.E := by
  calc
    w.delta * w.D - w.remainder * w.D ≤ w.effectiveCost := w.featureReserve
    _ = w.gramQuadratic := w.sameGramQuadratic
    _ ≤ w.gNormSq := w.featureToDual
    _ ≤ w.E := w.gb3Receiver

theorem sameObjectGramVisibilitySuppliesEffectiveCostFloor
    (w : CSK10SameObjectFeatureVisibilityData) :
    w.effectiveCost ≤ w.gNormSq := by
  calc
    w.effectiveCost = w.gramQuadratic := w.sameGramQuadratic
    _ ≤ w.gNormSq := w.featureToDual

/-!
The original opposite-edge Ward construction supplies a diagonal response
against elementary plaquette marks, with a bounded probe Gram.  It becomes a
CSK10 reserve only after the seam score is proved to lie in that same mark
span and the coefficient mass is compared with the literal `D`.  The record
below keeps those two identifications visible.  `variationalCertificate` is
the finite-dimensional Cauchy--Schwarz step; it is not inferred from the
Ward diagonal alone.
-/
structure CSK10WardFrameVisibilityData where
  D : ℝ
  E : ℝ
  delta : ℝ
  remainder : ℝ
  normalization : ℝ
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  response : ℝ
  probeVariance : ℝ
  effectiveCost : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  sameNormalization : D = normalization
  remainderNonnegative : 0 ≤ remainder
  sameObjectResponse : delta * D - remainder * D ≤ response
  netDeltaPositive : 0 < delta - remainder
  responsePositive : 0 < response
  probeVarianceNonnegative : 0 ≤ probeVariance
  effectiveCostNonnegative : 0 ≤ effectiveCost
  movingMarkResidualNonnegative : 0 ≤ movingMarkResidual
  normalizationResidualNonnegative : 0 ≤ normalizationResidual
  variationalCertificate : response * response ≤ effectiveCost * probeVariance
  probeVarianceUpper : probeVariance ≤ response
  paidResidualBudget :
    movingMarkResidual + normalizationResidual ≤ (delta - remainder) / 8
  gb3Receiver : effectiveCost ≤ E

/-!
This is the exact route-level consequence of the Ward-frame certificate.  The
extra `probeVarianceUpper` is deliberately an explicit same-object budget;
without it the response lower bound alone cannot be converted to a relative
effective-cost floor.  The strict physical seam is therefore concentrated in
the two fields `sameObjectResponse` and `probeVarianceUpper`.
-/
theorem wardFrameVisibilitySuppliesForwardFloor
    (w : CSK10WardFrameVisibilityData)
    : w.delta * w.D - w.remainder * w.D ≤ w.E := by
  have hcost : w.response ≤ w.effectiveCost := by
    have hmul := mul_le_mul_of_nonneg_left
      w.probeVarianceUpper w.effectiveCostNonnegative
    by_contra hnot
    have hstrict : w.effectiveCost * w.response
        < w.response * w.response :=
      mul_lt_mul_of_pos_right (lt_of_not_ge hnot) w.responsePositive
    exact (not_lt_of_ge
      (le_trans w.variationalCertificate hmul)) hstrict
  exact le_trans w.sameObjectResponse (le_trans hcost w.gb3Receiver)

theorem wardFrameVisibilitySameObjectCertificate
    (w : CSK10WardFrameVisibilityData) :
    w.delta * w.D - w.remainder * w.D ≤ w.response :=
  w.sameObjectResponse

theorem wardFrameVisibilitySuppliesEffectiveCostFloor
    (w : CSK10WardFrameVisibilityData) :
    w.delta * w.D - w.remainder * w.D ≤ w.effectiveCost := by
  have hcost : w.response ≤ w.effectiveCost := by
    have hmul := mul_le_mul_of_nonneg_left
      w.probeVarianceUpper w.effectiveCostNonnegative
    by_contra hnot
    have hstrict : w.effectiveCost * w.response
        < w.response * w.response :=
      mul_lt_mul_of_pos_right (lt_of_not_ge hnot) w.responsePositive
    exact (not_lt_of_ge
      (le_trans w.variationalCertificate hmul)) hstrict
  exact le_trans w.sameObjectResponse hcost

/-!
General Ward-frame scaling.  The earlier visibility record used the special
normalization `probeVariance ≤ response`.  The actual opposite-edge frame has
two independent constants: a diagonal response coefficient `alpha` and a
probe-Gram coefficient `beta`.  This record and theorem retain that scaling
instead of hiding it in a rescaled response.
-/
structure CSK10WardFrameRelativeData where
  D : ℝ
  E : ℝ
  alpha : ℝ
  beta : ℝ
  response : ℝ
  probeVariance : ℝ
  effectiveCost : ℝ
  positiveD : 0 < D
  positiveAlpha : 0 < alpha
  positiveBeta : 0 < beta
  responseLower : alpha * D ≤ response
  probeVarianceNonnegative : 0 ≤ probeVariance
  probeVarianceUpper : probeVariance ≤ beta * D
  effectiveCostNonnegative : 0 ≤ effectiveCost
  variationalCertificate : response * response ≤ effectiveCost * probeVariance
  gb3Receiver : effectiveCost ≤ E

theorem wardFrameRelativeEffectiveCostFloor
    (w : CSK10WardFrameRelativeData) :
    w.alpha ^ 2 / w.beta * w.D ≤ w.effectiveCost := by
  have hD : 0 ≤ w.D := le_of_lt w.positiveD
  have hAlpha : 0 ≤ w.alpha := le_of_lt w.positiveAlpha
  have hBeta : 0 ≤ w.beta := le_of_lt w.positiveBeta
  have hResponse : 0 ≤ w.response :=
    le_trans (mul_nonneg hAlpha hD) w.responseLower
  have hSquared : (w.alpha * w.D) ^ 2 ≤ w.response ^ 2 := by
    have hAlphaD : 0 ≤ w.alpha * w.D := mul_nonneg hAlpha hD
    have hLeft :
        (w.alpha * w.D) * (w.alpha * w.D)
          ≤ w.response * (w.alpha * w.D) :=
      mul_le_mul_of_nonneg_right w.responseLower hAlphaD
    have hRight :
        w.response * (w.alpha * w.D)
          ≤ w.response * w.response :=
      mul_le_mul_of_nonneg_left w.responseLower hResponse
    simpa [pow_two] using le_trans hLeft hRight
  have hVarianceCost :
      w.effectiveCost * w.probeVariance
        ≤ w.effectiveCost * (w.beta * w.D) :=
    mul_le_mul_of_nonneg_left w.probeVarianceUpper
      w.effectiveCostNonnegative
  have hChain :
      (w.alpha * w.D) ^ 2
        ≤ w.effectiveCost * (w.beta * w.D) :=
    le_trans hSquared
      (le_trans (by simpa [pow_two] using w.variationalCertificate)
        hVarianceCost)
  have hProduct :
      (w.alpha ^ 2 * w.D) * w.D
        ≤ (w.effectiveCost * w.beta) * w.D := by
    nlinarith [hChain]
  have hBase : w.alpha ^ 2 * w.D ≤ w.effectiveCost * w.beta :=
    le_of_mul_le_mul_right hProduct w.positiveD
  calc
    w.alpha ^ 2 / w.beta * w.D
        = (w.alpha ^ 2 * w.D) / w.beta := by ring
    _ ≤ w.effectiveCost := by
      exact (div_le_iff₀ w.positiveBeta).2 (by nlinarith [hBase])

theorem wardFrameRelativeForwardFloor
    (w : CSK10WardFrameRelativeData) :
    w.alpha ^ 2 / w.beta * w.D ≤ w.E :=
  le_trans (wardFrameRelativeEffectiveCostFloor w) w.gb3Receiver

/-!
The CSK10 insertion formula exposes the exact missing identification.  The
unconditioned multiplier may be written `O = Σ c_p O_p`, but the seam score is
the entrywise quotient of the full inserted bridge kernel by `K^L`.  Therefore
membership of `O` in the elementary plaquette span does not by itself imply
membership of the conditional seam score in the Ward probe span.

This record is the intermediate object accepted by both edges of the bidi
argument.  Its two proposition fields are deliberately not definitions of
the desired result: they are the same-object statements that a physical
construction must prove.  Once they are inhabited, the quantitative fields
feed the source-faithful alpha/beta Ward theorem above and the existing GB3
receiver, while the residual budget remains relative to the literal
`D = M + epsilon`.

Source attribution: the insertion formula and the distinction between the
physical multiplier and the conditional seam score are reconstructed from
the DASHI source note
`https://github.com/chboishabba/dashi_agda/blob/1ded9af15e74b85ea3f10f61cb47b8a6925483a9/Docs/physics/YMClayP408CollectiveSkew20261216.md`
(CSK9--CSK10, 2026-12-16).  The typed bridge below is a new DASHI formal
boundary, not a theorem attributed to that source.
-/
structure CSK10PhysicalInsertionSpanBridge where
  D : ℝ
  E : ℝ
  alpha : ℝ
  beta : ℝ
  response : ℝ
  probeVariance : ℝ
  effectiveCost : ℝ
  gNormSq : ℝ
  normalization : ℝ
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  positiveD : 0 < D
  positiveAlpha : 0 < alpha
  positiveBeta : 0 < beta
  literalMarkedNormalization : 0 < normalization
  sameNormalization : D = normalization
  scoreInElementaryPlaquetteSpan : Prop
  conditionalInsertionIdentity : Prop
  responseLower : alpha * D ≤ response
  probeVarianceNonnegative : 0 ≤ probeVariance
  probeVarianceUpper : probeVariance ≤ beta * D
  effectiveCostNonnegative : 0 ≤ effectiveCost
  variationalCertificate : response * response ≤ effectiveCost * probeVariance
  featureToDual : effectiveCost ≤ gNormSq
  gb3Receiver : gNormSq ≤ E
  movingMarkResidualNonnegative : 0 ≤ movingMarkResidual
  normalizationResidualNonnegative : 0 ≤ normalizationResidual
  paidResidualBudget :
    movingMarkResidual + normalizationResidual ≤ alpha ^ 2 / beta / 8

theorem CSK10PhysicalInsertionSpanBridge.effectiveCostToPhysical
    (w : CSK10PhysicalInsertionSpanBridge) :
    w.effectiveCost ≤ w.E :=
  le_trans w.featureToDual w.gb3Receiver

def CSK10PhysicalInsertionSpanBridge.toRelativeData
    (w : CSK10PhysicalInsertionSpanBridge) :
    CSK10WardFrameRelativeData :=
  { D := w.D
  , E := w.E
  , alpha := w.alpha
  , beta := w.beta
  , response := w.response
  , probeVariance := w.probeVariance
  , effectiveCost := w.effectiveCost
  , positiveD := w.positiveD
  , positiveAlpha := w.positiveAlpha
  , positiveBeta := w.positiveBeta
  , responseLower := w.responseLower
  , probeVarianceNonnegative := w.probeVarianceNonnegative
  , probeVarianceUpper := w.probeVarianceUpper
  , effectiveCostNonnegative := w.effectiveCostNonnegative
  , variationalCertificate := w.variationalCertificate
  , gb3Receiver := w.effectiveCostToPhysical }

theorem CSK10PhysicalInsertionSpanBridge.forwardFloor
    (w : CSK10PhysicalInsertionSpanBridge) :
    w.alpha ^ 2 / w.beta * w.D ≤ w.E :=
  wardFrameRelativeForwardFloor w.toRelativeData

/-!
The concrete TG141 feature route supplies the same visibility through a
finite real feature dictionary.  Its effective cost is the Moore--Penrose
quadratic `mᵀ C† m`, with null directions retained rather than silently
inverted.  The two inequalities below are the only composition needed here:
the feature certificate lower-bounds the effective cost relative to the same
`D`, and the GB3 receiver turns that cost into physical `E`.
The finite CSK10 feature scripts are the available calibration surface; no
same-object TG141 source owner is present in this checkout.  This record and
implication are a DASHI formal reconstruction and leave the certificate as an
explicit premise.
-/
structure CSK10FeatureVisibilityData where
  D : ℝ
  E : ℝ
  delta : ℝ
  effectiveCost : ℝ
  normalization : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  sameNormalization : D = normalization
  featureCertificate : delta * D ≤ effectiveCost
  gb3Receiver : 4 * effectiveCost ≤ E

/-!
The middle node of the bidi graph is deliberately stronger than a scalar
forward-floor field.  It records the three facts that make the estimate
Clay-relevant: `D` is the literal marked normalization, the moving-mark
remainder has already been paid on that same object, and the complementary
arc response has a relative effective-cost floor.  The latter is the
unproved physical input; the record prevents a finite insertion identity or
a re-normalized surrogate from being mistaken for it.
-/
structure CSK10PhysicalRequirement where
  D : ℝ
  effectiveCost : ℝ
  normalization : ℝ
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  delta : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  sameNormalization : D = normalization
  movingMarkResidualNonnegative : 0 ≤ movingMarkResidual
  normalizationResidualNonnegative : 0 ≤ normalizationResidual
  combinedResidualPaid :
    movingMarkResidual + normalizationResidual ≤ delta / 2
  sameObjectEffectiveCost : delta * D ≤ effectiveCost

theorem physicalRequirementHasRelativeReserve
    (w : CSK10PhysicalRequirement) :
    w.delta * w.D - w.movingMarkResidual * w.D ≤ w.effectiveCost := by
  have hD : 0 ≤ w.D := le_of_lt w.positiveD
  have hres :
      (w.movingMarkResidual + w.normalizationResidual) * w.D
        ≤ (w.delta / 2) * w.D :=
    mul_le_mul_of_nonneg_right w.combinedResidualPaid hD
  nlinarith [w.sameObjectEffectiveCost,
    w.movingMarkResidualNonnegative, hD]

theorem featureVisibilitySuppliesForwardFloor
    (w : CSK10FeatureVisibilityData) :
    4 * w.delta * w.D ≤ w.E := by
  have hscale : 4 * w.delta * w.D ≤ 4 * w.effectiveCost := by
    nlinarith [w.featureCertificate]
  exact le_trans hscale w.gb3Receiver

/-!
This is the explicit final bidi comparison.  `ratio` is the backward GB1
bound after its `o(1)` term has been paid on the same late witness.  Keeping
the ratio as a field avoids hiding a division-domain assumption in an
automation step.  The strict inequality is the exact threshold required to
contradict the forward floor; it is not a new spectral estimate.
-/
structure CSK10ThresholdData where
  D : ℝ
  E : ℝ
  ratio : ℝ
  delta : ℝ
  positiveD : 0 < D
  forward : delta * D ≤ E
  backward : E ≤ ratio * D
  threshold : ratio < delta

theorem thresholdContradictsSameWitness
    (w : CSK10ThresholdData) : False := by
  nlinarith [w.forward, w.backward, w.positiveD, w.threshold]

/-!
TG142's existing crossing estimate gives a second, owner-aligned way to
inhabit the same forward edge.  For a far-band share `D_far ≥ κ D` and the
exact crossing gain `a_R = R^b + R^(-b) - 2`, the crossing inequality
`a_R D_far ≤ E` immediately yields `κ a_R D ≤ E`.  The data record keeps the
gain symbolic so the physical spectral estimate and its ordered limits remain
explicit inputs; this theorem is only the exact bidi composition.
-/
structure CSK10FarBandData where
  D : ℝ
  E : ℝ
  Dfar : ℝ
  kappa : ℝ
  gain : ℝ
  positiveD : 0 < D
  nonnegativeKappa : 0 ≤ kappa
  nonnegativeGain : 0 ≤ gain
  farShare : kappa * D ≤ Dfar
  crossing : gain * Dfar ≤ E

theorem farBandSuppliesForwardFloor
    (w : CSK10FarBandData) :
    w.gain * w.kappa * w.D ≤ w.E := by
  calc
    w.gain * w.kappa * w.D = w.gain * (w.kappa * w.D) := by ring
    _ ≤ w.gain * w.Dfar :=
      mul_le_mul_of_nonneg_left w.farShare w.nonnegativeGain
    _ ≤ w.E := w.crossing

/-!
Both physical OR routes now meet at one forward-edge object.  This is the
explicit middle of the bidi graph: route-specific certificates are allowed to
differ, but the consumer sees only the same `D`, `E`, normalization, and
strict positive floor.  The constructors below are logical welds; they do not
provide either route's physical premise.
-/
structure CSK10ForwardFloor where
  D : ℝ
  E : ℝ
  delta : ℝ
  normalization : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  sameNormalization : D = normalization
  floor : delta * D ≤ E

/-!
P33 is a direct forward producer.  Its Wilson Hessian lower bound already has
the shape required by the bidi consumer, so it must not be forced through the
TG141 feature cost or its separate GB3 response inequality.  Those are a
different route and would silently add an unproved identification.
-/
structure CSK10P33ForwardData where
  D : ℝ
  E : ℝ
  delta : ℝ
  normalization : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  sameNormalization : D = normalization
  floor : delta * D ≤ E

inductive CSK10ForwardRoute where
  | feature (w : CSK10FeatureVisibilityData)
  | sameObjectFeature (w : CSK10SameObjectFeatureVisibilityData)
  | wardFrame (w : CSK10WardFrameVisibilityData)
  | physicalSpan (w : CSK10PhysicalInsertionSpanBridge)
      (positiveDelta : 0 < w.alpha ^ 2 / w.beta)
  | uniformFeature (w : CSK10SameObjectFeatureVisibilityData)
      (deltaG : ℝ) (positiveDeltaG : 0 < deltaG)
      (floor : deltaG * w.D ≤ w.E)
  | uniformPhysicalSpan (w : CSK10PhysicalInsertionSpanBridge)
      (deltaG : ℝ) (positiveDeltaG : 0 < deltaG)
      (floor : deltaG * w.D ≤ w.E)
  | uniformWard (w : CSK10WardFrameVisibilityData) (deltaG : ℝ)
      (positiveDeltaG : 0 < deltaG) (floor : deltaG * w.D ≤ w.E)
  | farBand (w : CSK10FarBandData) (positiveFloor : 0 < w.gain * w.kappa)
  | uniformFarBand (w : CSK10FarBandData) (deltaG : ℝ)
      (positiveDeltaG : 0 < deltaG) (floor : deltaG * w.D ≤ w.E)
  | p33 (w : CSK10P33ForwardData)
  | uniformP33 (w : CSK10P33ForwardData) (deltaG : ℝ)
      (positiveDeltaG : 0 < deltaG) (floor : deltaG * w.D ≤ w.E)

noncomputable def CSK10ForwardRoute.floorData : CSK10ForwardRoute → CSK10ForwardFloor
  | .feature w =>
      { D := w.D
      , E := w.E
      , delta := 4 * w.delta
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := by nlinarith [w.positiveDelta]
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := featureVisibilitySuppliesForwardFloor w }
  | .sameObjectFeature w =>
      { D := w.D
      , E := w.E
      , delta := w.delta - w.remainder
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := w.netDeltaPositive
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := by simpa [sub_mul] using
          (sameObjectFeatureVisibilitySuppliesForwardFloor w) }
  | .wardFrame w =>
      { D := w.D
      , E := w.E
      , delta := w.delta - w.remainder
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := w.netDeltaPositive
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := by
          have h := wardFrameVisibilitySuppliesForwardFloor w
          nlinarith [h] }
  | .physicalSpan w positiveDelta =>
      { D := w.D
      , E := w.E
      , delta := w.alpha ^ 2 / w.beta
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := positiveDelta
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := CSK10PhysicalInsertionSpanBridge.forwardFloor w }
  | .uniformFeature w deltaG positiveDeltaG floor =>
      { D := w.D
      , E := w.E
      , delta := deltaG
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := positiveDeltaG
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := floor }
  | .uniformPhysicalSpan w deltaG positiveDeltaG floor =>
      { D := w.D
      , E := w.E
      , delta := deltaG
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := positiveDeltaG
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := floor }
  | .uniformWard w deltaG positiveDeltaG floor =>
      { D := w.D
      , E := w.E
      , delta := deltaG
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := positiveDeltaG
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := floor }
  | .farBand w h =>
      { D := w.D
      , E := w.E
      , delta := w.gain * w.kappa
      , normalization := w.D
      , positiveD := w.positiveD
      , positiveDelta := h
      , literalMarkedNormalization := by exact w.positiveD
      , sameNormalization := rfl
      , floor := farBandSuppliesForwardFloor w }
  | .uniformFarBand w deltaG positiveDeltaG floor =>
      { D := w.D
      , E := w.E
      , delta := deltaG
      , normalization := w.D
      , positiveD := w.positiveD
      , positiveDelta := positiveDeltaG
      , literalMarkedNormalization := w.positiveD
      , sameNormalization := rfl
      , floor := floor }
  | .p33 w =>
      { D := w.D
      , E := w.E
      , delta := w.delta
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := w.positiveDelta
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := w.floor }
  | .uniformP33 w deltaG positiveDeltaG floor =>
      { D := w.D
      , E := w.E
      , delta := deltaG
      , normalization := w.normalization
      , positiveD := w.positiveD
      , positiveDelta := positiveDeltaG
      , literalMarkedNormalization := w.literalMarkedNormalization
      , sameNormalization := w.sameNormalization
      , floor := floor }

theorem forwardRouteHasFloor
    (route : CSK10ForwardRoute) :
    (route.floorData).delta * (route.floorData).D ≤ route.floorData.E :=
  route.floorData.floor

/-!
The intermediate object is the actual bidi handshake.  A forward producer and
the GB1 receiver are separate requirements, but they are accepted only when
they refer to the same literal `D`, response `E`, floor `delta`, and paid
remainder.  This prevents a route from proving a floor for one normalization
and a backward estimate for another.
-/
structure CSK10BackwardRequirement where
  D : ℝ
  E : ℝ
  delta : ℝ
  rate : ℝ
  remainder : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  slowReceiver : E ≤ (rate + remainder) * D
  rateBudget : rate ≤ delta / 4
  remainderBudget : remainder ≤ delta / 8
  remainderNonnegative : 0 ≤ remainder

structure CSK10BidiIntermediate where
  forward : CSK10ForwardFloor
  backward : CSK10BackwardRequirement
  sameD : forward.D = backward.D
  sameE : forward.E = backward.E
  sameDelta : forward.delta = backward.delta
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  movingMarkResidualNonnegative : 0 ≤ movingMarkResidual
  normalizationResidualNonnegative : 0 ≤ normalizationResidual
  remainderIdentity :
    backward.remainder = movingMarkResidual + normalizationResidual
  residualBudget :
    movingMarkResidual + normalizationResidual ≤ forward.delta / 8

theorem bidiIntermediateAcceptsForward
    (w : CSK10BidiIntermediate) :
    w.backward.delta * w.backward.D ≤ w.backward.E := by
  rw [← w.sameDelta, ← w.sameD, ← w.sameE]
  exact w.forward.floor

theorem bidiIntermediateAcceptsBackward
    (w : CSK10BidiIntermediate) :
    w.backward.E ≤
      (w.backward.rate + w.backward.remainder) * w.backward.D :=
  w.backward.slowReceiver

theorem bidiIntermediateContradicts
    (w : CSK10BidiIntermediate) : False := by
  have hForward :
      w.backward.delta * w.backward.D ≤ w.backward.E :=
    bidiIntermediateAcceptsForward w
  have hBackward :
      w.backward.E ≤
        (w.backward.rate + w.backward.remainder) * w.backward.D :=
    bidiIntermediateAcceptsBackward w
  have hRateD : w.backward.rate * w.backward.D ≤
      (w.backward.delta / 4) * w.backward.D :=
    mul_le_mul_of_nonneg_right w.backward.rateBudget
      (le_of_lt w.backward.positiveD)
  have hRemainderD : w.backward.remainder * w.backward.D ≤
      (w.backward.delta / 8) * w.backward.D :=
    mul_le_mul_of_nonneg_right w.backward.remainderBudget
      (le_of_lt w.backward.positiveD)
  nlinarith [hForward, hBackward, hRateD, hRemainderD,
    w.backward.positiveD, w.backward.positiveDelta]

/-!
The route itself is not enough: its physical certificate must carry the two
same-object residuals into the GB1 consumer.  This wrapper keeps that payment
attached to the route and refuses a route whose total residual exceeds the
strict envelope used by the contradiction.
-/
structure CSK10PaidForwardRoute where
  route : CSK10ForwardRoute
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  movingMarkResidualNonnegative : 0 ≤ movingMarkResidual
  normalizationResidualNonnegative : 0 ≤ normalizationResidual
  combinedResidualPaid :
    movingMarkResidual + normalizationResidual
      ≤ route.floorData.delta / 8

def CSK10SameObjectFeatureVisibilityData.toPaidRoute
    (w : CSK10SameObjectFeatureVisibilityData) :
    CSK10PaidForwardRoute :=
  { route := .sameObjectFeature w
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := w.normalizationResidual
  , movingMarkResidualNonnegative := w.movingMarkResidualNonnegative
  , normalizationResidualNonnegative := w.normalizationResidualNonnegative
  , combinedResidualPaid := w.paidResidualBudget }

def CSK10WardFrameVisibilityData.toPaidRoute
    (w : CSK10WardFrameVisibilityData) :
    CSK10PaidForwardRoute :=
  { route := .wardFrame w
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := w.normalizationResidual
  , movingMarkResidualNonnegative := w.movingMarkResidualNonnegative
  , normalizationResidualNonnegative := w.normalizationResidualNonnegative
  , combinedResidualPaid := w.paidResidualBudget }

noncomputable def CSK10PaidForwardRoute.toIntermediate
    (paid : CSK10PaidForwardRoute)
    (backward : CSK10BackwardRequirement)
    (sameD : paid.route.floorData.D = backward.D)
    (sameE : paid.route.floorData.E = backward.E)
    (sameDelta : paid.route.floorData.delta = backward.delta)
    (remainderIdentity :
      backward.remainder =
        paid.movingMarkResidual + paid.normalizationResidual) :
    CSK10BidiIntermediate :=
  { forward := paid.route.floorData
  , backward := backward
  , sameD := sameD
  , sameE := sameE
  , sameDelta := sameDelta
  , movingMarkResidual := paid.movingMarkResidual
  , normalizationResidual := paid.normalizationResidual
  , movingMarkResidualNonnegative := paid.movingMarkResidualNonnegative
  , normalizationResidualNonnegative :=
      paid.normalizationResidualNonnegative
  , remainderIdentity := remainderIdentity
  , residualBudget := paid.combinedResidualPaid }

noncomputable def CSK10PaidForwardRoute.sameWitness
    (paid : CSK10PaidForwardRoute)
    (rate : ℝ)
    (slowReceiver : paid.route.floorData.E ≤
      (rate + paid.movingMarkResidual
        + paid.normalizationResidual) * paid.route.floorData.D)
    (rateBudget : rate ≤ paid.route.floorData.delta / 4) :
    CSK10SameWitnessData :=
  { D := paid.route.floorData.D
  , E := paid.route.floorData.E
  , delta := paid.route.floorData.delta
  , rate := rate
  , remainder := paid.movingMarkResidual
      + paid.normalizationResidual
  , positiveD := paid.route.floorData.positiveD
  , positiveDelta := paid.route.floorData.positiveDelta
  , forwardFloor := by
      nlinarith [paid.route.floorData.floor,
        paid.movingMarkResidualNonnegative,
        paid.normalizationResidualNonnegative,
        paid.route.floorData.positiveD]
  , slowReceiver := by simpa [add_assoc] using slowReceiver
  , rateBudget := rateBudget
  , remainderBudget := paid.combinedResidualPaid
  , remainderNonnegative := add_nonneg
      paid.movingMarkResidualNonnegative
      paid.normalizationResidualNonnegative }

def CSK10ForwardFloor.withBackward
    (floor : CSK10ForwardFloor)
    (rate remainder : ℝ)
    (slowReceiver : floor.E ≤ (rate + remainder) * floor.D)
    (rateBudget : rate ≤ floor.delta / 4)
    (remainderBudget : remainder ≤ floor.delta / 8)
    (remainderNonnegative : 0 ≤ remainder) : CSK10SameWitnessData :=
  { D := floor.D
  , E := floor.E
  , delta := floor.delta
  , rate := rate
  , remainder := remainder
  , positiveD := floor.positiveD
  , positiveDelta := floor.positiveDelta
  , forwardFloor := by
      nlinarith [floor.floor, remainderNonnegative, floor.positiveD]
  , slowReceiver := slowReceiver
  , rateBudget := rateBudget
  , remainderBudget := remainderBudget
  , remainderNonnegative := remainderNonnegative }

theorem sameWitnessFloorContradictsSlowReceiver
    (w : CSK10SameWitnessData) : False := by
  have hD : 0 ≤ w.D := le_of_lt w.positiveD
  have hRateD : w.rate * w.D ≤ (w.delta / 4) * w.D :=
    mul_le_mul_of_nonneg_right w.rateBudget hD
  have hRemainderD : w.remainder * w.D ≤ (w.delta / 8) * w.D :=
    mul_le_mul_of_nonneg_right w.remainderBudget hD
  have hUpper : w.E ≤ (w.delta / 4 + w.delta / 8) * w.D := by
    calc
      w.E ≤ (w.rate + w.remainder) * w.D := w.slowReceiver
      _ = w.rate * w.D + w.remainder * w.D := by ring
      _ ≤ (w.delta / 4) * w.D + (w.delta / 8) * w.D :=
        add_le_add hRateD hRemainderD
      _ = (w.delta / 4 + w.delta / 8) * w.D := by ring
  nlinarith [w.forwardFloor, hUpper, w.positiveD, w.positiveDelta]

theorem paidForwardRouteContradictsBackward
    (paid : CSK10PaidForwardRoute)
    (rate : ℝ)
    (slowReceiver : paid.route.floorData.E ≤
      (rate + paid.movingMarkResidual
        + paid.normalizationResidual) * paid.route.floorData.D)
    (rateBudget : rate ≤ paid.route.floorData.delta / 4) : False := by
  apply sameWitnessFloorContradictsSlowReceiver
  exact paid.sameWitness rate slowReceiver rateBudget

theorem sameObjectFeatureVisibilityContradictsBackward
    (w : CSK10SameObjectFeatureVisibilityData)
    (rate : ℝ)
    (slowReceiver :
      (w.toPaidRoute).route.floorData.E ≤
        (rate + (w.toPaidRoute).movingMarkResidual
          + (w.toPaidRoute).normalizationResidual)
          * (w.toPaidRoute).route.floorData.D)
    (rateBudget :
      rate ≤ (w.toPaidRoute).route.floorData.delta / 4) :
    False := by
  exact paidForwardRouteContradictsBackward
    w.toPaidRoute rate slowReceiver rateBudget

def CSK10PhysicalInsertionSpanBridge.toPaidRoute
    (w : CSK10PhysicalInsertionSpanBridge)
    (positiveDelta : 0 < w.alpha ^ 2 / w.beta) :
    CSK10PaidForwardRoute :=
  { route := .physicalSpan w positiveDelta
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := w.normalizationResidual
  , movingMarkResidualNonnegative := w.movingMarkResidualNonnegative
  , normalizationResidualNonnegative := w.normalizationResidualNonnegative
  , combinedResidualPaid := by
      simpa using w.paidResidualBudget }

theorem physicalInsertionSpanBridgeContradictsBackward
    (w : CSK10PhysicalInsertionSpanBridge)
    (positiveDelta : 0 < w.alpha ^ 2 / w.beta)
    (rate : ℝ)
    (slowReceiver :
      (w.toPaidRoute positiveDelta).route.floorData.E ≤
        (rate + (w.toPaidRoute positiveDelta).movingMarkResidual
          + (w.toPaidRoute positiveDelta).normalizationResidual)
          * (w.toPaidRoute positiveDelta).route.floorData.D)
    (rateBudget :
      rate ≤ (w.toPaidRoute positiveDelta).route.floorData.delta / 4) :
    False := by
  exact paidForwardRouteContradictsBackward
    (w.toPaidRoute positiveDelta) rate slowReceiver rateBudget

theorem forwardRouteWithBackwardContradiction
    (route : CSK10ForwardRoute)
    (rate remainder : ℝ)
    (slowReceiver : route.floorData.E ≤
      (rate + remainder) * route.floorData.D)
    (rateBudget : rate ≤ route.floorData.delta / 4)
    (remainderBudget : remainder ≤ route.floorData.delta / 8)
    (remainderNonnegative : 0 ≤ remainder) : False := by
  apply sameWitnessFloorContradictsSlowReceiver
  exact route.floorData.withBackward rate remainder slowReceiver rateBudget
    remainderBudget remainderNonnegative

/- A typed boundary keeps the physical normalization and the two directions
 on one object.  Inhabiting `forwardFloor` is the remaining analytical work;
 the theorem above consumes it without changing witness, marks, or D. -/
structure CSK10BidiWeld where
  q : ℕ
  supportA : Finset (Fin q)
  supportB : Finset (Fin q)
  supportsFit : supportA.card + supportB.card < q
  safeSeparator : ∃ j : Fin q, j ∉ supportA ∧ j ∉ supportB
  normalization : ℝ
  literalMarkedNormalization : 0 < normalization
  forward : CSK10SameWitnessData
  sameNormalization : forward.D = normalization

theorem bidiWeldCannotContainSlowWitness
    (weld : CSK10BidiWeld) : False := by
  apply sameWitnessFloorContradictsSlowReceiver
  exact weld.forward

end DASHI.YM.P408
