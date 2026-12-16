import Mathlib
import YangMills.CSK10.P408CSK10Bidi
import YangMills.CSK10.P408CSK10Indexed

/-! Typed replacement boundary for the CSK10 conditional insertion span.

Source basis and scope:
* DASHI reconstruction: `Docs/physics/YMClayP408CollectiveSkew20261216.md`
  and `Docs/roadmaps/YMClayP408CSK10RoundPlan20261216.md` in the companion
  `dashi_agda` repository, including the exact physical-insertion formula and
  the stated open same-witness reserve.
* Source implementation: repository commit
  `1ded9af15e74b85ea3f10f61cb47b8a6925483a9`,
  `Docs/physics/YMClayP408CollectiveSkew20261216.md`.

The source claim, the DASHI reconstruction below, and any future physical
instantiation are intentionally distinct.  This module supplies only the
typed contract and conditional consequences; it does not claim the open
uniform physical reserve.

The older `CSK10PhysicalInsertionSpanBridge` stores two values of type `Prop`.
That is not a proof of either proposition and does not expose the state space,
elementary-plaquette basis, coefficient map, or the functional that turns a
score into the physical response.  This file gives the smallest typed surface
for those missing objects.  It is a DASHI contract, not an assertion that the
physical span has already been constructed.
-/
namespace DASHI.YM.P408

structure CSK10TypedConditionalInsertionSpan
    (State Mark : Type*) [Fintype Mark] where
  conditionalScore : State → ℝ
  insertedScore : State → ℝ
  elementaryPlaquetteBasis : Mark → State → ℝ
  coefficient : Mark → ℝ
  scoreIsPhysicalInsertion : ∀ x,
    conditionalScore x = insertedScore x
  scoreInElementaryPlaquetteSpan : ∀ x,
    conditionalScore x =
      ∑ p, coefficient p * elementaryPlaquetteBasis p x

structure CSK10TypedResponseIdentification
    (State Mark : Type*) [Fintype Mark] where
  span : CSK10TypedConditionalInsertionSpan State Mark
  responseFunctional : (State → ℝ) → ℝ
  response : ℝ
  responseIsConditionalScore :
    response = responseFunctional span.conditionalScore

theorem CSK10TypedResponseIdentification.sameResponse
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedResponseIdentification State Mark) :
    w.responseFunctional w.span.conditionalScore =
      w.responseFunctional w.span.insertedScore := by
  have hscore : w.span.conditionalScore = w.span.insertedScore := by
    funext x
    exact w.span.scoreIsPhysicalInsertion x
  exact congrArg w.responseFunctional hscore

theorem CSK10TypedResponseIdentification.conditionalScoreInSpan
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedResponseIdentification State Mark) (x : State) :
    w.span.conditionalScore x =
      ∑ p, w.span.coefficient p *
        w.span.elementaryPlaquetteBasis p x :=
  w.span.scoreInElementaryPlaquetteSpan x

/-! The quantitative same-object bridge.  This is the typed replacement for
the old span route: score evidence, Ward/Gram quantities, literal marked
normalization, and ordered-limit residuals are carried by one object. -/
structure CSK10TypedPhysicalSpanBridge
    (State Mark : Type*) [Fintype Mark] where
  identification : CSK10TypedResponseIdentification State Mark
  D : ℝ
  E : ℝ
  alpha : ℝ
  beta : ℝ
  response : ℝ
  probeVariance : ℝ
  effectiveCost : ℝ
  gramQuadratic : ℝ
  gNormSq : ℝ
  normalization : ℝ
  M : ℝ
  epsilon : ℝ
  delta : ℝ
  remainder : ℝ
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  asymptoticResidual : ℝ
  positiveD : 0 < D
  positiveAlpha : 0 < alpha
  positiveBeta : 0 < beta
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  sameNormalization : D = normalization
  epsilonNonnegative : 0 ≤ epsilon
  normalizationIsMPlusEpsilon : normalization = M + epsilon
  responseMatchesIdentification : response = identification.response
  responseLower : alpha * D ≤ response
  probeVarianceNonnegative : 0 ≤ probeVariance
  probeVarianceUpper : probeVariance ≤ beta * D
  effectiveCostNonnegative : 0 ≤ effectiveCost
  effectiveCostIsGramQuadratic : effectiveCost = gramQuadratic
  variationalCertificate : response * response ≤ effectiveCost * probeVariance
  featureToDual : effectiveCost ≤ gNormSq
  gb3Receiver : gNormSq ≤ E
  remainderNonnegative : 0 ≤ remainder
  movingMarkResidualNonnegative : 0 ≤ movingMarkResidual
  normalizationResidualNonnegative : 0 ≤ normalizationResidual
  asymptoticResidualNonnegative : 0 ≤ asymptoticResidual
  remainderIdentity :
    remainder =
      movingMarkResidual + normalizationResidual + asymptoticResidual
  deltaIdentity : delta = alpha ^ 2 / beta
  paidResidualBudget :
    movingMarkResidual + normalizationResidual + asymptoticResidual
      ≤ delta / 8

theorem CSK10TypedPhysicalSpanBridge.literalDIsMPlusEpsilon
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
    w.D = w.M + w.epsilon := by
  calc
    w.D = w.normalization := w.sameNormalization
    _ = w.M + w.epsilon := w.normalizationIsMPlusEpsilon

def CSK10TypedPhysicalSpanBridge.toRelativeData
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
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
  , gb3Receiver := le_trans w.featureToDual w.gb3Receiver }

theorem CSK10TypedPhysicalSpanBridge.forwardFloor
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
    w.delta * w.D ≤ w.E := by
  rw [w.deltaIdentity]
  exact wardFrameRelativeForwardFloor w.toRelativeData

theorem CSK10TypedPhysicalSpanBridge.effectiveCostFloor
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
    w.delta * w.D ≤ w.effectiveCost := by
  rw [w.deltaIdentity]
  exact wardFrameRelativeEffectiveCostFloor w.toRelativeData

theorem CSK10TypedPhysicalSpanBridge.gramQuadraticFloor
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
    w.delta * w.D ≤ w.gramQuadratic := by
  calc
    w.delta * w.D ≤ w.effectiveCost := w.effectiveCostFloor
    _ = w.gramQuadratic := w.effectiveCostIsGramQuadratic

theorem CSK10TypedPhysicalSpanBridge.paidEffectiveCostFloor
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
    w.delta * w.D - w.remainder * w.D ≤ w.effectiveCost := by
  have hfloor := w.effectiveCostFloor
  have hD : 0 ≤ w.D := le_of_lt w.positiveD
  have hrem : 0 ≤ w.remainder := w.remainderNonnegative
  nlinarith

theorem CSK10TypedPhysicalSpanBridge.paidGramQuadraticFloor
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
    w.delta * w.D - w.remainder * w.D ≤ w.gramQuadratic := by
  calc
    w.delta * w.D - w.remainder * w.D ≤ w.effectiveCost :=
      w.paidEffectiveCostFloor
    _ = w.gramQuadratic := w.effectiveCostIsGramQuadratic

theorem CSK10TypedPhysicalSpanBridge.paidForwardFloor
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
    w.delta * w.D - w.remainder * w.D ≤ w.E := by
  have hfloor := w.forwardFloor
  have hD : 0 ≤ w.D := le_of_lt w.positiveD
  have hrem : 0 ≤ w.remainder := w.remainderNonnegative
  nlinarith

/-! Ordered-limit producer.  A pointwise positive bridge is insufficient: one
common `deltaG` and one common residual budget must survive every admitted
cutoff/volume/late-witness index. -/
structure CSK10UniformTypedPhysicalSpanProducer
    (ι : Type) (State Mark : Type*) [Nonempty ι] [Fintype Mark] where
  deltaG : ℝ
  family : ι → CSK10TypedPhysicalSpanBridge State Mark
  positiveDeltaG : 0 < deltaG
  uniformDelta : ∀ i, deltaG ≤ (family i).delta
  uniformPaidResidual : ∀ i,
    (family i).movingMarkResidual + (family i).normalizationResidual
        + (family i).asymptoticResidual
      ≤ deltaG / 8

theorem CSK10UniformTypedPhysicalSpanProducer.forwardFloor
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark) (i : ι) :
    w.deltaG * (w.family i).D ≤ (w.family i).E := by
  have hD : 0 ≤ (w.family i).D :=
    le_of_lt (w.family i).positiveD
  exact le_trans
    (mul_le_mul_of_nonneg_right (w.uniformDelta i) hD)
    (CSK10TypedPhysicalSpanBridge.forwardFloor (w.family i))

theorem CSK10UniformTypedPhysicalSpanProducer.literalDIsMPlusEpsilon
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark) (i : ι) :
    (w.family i).D = (w.family i).M + (w.family i).epsilon :=
  (w.family i).literalDIsMPlusEpsilon

theorem CSK10UniformTypedPhysicalSpanProducer.paidGramQuadraticFloor
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark) (i : ι) :
    (w.family i).delta * (w.family i).D
        - (w.family i).remainder * (w.family i).D
      ≤ (w.family i).gramQuadratic :=
  (w.family i).paidGramQuadraticFloor

theorem CSK10UniformTypedPhysicalSpanProducer.paidForwardFloor
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark) (i : ι) :
    w.deltaG * (w.family i).D -
        ((w.family i).movingMarkResidual
          + (w.family i).normalizationResidual
          + (w.family i).asymptoticResidual) * (w.family i).D
      ≤ (w.family i).E := by
  have hfloor := w.forwardFloor i
  have hD : 0 ≤ (w.family i).D :=
    le_of_lt (w.family i).positiveD
  have hmove := (w.family i).movingMarkResidualNonnegative
  have hnorm := (w.family i).normalizationResidualNonnegative
  have hasym := (w.family i).asymptoticResidualNonnegative
  nlinarith

/-! Adapter to the existing indexed bidi consumer.  The legacy bridge is kept
for compatibility, but its two `Prop` fields are filled with the actual typed
propositions rather than arbitrary placeholders.  All quantitative fields are
transported from the typed object. -/
def CSK10TypedPhysicalSpanBridge.toLegacyBridge
    {State Mark : Type*} [Fintype Mark]
    (w : CSK10TypedPhysicalSpanBridge State Mark) :
    CSK10PhysicalInsertionSpanBridge :=
  { D := w.D
  , E := w.E
  , alpha := w.alpha
  , beta := w.beta
  , response := w.response
  , probeVariance := w.probeVariance
  , effectiveCost := w.effectiveCost
  , gNormSq := w.gNormSq
  , normalization := w.normalization
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual :=
      w.normalizationResidual + w.asymptoticResidual
  , positiveD := w.positiveD
  , positiveAlpha := w.positiveAlpha
  , positiveBeta := w.positiveBeta
  , literalMarkedNormalization := w.literalMarkedNormalization
  , sameNormalization := w.sameNormalization
  , scoreInElementaryPlaquetteSpan :=
      ∀ x, w.identification.span.conditionalScore x =
        ∑ p, w.identification.span.coefficient p *
          w.identification.span.elementaryPlaquetteBasis p x
  , conditionalInsertionIdentity :=
      ∀ x, w.identification.span.conditionalScore x =
        w.identification.span.insertedScore x
  , responseLower := w.responseLower
  , probeVarianceNonnegative := w.probeVarianceNonnegative
  , probeVarianceUpper := w.probeVarianceUpper
  , effectiveCostNonnegative := w.effectiveCostNonnegative
  , variationalCertificate := w.variationalCertificate
  , featureToDual := w.featureToDual
  , gb3Receiver := w.gb3Receiver
  , movingMarkResidualNonnegative := w.movingMarkResidualNonnegative
  , normalizationResidualNonnegative := add_nonneg
      w.normalizationResidualNonnegative w.asymptoticResidualNonnegative
  , paidResidualBudget := by
      have h := w.paidResidualBudget
      rw [w.deltaIdentity] at h
      simpa [div_eq_mul_inv, add_assoc] using h }

def CSK10UniformTypedPhysicalSpanProducer.toLegacyFamily
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark) :
    CSK10IndexedPhysicalInsertionSpanFamily ι :=
  { value := fun i =>
      CSK10TypedPhysicalSpanBridge.toLegacyBridge (w.family i) }

def CSK10UniformTypedPhysicalSpanProducer.toLegacyProducer
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark) :
    CSK10UniformPhysicalInsertionSpanProducer ι :=
  { deltaG := w.deltaG
  , family := w.toLegacyFamily
  , asymptoticResidual := fun _ => 0
  , asymptoticResidualNonnegative := fun _ => by norm_num
  , positiveDeltaG := w.positiveDeltaG
  , uniformReserve := fun i => by
      simpa [CSK10TypedPhysicalSpanBridge.deltaIdentity] using
        (w.uniformDelta i)
  , uniformPaidResidual := fun i => by
      simpa [add_assoc] using w.uniformPaidResidual i }

theorem CSK10UniformTypedPhysicalSpanProducer.contradicts
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark)
    (receiver :
      CSK10IndexedGB1Receiver
        (w.toLegacyProducer.toPaidRouteFamily)) : False := by
  exact receiver.contradicts (w.toLegacyProducer.toPaidRouteFamily)

/-! Direct bidi handoff.  The typed producer is accepted by the actual
indexed middle object through the receiver's definitionally same `D`, `E`,
`delta`, and paid-remainder fields.  The legacy adapter remains available for
older consumers, but this theorem names the intended forward → middle →
backward composition explicitly. -/
noncomputable def CSK10UniformTypedPhysicalSpanProducer.toBidiIntermediateFamily
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark)
    (receiver : CSK10IndexedGB1Receiver
      (w.toLegacyProducer.toPaidRouteFamily)) :
    CSK10BidiIntermediateFamily ι :=
  receiver.toIntermediateFamily w.toLegacyProducer.toPaidRouteFamily

theorem CSK10UniformTypedPhysicalSpanProducer.bidiContradicts
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark)
    (receiver : CSK10IndexedGB1Receiver
      (w.toLegacyProducer.toPaidRouteFamily)) : False := by
  exact CSK10BidiIntermediateFamily.contradicts
    (w.toBidiIntermediateFamily receiver)

/-! Typed middle wrapper.  The legacy indexed middle already carries the
same-witness contradiction data, but its generic route type has no fields for
the literal decomposition `D = M + epsilon`.  Keep that decomposition attached
at the handoff instead of recovering it by a later numeric rename. -/
structure CSK10TypedBidiIntermediate where
  core : CSK10BidiIntermediate
  M : ℝ
  epsilon : ℝ
  epsilonNonnegative : 0 ≤ epsilon
  literalDIsMPlusEpsilon : core.forward.D = M + epsilon

structure CSK10TypedBidiIntermediateFamily
    (ι : Type) [Nonempty ι] where
  value : ι → CSK10TypedBidiIntermediate

noncomputable def CSK10UniformTypedPhysicalSpanProducer.toTypedBidiIntermediateFamily
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark)
    (receiver : CSK10IndexedGB1Receiver
      (w.toLegacyProducer.toPaidRouteFamily)) :
    CSK10TypedBidiIntermediateFamily ι :=
  { value := fun i =>
      { core :=
          (receiver.toIntermediateFamily
            w.toLegacyProducer.toPaidRouteFamily).node i
        , M := (w.family i).M
        , epsilon := (w.family i).epsilon
        , epsilonNonnegative := (w.family i).epsilonNonnegative
        , literalDIsMPlusEpsilon := by
            exact (w.family i).literalDIsMPlusEpsilon } }

theorem CSK10TypedBidiIntermediateFamily.contradicts
    {ι : Type} [Nonempty ι]
    (w : CSK10TypedBidiIntermediateFamily ι) : False := by
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  exact bidiIntermediateContradicts (w.value i).core

theorem CSK10UniformTypedPhysicalSpanProducer.typedBidiContradicts
    {ι : Type} {State Mark : Type*} [Nonempty ι] [Fintype Mark]
    (w : CSK10UniformTypedPhysicalSpanProducer ι State Mark)
    (receiver : CSK10IndexedGB1Receiver
      (w.toLegacyProducer.toPaidRouteFamily)) : False := by
  exact CSK10TypedBidiIntermediateFamily.contradicts
    (w.toTypedBidiIntermediateFamily receiver)

end DASHI.YM.P408
