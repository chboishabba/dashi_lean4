import YangMills.CSK10.P408CSK10Bidi

/-! P.408 P33-to-CSK10 same-object bridge.

The Agda source owners
`BalabanP33Path4SignedRemainderCoercivityExact`,
`BalabanSelectedPhysicalTangentHessianExact`, and
`BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact` provide a
genuine Wilson Hessian lower bound on a selected tangent carrier.  This file
states exactly what must identify that carrier with the CSK10 object.  It does
not assert those identifications.

Once supplied, the bridge produces the existing CSK10 feature route, retains
the literal normalization and both residuals, and uses the existing bidi
consumer without changing witness or direction.
-/
namespace DASHI.YM.P408

structure CSK10P33SameObjectBridge where
  D : ℝ
  E : ℝ
  delta : ℝ
  normalization : ℝ
  p33Hessian : ℝ
  effectiveCost : ℝ
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  residualsNonnegative :
    0 ≤ movingMarkResidual ∧ 0 ≤ normalizationResidual
  residualBudget :
    movingMarkResidual + normalizationResidual ≤ delta / 8
  p33HessianFloor : delta * D ≤ p33Hessian
  sameNormalization : D = normalization
  p33HessianToEffectiveCost : p33Hessian ≤ effectiveCost
  gb3Receiver : 4 * effectiveCost ≤ E

def CSK10P33SameObjectBridge.featureData
    (w : CSK10P33SameObjectBridge) :
    CSK10FeatureVisibilityData :=
  { D := w.D
  , E := w.E
  , delta := w.delta
  , effectiveCost := w.effectiveCost
  , normalization := w.normalization
  , positiveD := w.positiveD
  , positiveDelta := w.positiveDelta
  , literalMarkedNormalization := w.literalMarkedNormalization
  , sameNormalization := w.sameNormalization
  , featureCertificate := by
      exact le_trans w.p33HessianFloor w.p33HessianToEffectiveCost
  , gb3Receiver := w.gb3Receiver }

def CSK10P33SameObjectBridge.paidRoute
    (w : CSK10P33SameObjectBridge) :
    CSK10PaidForwardRoute :=
  { route := .feature w.featureData
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := w.normalizationResidual
  , movingMarkResidualNonnegative := w.residualsNonnegative.1
  , normalizationResidualNonnegative := w.residualsNonnegative.2
  , combinedResidualPaid := w.residualBudget }

theorem p33BridgeProducesSameWitness
    (w : CSK10P33SameObjectBridge)
    (rate : ℝ)
    (slowReceiver :
      (w.paidRoute).route.floorData.E ≤
        (rate + w.movingMarkResidual + w.normalizationResidual)
          * (w.paidRoute).route.floorData.D)
    (rateBudget : rate ≤ (w.paidRoute).route.floorData.delta / 4) :
    False := by
  exact paidForwardRouteContradictsBackward
    w.paidRoute rate slowReceiver rateBudget

end DASHI.YM.P408
