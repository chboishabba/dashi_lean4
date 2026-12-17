import YangMills.CSK10.P408CSK10Bidi

/-! P.408 P33-to-CSK10 same-object bridge.

The Agda source owners
`BalabanP33Path4SignedRemainderCoercivityExact`,
`BalabanSelectedPhysicalTangentHessianExact`, and
`BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact` provide a
genuine Wilson Hessian lower bound on a selected tangent carrier.  This file
states exactly what must identify that carrier with the CSK10 object.  It does
not assert those identifications.

Once supplied, the bridge produces a direct P33 forward route, retains the
literal normalization and both residuals, and uses the existing bidi consumer
without changing witness or direction.  It deliberately does not claim that
the P33 Hessian is the TG141 effective cost.
-/
namespace DASHI.YM.P408

structure CSK10P33SameObjectBridge where
  D : ℝ
  E : ℝ
  delta : ℝ
  normalization : ℝ
  p33BondNormSq : ℝ
  p33Hessian : ℝ
  movingMarkResidual : ℝ
  normalizationResidual : ℝ
  asymptoticResidual : ℝ
  positiveD : 0 < D
  positiveDelta : 0 < delta
  literalMarkedNormalization : 0 < normalization
  residualsNonnegative :
    0 ≤ movingMarkResidual ∧ 0 ≤ normalizationResidual
      ∧ 0 ≤ asymptoticResidual
  residualBudget :
    movingMarkResidual + normalizationResidual + asymptoticResidual
      ≤ delta / 8
  p33BondFloor : delta * p33BondNormSq ≤ p33Hessian
  markedDToBond : D ≤ p33BondNormSq
  p33HessianToResponse : p33Hessian ≤ E
  sameNormalization : D = normalization

theorem CSK10P33SameObjectBridge.p33HessianFloor
    (w : CSK10P33SameObjectBridge) :
    w.delta * w.D ≤ w.p33Hessian := by
  have hD : 0 ≤ w.delta := le_of_lt w.positiveDelta
  exact le_trans
    (mul_le_mul_of_nonneg_left w.markedDToBond hD)
    w.p33BondFloor

def CSK10P33SameObjectBridge.p33Data
    (w : CSK10P33SameObjectBridge) :
    CSK10P33ForwardData :=
  { D := w.D
  , E := w.E
  , delta := w.delta
  , normalization := w.normalization
  , positiveD := w.positiveD
  , positiveDelta := w.positiveDelta
  , literalMarkedNormalization := w.literalMarkedNormalization
  , sameNormalization := w.sameNormalization
  , floor := by
      exact le_trans w.p33HessianFloor w.p33HessianToResponse }

def CSK10P33SameObjectBridge.paidRoute
    (w : CSK10P33SameObjectBridge) :
    CSK10PaidForwardRoute :=
  { route := .p33 w.p33Data
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := w.normalizationResidual + w.asymptoticResidual
  , movingMarkResidualNonnegative := w.residualsNonnegative.1
  , normalizationResidualNonnegative := add_nonneg
      w.residualsNonnegative.2.1 w.residualsNonnegative.2.2
  , combinedResidualPaid := by
      simpa [CSK10ForwardRoute.floorData, add_assoc] using
        w.residualBudget }

theorem p33BridgeProducesSameWitness
    (w : CSK10P33SameObjectBridge)
    (rate : ℝ)
    (slowReceiver :
      (w.paidRoute).route.floorData.E ≤
      (rate + w.movingMarkResidual
        + (w.normalizationResidual + w.asymptoticResidual))
          * (w.paidRoute).route.floorData.D)
    (rateBudget : rate ≤ (w.paidRoute).route.floorData.delta / 4) :
    False := by
  exact paidForwardRouteContradictsBackward
    w.paidRoute rate slowReceiver rateBudget

end DASHI.YM.P408
