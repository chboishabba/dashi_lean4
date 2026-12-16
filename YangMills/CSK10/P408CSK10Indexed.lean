import YangMills.CSK10.P408CSK10Bidi

/-! Indexed physical-producer boundary for the CSK10 bidi consumer.

This module is intentionally separate from the scalar consumer.  It makes the
ordered cutoff/volume/late-witness quantifier explicit, while leaving the
uniform analytical reserve as a premise rather than silently proving it.
-/
namespace DASHI.YM.P408

structure CSK10IndexedPhysicalReserveFamily (ι : Type) [Nonempty ι] where
  D : ι → ℝ
  effectiveCost : ι → ℝ
  E : ι → ℝ
  delta : ι → ℝ
  normalization : ι → ℝ
  movingMarkResidual : ι → ℝ
  normalizationResidual : ι → ℝ
  asymptoticResidual : ι → ℝ
  positiveD : ∀ i, 0 < D i
  positiveDelta : ∀ i, 0 < delta i
  literalMarkedNormalization : ∀ i, 0 < normalization i
  sameNormalization : ∀ i, D i = normalization i
  movingMarkResidualNonnegative : ∀ i, 0 ≤ movingMarkResidual i
  normalizationResidualNonnegative : ∀ i, 0 ≤ normalizationResidual i
  asymptoticResidualNonnegative : ∀ i, 0 ≤ asymptoticResidual i
  combinedResidualPaid :
    ∀ i, movingMarkResidual i + normalizationResidual i
      + asymptoticResidual i ≤ delta i / 2
  reserve : ∀ i, delta i * D i ≤ effectiveCost i
  gb3Receiver : ∀ i, 4 * effectiveCost i ≤ E i

def CSK10IndexedPhysicalReserveFamily.featureAt
    (w : CSK10IndexedPhysicalReserveFamily ι) (i : ι) :
    CSK10FeatureVisibilityData :=
  { D := w.D i
  , E := w.E i
  , delta := w.delta i
  , effectiveCost := w.effectiveCost i
  , normalization := w.normalization i
  , positiveD := w.positiveD i
  , positiveDelta := w.positiveDelta i
  , literalMarkedNormalization := w.literalMarkedNormalization i
  , sameNormalization := w.sameNormalization i
  , featureCertificate := w.reserve i
  , gb3Receiver := w.gb3Receiver i }

def CSK10IndexedPhysicalReserveFamily.paidRouteAt
    (w : CSK10IndexedPhysicalReserveFamily ι) (i : ι) :
    CSK10PaidForwardRoute :=
  { route := .feature (w.featureAt i)
  , movingMarkResidual := w.movingMarkResidual i
  , normalizationResidual := w.normalizationResidual i
      + w.asymptoticResidual i
  , movingMarkResidualNonnegative := w.movingMarkResidualNonnegative i
  , normalizationResidualNonnegative :=
      add_nonneg (w.normalizationResidualNonnegative i)
        (w.asymptoticResidualNonnegative i)
  , combinedResidualPaid := by
      simpa using w.combinedResidualPaid i }

theorem indexedReserveProducesSameWitness
    (w : CSK10IndexedPhysicalReserveFamily ι)
    (i : ι)
    (rate : ℝ)
    (slowReceiver :
      (w.paidRouteAt i).route.floorData.E ≤
        (rate + (w.paidRouteAt i).movingMarkResidual
          + (w.paidRouteAt i).normalizationResidual)
          * (w.paidRouteAt i).route.floorData.D)
    (rateBudget : rate ≤ (w.paidRouteAt i).route.floorData.delta / 4) :
    CSK10SameWitnessData := by
  exact (w.paidRouteAt i).sameWitness rate slowReceiver rateBudget

theorem indexedReserveContradictsBackward
    (w : CSK10IndexedPhysicalReserveFamily ι)
    (i : ι)
    (rate : ℝ)
    (slowReceiver :
      (w.paidRouteAt i).route.floorData.E ≤
        (rate + (w.paidRouteAt i).movingMarkResidual
          + (w.paidRouteAt i).normalizationResidual)
          * (w.paidRouteAt i).route.floorData.D)
    (rateBudget : rate ≤ (w.paidRouteAt i).route.floorData.delta / 4) :
    False := by
  exact sameWitnessFloorContradictsSlowReceiver
    (w.indexedReserveProducesSameWitness i rate slowReceiver rateBudget)

theorem indexedReserveFamilyContradicts
    (w : CSK10IndexedPhysicalReserveFamily ι)
    (rate : ι → ℝ)
    (slowReceiver : ∀ i,
      (w.paidRouteAt i).route.floorData.E ≤
        (rate i + (w.paidRouteAt i).movingMarkResidual
          + (w.paidRouteAt i).normalizationResidual)
          * (w.paidRouteAt i).route.floorData.D)
    (rateBudget : ∀ i,
      rate i ≤ (w.paidRouteAt i).route.floorData.delta / 4) :
    False := by
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  exact indexedReserveContradictsBackward w i (rate i)
    (slowReceiver i) (rateBudget i)

end DASHI.YM.P408
