import YangMills.CSK10.P408CSK10Bidi

/-! Indexed physical-producer boundary for the CSK10 bidi consumer.

This module is intentionally separate from the scalar consumer.  It makes the
ordered cutoff/volume/late-witness quantifier explicit, while leaving the
uniform analytical reserve as a premise rather than silently proving it.
-/
namespace DASHI.YM.P408

variable {ι : Type} [Nonempty ι]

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
      have h := w.combinedResidualPaid i
      convert h using 1 <;> try ring
      simp only [CSK10ForwardRoute.floorData,
        CSK10IndexedPhysicalReserveFamily.featureAt]
      ring_nf }

noncomputable def indexedReserveProducesSameWitness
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
    (indexedReserveProducesSameWitness w i rate slowReceiver rateBudget)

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

/-!
General indexed route family.

The feature and far-band certificates are two forward producers for the same
consumer.  This record makes that disjunction explicit at the ordered-family
level: the route may vary with the index, but `D`, `E`, `delta`, normalization,
and both paid residuals are still read from one route object at that index.
No route is allowed to replace the witness or renormalize `D` between the
forward and backward edges.
-/
structure CSK10IndexedPaidRouteFamily (ι : Type) [Nonempty ι] where
  route : ι → CSK10ForwardRoute
  movingMarkResidual : ι → ℝ
  normalizationResidual : ι → ℝ
  movingMarkResidualNonnegative : ∀ i, 0 ≤ movingMarkResidual i
  normalizationResidualNonnegative : ∀ i, 0 ≤ normalizationResidual i
  combinedResidualPaid : ∀ i,
    movingMarkResidual i + normalizationResidual i
      ≤ (route i).floorData.delta / 8

def CSK10IndexedPaidRouteFamily.paidRouteAt
    (w : CSK10IndexedPaidRouteFamily ι) (i : ι) :
    CSK10PaidForwardRoute :=
  { route := w.route i
  , movingMarkResidual := w.movingMarkResidual i
  , normalizationResidual := w.normalizationResidual i
  , movingMarkResidualNonnegative :=
      w.movingMarkResidualNonnegative i
  , normalizationResidualNonnegative :=
      w.normalizationResidualNonnegative i
  , combinedResidualPaid := w.combinedResidualPaid i }

/-!
Indexed far-band producer.  The crossing route is kept separate from the
feature route: it transports the same literal `D` through a spectral
share/gain floor, with moving-mark and normalization residuals paid before
the shared backward receiver.
-/
structure CSK10IndexedFarBandFamily (ι : Type) [Nonempty ι] where
  value : ι → CSK10FarBandData
  movingMarkResidual : ι → ℝ
  normalizationResidual : ι → ℝ
  asymptoticResidual : ι → ℝ
  movingMarkResidualNonnegative : ∀ i, 0 ≤ movingMarkResidual i
  normalizationResidualNonnegative : ∀ i, 0 ≤ normalizationResidual i
  asymptoticResidualNonnegative : ∀ i, 0 ≤ asymptoticResidual i

def CSK10IndexedFarBandFamily.localDelta
    (w : CSK10IndexedFarBandFamily ι) (i : ι) : ℝ :=
  (w.value i).gain * (w.value i).kappa

/-!
Uniform far-band producer.  A common `deltaG` is required below every
index-local gain-times-share coefficient; the route is switched to the
dedicated `.uniformFarBand` constructor so the common floor, rather than a
local coefficient, reaches the same-witness backward edge.
-/
structure CSK10UniformFarBandProducer (ι : Type) [Nonempty ι] where
  deltaG : ℝ
  family : CSK10IndexedFarBandFamily ι
  positiveDeltaG : 0 < deltaG
  uniformLocalDelta : ∀ i, deltaG ≤ family.localDelta i
  uniformPaidResidual : ∀ i,
    family.movingMarkResidual i + family.normalizationResidual i
      + family.asymptoticResidual i
      ≤ deltaG / 8

theorem CSK10UniformFarBandProducer.uniformFloor
    (w : CSK10UniformFarBandProducer ι) (i : ι) :
    w.deltaG * (w.family.value i).D ≤ (w.family.value i).E := by
  have hD : 0 ≤ (w.family.value i).D :=
    le_of_lt (w.family.value i).positiveD
  have hlocal := farBandSuppliesForwardFloor (w.family.value i)
  exact le_trans
    (mul_le_mul_of_nonneg_right (w.uniformLocalDelta i) hD)
    hlocal

def CSK10UniformFarBandProducer.uniformRouteAt
    (w : CSK10UniformFarBandProducer ι) (i : ι) :
    CSK10ForwardRoute :=
  .uniformFarBand (w.family.value i) w.deltaG w.positiveDeltaG
    (w.uniformFloor i)

def CSK10UniformFarBandProducer.toPaidRouteFamily
    (w : CSK10UniformFarBandProducer ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := w.uniformRouteAt
  , movingMarkResidual := w.family.movingMarkResidual
  , normalizationResidual := fun i =>
      w.family.normalizationResidual i + w.family.asymptoticResidual i
  , movingMarkResidualNonnegative :=
      w.family.movingMarkResidualNonnegative
  , normalizationResidualNonnegative :=
      fun i => add_nonneg (w.family.normalizationResidualNonnegative i)
        (w.family.asymptoticResidualNonnegative i)
  , combinedResidualPaid := fun i => by
      simpa [CSK10UniformFarBandProducer.uniformRouteAt, add_assoc]
        using w.uniformPaidResidual i }

/-!
Indexed same-object feature producer.  This is the direct family form of
the P0 target: each index carries the literal Gram reserve, its conditional
dual response, the same `D=M+ε`, and the residual identity.  Projection to a
paid route is structural and cannot replace the index's witness or
normalization.  The family is still a producer input; no uniform existence
claim is manufactured here.
-/
structure CSK10IndexedSameObjectFeatureFamily (ι : Type) [Nonempty ι] where
  value : ι → CSK10SameObjectFeatureVisibilityData

def CSK10IndexedSameObjectFeatureFamily.toPaidRouteFamily
    (w : CSK10IndexedSameObjectFeatureFamily ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := fun i => .sameObjectFeature (w.value i)
  , movingMarkResidual := fun i => (w.value i).movingMarkResidual
  , normalizationResidual := fun i => (w.value i).normalizationResidual
  , movingMarkResidualNonnegative := fun i =>
      (w.value i).movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      (w.value i).normalizationResidualNonnegative
  , combinedResidualPaid := fun i =>
      (w.value i).paidResidualBudget }

/-!
Uniform same-object feature producer.  The local feature reserve already
includes the signed-centering remainder; this wrapper requires one common
net `deltaG` below every local `(delta - remainder)` and pays the additional
ordered-limit residual before entering the shared bidi route.
-/
structure CSK10UniformSameObjectFeatureProducer
    (ι : Type) [Nonempty ι] where
  deltaG : ℝ
  family : CSK10IndexedSameObjectFeatureFamily ι
  asymptoticResidual : ι → ℝ
  asymptoticResidualNonnegative : ∀ i, 0 ≤ asymptoticResidual i
  positiveDeltaG : 0 < deltaG
  uniformNetDelta : ∀ i,
    deltaG ≤ (family.value i).delta - (family.value i).remainder
  uniformPaidResidual : ∀ i,
    (family.value i).movingMarkResidual
      + (family.value i).normalizationResidual
      + asymptoticResidual i ≤ deltaG / 8

theorem CSK10UniformSameObjectFeatureProducer.uniformFloor
    (w : CSK10UniformSameObjectFeatureProducer ι) (i : ι) :
    w.deltaG * (w.family.value i).D ≤ (w.family.value i).E := by
  have hD : 0 ≤ (w.family.value i).D :=
    le_of_lt (w.family.value i).positiveD
  have hlocal := sameObjectFeatureVisibilitySuppliesForwardFloor
    (w.family.value i)
  have hlocal' : ((w.family.value i).delta - (w.family.value i).remainder)
      * (w.family.value i).D ≤ (w.family.value i).E := by
    simpa [sub_mul] using hlocal
  exact le_trans
    (mul_le_mul_of_nonneg_right (w.uniformNetDelta i) hD)
    hlocal'

def CSK10UniformSameObjectFeatureProducer.uniformRouteAt
    (w : CSK10UniformSameObjectFeatureProducer ι) (i : ι) :
    CSK10ForwardRoute :=
  .uniformFeature (w.family.value i) w.deltaG w.positiveDeltaG
    (w.uniformFloor i)

def CSK10UniformSameObjectFeatureProducer.toPaidRouteFamily
    (w : CSK10UniformSameObjectFeatureProducer ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := w.uniformRouteAt
  , movingMarkResidual := fun i =>
      (w.family.value i).movingMarkResidual
  , normalizationResidual := fun i =>
      (w.family.value i).normalizationResidual + w.asymptoticResidual i
  , movingMarkResidualNonnegative := fun i =>
      (w.family.value i).movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      add_nonneg (w.family.value i).normalizationResidualNonnegative
        (w.asymptoticResidualNonnegative i)
  , combinedResidualPaid := fun i => by
      simpa [CSK10UniformSameObjectFeatureProducer.uniformRouteAt, add_assoc]
        using w.uniformPaidResidual i }

theorem indexedSameObjectFeatureFamilyProducesSameWitness
    (w : CSK10IndexedSameObjectFeatureFamily ι)
    (i : ι)
    (rate : ℝ)
    (slowReceiver :
      (w.toPaidRouteFamily.paidRouteAt i).route.floorData.E ≤
        (rate + (w.toPaidRouteFamily.paidRouteAt i).movingMarkResidual
          + (w.toPaidRouteFamily.paidRouteAt i).normalizationResidual)
          * (w.toPaidRouteFamily.paidRouteAt i).route.floorData.D)
    (rateBudget :
      rate ≤ (w.toPaidRouteFamily.paidRouteAt i).route.floorData.delta / 4) :
    False := by
  exact paidForwardRouteContradictsBackward
    (w.toPaidRouteFamily.paidRouteAt i) rate slowReceiver rateBudget

/-!
Indexed Ward-frame producer.  The source-level opposite-edge frame is useful
only when the complete moving CSK10 seam score is represented in the same
elementary-plaquette span.  This family preserves that premise, the literal
normalization, and both paid residuals at every ordered index; it does not
invent the span identification or the uniform coefficient budget.
-/
structure CSK10IndexedWardFrameFamily (ι : Type) [Nonempty ι] where
  value : ι → CSK10WardFrameVisibilityData

def CSK10IndexedWardFrameFamily.toPaidRouteFamily
    (w : CSK10IndexedWardFrameFamily ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := fun i => .wardFrame (w.value i)
  , movingMarkResidual := fun i => (w.value i).movingMarkResidual
  , normalizationResidual := fun i => (w.value i).normalizationResidual
  , movingMarkResidualNonnegative := fun i =>
      (w.value i).movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      (w.value i).normalizationResidualNonnegative
  , combinedResidualPaid := fun i => (w.value i).paidResidualBudget }

theorem indexedWardFrameFamilyProducesSameWitness
    (w : CSK10IndexedWardFrameFamily ι)
    (i : ι)
    (rate : ℝ)
    (slowReceiver :
      (w.toPaidRouteFamily.paidRouteAt i).route.floorData.E ≤
        (rate + (w.toPaidRouteFamily.paidRouteAt i).movingMarkResidual
          + (w.toPaidRouteFamily.paidRouteAt i).normalizationResidual)
          * (w.toPaidRouteFamily.paidRouteAt i).route.floorData.D)
    (rateBudget :
      rate ≤ (w.toPaidRouteFamily.paidRouteAt i).route.floorData.delta / 4) :
    False := by
  exact paidForwardRouteContradictsBackward
    (w.toPaidRouteFamily.paidRouteAt i) rate slowReceiver rateBudget

/-!
Indexed physical-insertion producer.  Unlike the older Ward-frame family,
this object consumes the complete CSK10 insertion bridge directly.  Thus the
conditional span premise, the literal normalization, and the alpha/beta
response scaling travel with the actual seam object before the common
`deltaG` is applied.  The two uniform fields are exactly the remaining P0
quantifiers: one common positive reserve and one common residual budget.
-/
structure CSK10IndexedPhysicalInsertionSpanFamily
    (ι : Type) [Nonempty ι] where
  value : ι → CSK10PhysicalInsertionSpanBridge

def CSK10IndexedPhysicalInsertionSpanFamily.toPaidRouteFamily
    (w : CSK10IndexedPhysicalInsertionSpanFamily ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := fun i => .physicalSpan (w.value i)
      (by
        have ha := (w.value i).positiveAlpha
        have hb := (w.value i).positiveBeta
        positivity)
  , movingMarkResidual := fun i => (w.value i).movingMarkResidual
  , normalizationResidual := fun i => (w.value i).normalizationResidual
  , movingMarkResidualNonnegative := fun i =>
      (w.value i).movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      (w.value i).normalizationResidualNonnegative
  , combinedResidualPaid := fun i => by
      simpa [CSK10ForwardRoute.floorData] using
      (w.value i).paidResidualBudget }

structure CSK10UniformPhysicalInsertionSpanProducer
    (ι : Type) [Nonempty ι] where
  deltaG : ℝ
  family : CSK10IndexedPhysicalInsertionSpanFamily ι
  asymptoticResidual : ι → ℝ
  asymptoticResidualNonnegative : ∀ i, 0 ≤ asymptoticResidual i
  positiveDeltaG : 0 < deltaG
  uniformReserve : ∀ i,
    deltaG ≤ (family.value i).alpha ^ 2 / (family.value i).beta
  uniformPaidResidual : ∀ i,
    (family.value i).movingMarkResidual
      + (family.value i).normalizationResidual
      + asymptoticResidual i ≤ deltaG / 8

theorem CSK10UniformPhysicalInsertionSpanProducer.uniformEffectiveCostFloor
    (w : CSK10UniformPhysicalInsertionSpanProducer ι) (i : ι) :
    w.deltaG * (w.family.value i).D ≤ (w.family.value i).effectiveCost := by
  have hlocal := wardFrameRelativeEffectiveCostFloor
    (w.family.value i).toRelativeData
  have hD : 0 ≤ (w.family.value i).D :=
    le_of_lt (w.family.value i).positiveD
  exact le_trans
    (mul_le_mul_of_nonneg_right (w.uniformReserve i) hD)
    hlocal

theorem CSK10UniformPhysicalInsertionSpanProducer.uniformForwardFloor
    (w : CSK10UniformPhysicalInsertionSpanProducer ι) (i : ι) :
    w.deltaG * (w.family.value i).D ≤ (w.family.value i).E := by
  exact le_trans (w.uniformEffectiveCostFloor i)
    (w.family.value i).effectiveCostToPhysical

def CSK10UniformPhysicalInsertionSpanProducer.uniformRouteAt
    (w : CSK10UniformPhysicalInsertionSpanProducer ι) (i : ι) :
    CSK10ForwardRoute :=
  .uniformPhysicalSpan (w.family.value i) w.deltaG w.positiveDeltaG
    (w.uniformForwardFloor i)

def CSK10UniformPhysicalInsertionSpanProducer.toPaidRouteFamily
    (w : CSK10UniformPhysicalInsertionSpanProducer ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := w.uniformRouteAt
  , movingMarkResidual := fun i =>
      (w.family.value i).movingMarkResidual
  , normalizationResidual := fun i =>
      (w.family.value i).normalizationResidual + w.asymptoticResidual i
  , movingMarkResidualNonnegative := fun i =>
      (w.family.value i).movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      add_nonneg (w.family.value i).normalizationResidualNonnegative
        (w.asymptoticResidualNonnegative i)
  , combinedResidualPaid := fun i => by
      simpa [CSK10UniformPhysicalInsertionSpanProducer.uniformRouteAt, add_assoc]
        using w.uniformPaidResidual i }

/-!
Uniform producer wrapper.  An indexed family with unrelated positive deltas
is not yet the P0 statement.  This wrapper exposes one group-level `deltaG`
and requires every local net delta to dominate it on the same witness.
-/
structure CSK10UniformWardFrameProducer (ι : Type) [Nonempty ι] where
  deltaG : ℝ
  family : CSK10IndexedWardFrameFamily ι
  positiveDeltaG : 0 < deltaG
  uniformNetDelta : ∀ i,
    deltaG ≤ (family.value i).delta - (family.value i).remainder
  uniformPaidResidual : ∀ i,
    (family.value i).movingMarkResidual
      + (family.value i).normalizationResidual ≤ deltaG / 8

theorem CSK10UniformWardFrameProducer.uniformEffectiveCostFloor
    (w : CSK10UniformWardFrameProducer ι) (i : ι) :
    w.deltaG * (w.family.value i).D ≤ (w.family.value i).effectiveCost := by
  have hlocal := wardFrameVisibilitySuppliesEffectiveCostFloor
    (w.family.value i)
  have hD : 0 ≤ (w.family.value i).D :=
    le_of_lt (w.family.value i).positiveD
  nlinarith [hlocal, w.uniformNetDelta i]

theorem CSK10UniformWardFrameProducer.uniformForwardFloor
    (w : CSK10UniformWardFrameProducer ι) (i : ι) :
    w.deltaG * (w.family.value i).D ≤ (w.family.value i).E := by
  have hcost := w.uniformEffectiveCostFloor i
  exact le_trans hcost (w.family.value i).gb3Receiver

def CSK10UniformWardFrameProducer.uniformRouteAt
    (w : CSK10UniformWardFrameProducer ι) (i : ι) :
    CSK10ForwardRoute :=
  .uniformWard (w.family.value i) w.deltaG w.positiveDeltaG
    (w.uniformForwardFloor i)

def CSK10UniformWardFrameProducer.toPaidRouteFamily
    (w : CSK10UniformWardFrameProducer ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := w.uniformRouteAt
  , movingMarkResidual := fun i =>
      (w.family.value i).movingMarkResidual
  , normalizationResidual := fun i =>
      (w.family.value i).normalizationResidual
  , movingMarkResidualNonnegative := fun i =>
      (w.family.value i).movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      (w.family.value i).normalizationResidualNonnegative
  , combinedResidualPaid := fun i => by
      simpa [CSK10UniformWardFrameProducer.uniformRouteAt]
        using w.uniformPaidResidual i }

/-!
Indexed P33 producer boundary.

The Agda owners
`BalabanP33LiteralPhysicalPerturbationAdapterExact` and
`BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact` keep the
Wilson Hessian and physical perturbation on one background.  Their remaining
family leaf is the construction of the selected plaquette family.  This
record is the exact Lean handoff for that leaf: it does not manufacture the
family, but once supplied it projects directly to `.p33` and cannot
accidentally pass through TG141 effective-cost fields.
-/
structure CSK10IndexedP33Family (ι : Type) [Nonempty ι] where
  D : ι → ℝ
  E : ι → ℝ
  delta : ι → ℝ
  normalization : ι → ℝ
  p33BondNormSq : ι → ℝ
  p33Hessian : ι → ℝ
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
  combinedResidualPaid : ∀ i,
    movingMarkResidual i + normalizationResidual i + asymptoticResidual i
      ≤ delta i / 8
  p33BondFloor : ∀ i,
    delta i * p33BondNormSq i ≤ p33Hessian i
  markedDToBond : ∀ i, D i ≤ p33BondNormSq i
  p33HessianToResponse : ∀ i, p33Hessian i ≤ E i

def CSK10IndexedP33Family.p33At
    (w : CSK10IndexedP33Family ι) (i : ι) :
    CSK10P33ForwardData :=
  { D := w.D i
  , E := w.E i
  , delta := w.delta i
  , normalization := w.normalization i
  , positiveD := w.positiveD i
  , positiveDelta := w.positiveDelta i
  , literalMarkedNormalization := w.literalMarkedNormalization i
  , sameNormalization := w.sameNormalization i
  , floor := le_trans
      (le_trans
        (mul_le_mul_of_nonneg_left (w.markedDToBond i)
          (le_of_lt (w.positiveDelta i)))
        (w.p33BondFloor i))
      (w.p33HessianToResponse i) }

def CSK10IndexedP33Family.toPaidRouteFamily
    (w : CSK10IndexedP33Family ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := fun i => .p33 (w.p33At i)
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := fun i =>
      w.normalizationResidual i + w.asymptoticResidual i
  , movingMarkResidualNonnegative := w.movingMarkResidualNonnegative
  , normalizationResidualNonnegative :=
      fun i => add_nonneg (w.normalizationResidualNonnegative i)
        (w.asymptoticResidualNonnegative i)
  , combinedResidualPaid := by
      intro i
      simpa [add_assoc, CSK10ForwardRoute.floorData] using
        w.combinedResidualPaid i }

theorem indexedP33FamilyProducesSameWitness
    (w : CSK10IndexedP33Family ι)
    (i : ι)
    (rate : ℝ)
    (slowReceiver :
      (w.toPaidRouteFamily.paidRouteAt i).route.floorData.E ≤
        (rate + (w.toPaidRouteFamily.paidRouteAt i).movingMarkResidual
          + (w.toPaidRouteFamily.paidRouteAt i).normalizationResidual)
          * (w.toPaidRouteFamily.paidRouteAt i).route.floorData.D)
    (rateBudget :
      rate ≤ (w.toPaidRouteFamily.paidRouteAt i).route.floorData.delta / 4) :
    False := by
  exact paidForwardRouteContradictsBackward
    (w.toPaidRouteFamily.paidRouteAt i) rate slowReceiver rateBudget

/-!
Uniform P33 producer.  This is the direct-Hessian counterpart of the uniform
Ward and insertion-span producers above: the local Hessian/bond/marked-D
transport is preserved, while one common `deltaG` and one common residual
budget are consumed by the route sent to GB1.
-/
structure CSK10UniformP33Producer (ι : Type) [Nonempty ι] where
  deltaG : ℝ
  family : CSK10IndexedP33Family ι
  positiveDeltaG : 0 < deltaG
  uniformLocalDelta : ∀ i, deltaG ≤ (family.delta i)
  uniformPaidResidual : ∀ i,
    family.movingMarkResidual i
      + family.normalizationResidual i
      + family.asymptoticResidual i ≤ deltaG / 8

theorem CSK10UniformP33Producer.uniformFloor
    (w : CSK10UniformP33Producer ι) (i : ι) :
    w.deltaG * (w.family.D i) ≤ w.family.E i := by
  have hD : 0 ≤ w.family.D i := le_of_lt (w.family.positiveD i)
  have hlocal := (w.family.p33At i).floor
  exact le_trans
    (mul_le_mul_of_nonneg_right (w.uniformLocalDelta i) hD)
    hlocal

def CSK10UniformP33Producer.uniformRouteAt
    (w : CSK10UniformP33Producer ι) (i : ι) :
    CSK10ForwardRoute :=
  .uniformP33 (w.family.p33At i) w.deltaG w.positiveDeltaG
    (w.uniformFloor i)

def CSK10UniformP33Producer.toPaidRouteFamily
    (w : CSK10UniformP33Producer ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := w.uniformRouteAt
  , movingMarkResidual := w.family.movingMarkResidual
  , normalizationResidual := fun i =>
      w.family.normalizationResidual i + w.family.asymptoticResidual i
  , movingMarkResidualNonnegative :=
      w.family.movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      add_nonneg (w.family.normalizationResidualNonnegative i)
        (w.family.asymptoticResidualNonnegative i)
  , combinedResidualPaid := fun i => by
      simpa [CSK10UniformP33Producer.uniformRouteAt, add_assoc]
        using w.uniformPaidResidual i }

/-!
Source-shaped P33 producer.  The selected owner naturally emits a common
Hessian floor against the physical bond norm, not necessarily a local
CSK10-delta field.  This adapter consumes that certificate directly, using
the already explicit marked-D-to-bond transport and the same residual budget.
-/
structure CSK10UniformP33BondProducer (ι : Type) [Nonempty ι] where
  deltaG : ℝ
  family : CSK10IndexedP33Family ι
  positiveDeltaG : 0 < deltaG
  uniformBondFloor : ∀ i,
    deltaG * family.p33BondNormSq i ≤ family.p33Hessian i
  uniformPaidResidual : ∀ i,
    family.movingMarkResidual i
      + family.normalizationResidual i
      + family.asymptoticResidual i ≤ deltaG / 8

def CSK10UniformP33BondProducer.p33At
    (w : CSK10UniformP33BondProducer ι) (i : ι) :
    CSK10P33ForwardData :=
  { D := w.family.D i
  , E := w.family.E i
  , delta := w.deltaG
  , normalization := w.family.normalization i
  , positiveD := w.family.positiveD i
  , positiveDelta := w.positiveDeltaG
  , literalMarkedNormalization :=
      w.family.literalMarkedNormalization i
  , sameNormalization := w.family.sameNormalization i
  , floor := le_trans
      (le_trans
        (mul_le_mul_of_nonneg_left (w.family.markedDToBond i)
          (le_of_lt w.positiveDeltaG))
        (w.uniformBondFloor i))
      (w.family.p33HessianToResponse i) }

def CSK10UniformP33BondProducer.uniformRouteAt
    (w : CSK10UniformP33BondProducer ι) (i : ι) :
    CSK10ForwardRoute :=
  .uniformP33 (w.p33At i) w.deltaG w.positiveDeltaG
    (by simpa using (w.p33At i).floor)

def CSK10UniformP33BondProducer.toPaidRouteFamily
    (w : CSK10UniformP33BondProducer ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := w.uniformRouteAt
  , movingMarkResidual := w.family.movingMarkResidual
  , normalizationResidual := fun i =>
      w.family.normalizationResidual i + w.family.asymptoticResidual i
  , movingMarkResidualNonnegative :=
      w.family.movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      add_nonneg (w.family.normalizationResidualNonnegative i)
        (w.family.asymptoticResidualNonnegative i)
  , combinedResidualPaid := fun i => by
      simpa [CSK10UniformP33BondProducer.uniformRouteAt,
        CSK10UniformP33BondProducer.p33At, add_assoc]
        using w.uniformPaidResidual i }

def CSK10IndexedPhysicalReserveFamily.toPaidRouteFamily
    (w : CSK10IndexedPhysicalReserveFamily ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := fun i => .feature (w.featureAt i)
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := fun i =>
      w.normalizationResidual i + w.asymptoticResidual i
  , movingMarkResidualNonnegative := w.movingMarkResidualNonnegative
  , normalizationResidualNonnegative := fun i =>
      add_nonneg (w.normalizationResidualNonnegative i)
        (w.asymptoticResidualNonnegative i)
  , combinedResidualPaid := by
      intro i
      have h := w.combinedResidualPaid i
      convert h using 1 <;> try ring
      simp only [CSK10ForwardRoute.floorData,
        CSK10IndexedPhysicalReserveFamily.featureAt]
      ring_nf }

/-!
The indexed family now exposes the literal middle node directly.  The
backward requirement is supplied at the same index, and the three equality
proofs plus residual identity are explicit arguments to the weld.  No family
projection is allowed to manufacture equality of marks or normalization.
-/
structure CSK10BidiIntermediateFamily (ι : Type) [Nonempty ι] where
  node : ι → CSK10BidiIntermediate

theorem CSK10BidiIntermediateFamily.contradicts
    (w : CSK10BidiIntermediateFamily ι) : False := by
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  exact bidiIntermediateContradicts (w.node i)

noncomputable def CSK10IndexedPaidRouteFamily.toIntermediateAt
    (w : CSK10IndexedPaidRouteFamily ι) (i : ι)
    (backward : CSK10BackwardRequirement)
    (sameD : (w.paidRouteAt i).route.floorData.D = backward.D)
    (sameE : (w.paidRouteAt i).route.floorData.E = backward.E)
    (sameDelta : (w.paidRouteAt i).route.floorData.delta = backward.delta)
    (remainderIdentity :
      backward.remainder =
        (w.paidRouteAt i).movingMarkResidual
          + (w.paidRouteAt i).normalizationResidual) :
    CSK10BidiIntermediate :=
  (w.paidRouteAt i).toIntermediate backward sameD sameE sameDelta
    remainderIdentity

noncomputable def CSK10IndexedPaidRouteFamily.toIntermediateFamily
    (w : CSK10IndexedPaidRouteFamily ι)
    (backward : ∀ i, CSK10BackwardRequirement)
    (sameD : ∀ i,
      (w.paidRouteAt i).route.floorData.D = (backward i).D)
    (sameE : ∀ i,
      (w.paidRouteAt i).route.floorData.E = (backward i).E)
    (sameDelta : ∀ i,
      (w.paidRouteAt i).route.floorData.delta = (backward i).delta)
    (remainderIdentity : ∀ i,
      (backward i).remainder =
        (w.paidRouteAt i).movingMarkResidual
          + (w.paidRouteAt i).normalizationResidual) :
    CSK10BidiIntermediateFamily ι :=
  { node := fun i => w.toIntermediateAt i (backward i)
      (sameD i) (sameE i) (sameDelta i) (remainderIdentity i) }

/-!
Indexed GB1 receiver.  The backward edge is generated from the same paid
route, so its `D`, `E`, delta, and residual are definitionally the route's
fields.  The rate envelope retains the GB1 ratio and its ordered-limit error
as explicit data rather than replacing them by a scalar asymptotic slogan.
-/
structure CSK10IndexedGB1Receiver
    (w : CSK10IndexedPaidRouteFamily ι) where
  v : ℝ
  positiveV : 0 < v
  vBelowOne : v < 1
  rate : ι → ℝ
  rateResidual : ι → ℝ
  rateResidualNonnegative : ∀ i, 0 ≤ rateResidual i
  rateEnvelope : ∀ i,
    rate i ≤ (1 - v) ^ 2 / v + rateResidual i
  slowReceiver : ∀ i,
    (w.paidRouteAt i).route.floorData.E ≤
      (rate i + (w.paidRouteAt i).movingMarkResidual
        + (w.paidRouteAt i).normalizationResidual)
        * (w.paidRouteAt i).route.floorData.D
  rateBudget : ∀ i,
    rate i ≤ (w.paidRouteAt i).route.floorData.delta / 4

noncomputable def CSK10IndexedGB1Receiver.backwardAt
    (w : CSK10IndexedPaidRouteFamily ι)
    (receiver : CSK10IndexedGB1Receiver w) (i : ι) :
    CSK10BackwardRequirement :=
  { D := (w.paidRouteAt i).route.floorData.D
  , E := (w.paidRouteAt i).route.floorData.E
  , delta := (w.paidRouteAt i).route.floorData.delta
  , rate := receiver.rate i
  , remainder :=
      (w.paidRouteAt i).movingMarkResidual
        + (w.paidRouteAt i).normalizationResidual
  , positiveD := (w.paidRouteAt i).route.floorData.positiveD
  , positiveDelta := (w.paidRouteAt i).route.floorData.positiveDelta
  , slowReceiver := by
      simpa [add_assoc] using receiver.slowReceiver i
  , rateBudget := receiver.rateBudget i
  , remainderBudget := (w.paidRouteAt i).combinedResidualPaid
  , remainderNonnegative := add_nonneg
      (w.paidRouteAt i).movingMarkResidualNonnegative
      (w.paidRouteAt i).normalizationResidualNonnegative }

noncomputable def CSK10IndexedGB1Receiver.thresholdAt
    (w : CSK10IndexedPaidRouteFamily ι)
    (receiver : CSK10IndexedGB1Receiver w) (i : ι) :
    CSK10ThresholdData :=
  { D := (w.paidRouteAt i).route.floorData.D
  , E := (w.paidRouteAt i).route.floorData.E
  , ratio := receiver.rate i
      + (w.paidRouteAt i).movingMarkResidual
      + (w.paidRouteAt i).normalizationResidual
  , delta := (w.paidRouteAt i).route.floorData.delta
  , positiveD := (w.paidRouteAt i).route.floorData.positiveD
  , forward := (w.paidRouteAt i).route.floorData.floor
  , backward := by
      simpa [add_assoc] using receiver.slowReceiver i
  , threshold := by
      have hRate := receiver.rateBudget i
      have hResidual := (w.paidRouteAt i).combinedResidualPaid
      have hDelta := (w.paidRouteAt i).route.floorData.positiveDelta
      nlinarith }

theorem CSK10IndexedGB1Receiver.thresholdContradicts
    (w : CSK10IndexedPaidRouteFamily ι)
    (receiver : CSK10IndexedGB1Receiver w) (i : ι) : False := by
  exact thresholdContradictsSameWitness (receiver.thresholdAt w i)

theorem CSK10IndexedGB1Receiver.thresholdFamilyContradicts
    (w : CSK10IndexedPaidRouteFamily ι)
    (receiver : CSK10IndexedGB1Receiver w) : False := by
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  exact receiver.thresholdContradicts w i

noncomputable def CSK10IndexedGB1Receiver.toIntermediateFamily
    (w : CSK10IndexedPaidRouteFamily ι)
    (receiver : CSK10IndexedGB1Receiver w) :
    CSK10BidiIntermediateFamily ι :=
  { node := fun i =>
      w.toIntermediateAt i (CSK10IndexedGB1Receiver.backwardAt w receiver i)
        rfl rfl rfl rfl }

theorem CSK10IndexedGB1Receiver.contradicts
    (w : CSK10IndexedPaidRouteFamily ι)
    (receiver : CSK10IndexedGB1Receiver w) : False := by
  exact CSK10BidiIntermediateFamily.contradicts
    (receiver.toIntermediateFamily w)

theorem CSK10IndexedPaidRouteFamily.intermediateContradicts
    (w : CSK10IndexedPaidRouteFamily ι) (i : ι)
    (backward : CSK10BackwardRequirement)
    (sameD : (w.paidRouteAt i).route.floorData.D = backward.D)
    (sameE : (w.paidRouteAt i).route.floorData.E = backward.E)
    (sameDelta : (w.paidRouteAt i).route.floorData.delta = backward.delta)
    (remainderIdentity :
      backward.remainder =
        (w.paidRouteAt i).movingMarkResidual
          + (w.paidRouteAt i).normalizationResidual) :
    False := by
  exact bidiIntermediateContradicts
    (w.toIntermediateAt i backward sameD sameE sameDelta remainderIdentity)

theorem CSK10IndexedPaidRouteFamily.intermediateFamilyContradicts
    (w : CSK10IndexedPaidRouteFamily ι)
    (backward : ∀ i, CSK10BackwardRequirement)
    (sameD : ∀ i,
      (w.paidRouteAt i).route.floorData.D = (backward i).D)
    (sameE : ∀ i,
      (w.paidRouteAt i).route.floorData.E = (backward i).E)
    (sameDelta : ∀ i,
      (w.paidRouteAt i).route.floorData.delta = (backward i).delta)
    (remainderIdentity : ∀ i,
      (backward i).remainder =
        (w.paidRouteAt i).movingMarkResidual
          + (w.paidRouteAt i).normalizationResidual) :
    False := by
  exact CSK10BidiIntermediateFamily.contradicts
    (w.toIntermediateFamily backward sameD sameE sameDelta remainderIdentity)

theorem indexedPaidRouteFamilyContradictsBackward
    (w : CSK10IndexedPaidRouteFamily ι)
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
  exact paidForwardRouteContradictsBackward
    (w.paidRouteAt i) (rate i) (slowReceiver i) (rateBudget i)

theorem CSK10UniformFarBandProducer.contradictsBackward
    (w : CSK10UniformFarBandProducer ι)
    (rate : ι → ℝ)
    (slowReceiver : ∀ i,
      (w.toPaidRouteFamily.paidRouteAt i).route.floorData.E ≤
        (rate i + (w.toPaidRouteFamily.paidRouteAt i).movingMarkResidual
          + (w.toPaidRouteFamily.paidRouteAt i).normalizationResidual)
          * (w.toPaidRouteFamily.paidRouteAt i).route.floorData.D)
    (rateBudget : ∀ i,
      rate i ≤ (w.toPaidRouteFamily.paidRouteAt i).route.floorData.delta / 4) :
    False := by
  exact indexedPaidRouteFamilyContradictsBackward
    w.toPaidRouteFamily rate slowReceiver rateBudget

end DASHI.YM.P408
