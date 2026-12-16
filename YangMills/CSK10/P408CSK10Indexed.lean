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
  p33Hessian : ι → ℝ
  movingMarkResidual : ι → ℝ
  normalizationResidual : ι → ℝ
  positiveD : ∀ i, 0 < D i
  positiveDelta : ∀ i, 0 < delta i
  literalMarkedNormalization : ∀ i, 0 < normalization i
  sameNormalization : ∀ i, D i = normalization i
  movingMarkResidualNonnegative : ∀ i, 0 ≤ movingMarkResidual i
  normalizationResidualNonnegative : ∀ i, 0 ≤ normalizationResidual i
  combinedResidualPaid : ∀ i,
    movingMarkResidual i + normalizationResidual i
      ≤ delta i / 8
  p33Floor : ∀ i, delta i * D i ≤ p33Hessian i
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
  , floor := le_trans (w.p33Floor i) (w.p33HessianToResponse i) }

def CSK10IndexedP33Family.toPaidRouteFamily
    (w : CSK10IndexedP33Family ι) :
    CSK10IndexedPaidRouteFamily ι :=
  { route := fun i => .p33 (w.p33At i)
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := w.normalizationResidual
  , movingMarkResidualNonnegative := w.movingMarkResidualNonnegative
  , normalizationResidualNonnegative :=
      w.normalizationResidualNonnegative
  , combinedResidualPaid := w.combinedResidualPaid }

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
      simpa [add_assoc] using w.combinedResidualPaid i }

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

end DASHI.YM.P408
