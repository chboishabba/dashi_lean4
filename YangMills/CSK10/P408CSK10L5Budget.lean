import YangMills.CSK10.P408CSK10Indexed

/-! Exact L5/B2 budget compiler.

The physical work is to establish `rawReserve` on the same late witness.
This module only proves the signed bookkeeping: private, collective, and
ordered-limit losses are subtracted from a gross margin before the result is
fed to the indexed CSK10 bidi consumer.  No loss term is silently discarded.
-/
namespace DASHI.YM.P408

structure CSK10IndexedL5Budget (ι : Type) [Nonempty ι] where
  D : ι → ℝ
  effectiveCost : ι → ℝ
  E : ι → ℝ
  normalization : ι → ℝ
  grossDelta : ι → ℝ
  movingMarkResidual : ι → ℝ
  normalizationResidual : ι → ℝ
  collectiveResidual : ι → ℝ
  asymptoticResidual : ι → ℝ
  positiveD : ∀ i, 0 < D i
  literalMarkedNormalization : ∀ i, 0 < normalization i
  sameNormalization : ∀ i, D i = normalization i
  residualsNonnegative : ∀ i,
    0 ≤ movingMarkResidual i ∧
    0 ≤ normalizationResidual i ∧
    0 ≤ collectiveResidual i ∧
    0 ≤ asymptoticResidual i
  rawReserve : ∀ i,
    grossDelta i * D i ≤ effectiveCost i +
      (collectiveResidual i + asymptoticResidual i) * D i
  netPositive : ∀ i,
    0 < grossDelta i - movingMarkResidual i
      - normalizationResidual i - collectiveResidual i
      - asymptoticResidual i
  paidResidualBudget : ∀ i,
    movingMarkResidual i + normalizationResidual i
      + asymptoticResidual i ≤
      (grossDelta i - movingMarkResidual i
        - normalizationResidual i - collectiveResidual i
        - asymptoticResidual i) / 2
  gb3Receiver : ∀ i, 4 * effectiveCost i ≤ E i

def CSK10IndexedL5Budget.netDelta
    (w : CSK10IndexedL5Budget ι) (i : ι) : ℝ :=
  w.grossDelta i - w.movingMarkResidual i
    - w.normalizationResidual i - w.collectiveResidual i
    - w.asymptoticResidual i

theorem CSK10IndexedL5Budget.netReserve
    (w : CSK10IndexedL5Budget ι) (i : ι) :
    w.netDelta i * w.D i ≤ w.effectiveCost i := by
  have hraw := w.rawReserve i
  have hD : 0 ≤ w.D i := le_of_lt (w.positiveD i)
  have hmove := (w.residualsNonnegative i).1
  have hnorm := (w.residualsNonnegative i).2.1
  have hcollect := (w.residualsNonnegative i).2.2.1
  have hasym := (w.residualsNonnegative i).2.2.2
  have hMoveD : 0 ≤ w.movingMarkResidual i * w.D i :=
    mul_nonneg hmove hD
  have hNormD : 0 ≤ w.normalizationResidual i * w.D i :=
    mul_nonneg hnorm hD
  have hCollectD : 0 ≤ w.collectiveResidual i * w.D i :=
    mul_nonneg hcollect hD
  have hAsymD : 0 ≤ w.asymptoticResidual i * w.D i :=
    mul_nonneg hasym hD
  dsimp [CSK10IndexedL5Budget.netDelta]
  nlinarith [hraw, hMoveD, hNormD, hCollectD, hAsymD]

def CSK10IndexedL5Budget.toReserveFamily
    (w : CSK10IndexedL5Budget ι) :
    CSK10IndexedPhysicalReserveFamily ι :=
  { D := w.D
  , effectiveCost := w.effectiveCost
  , E := w.E
  , delta := w.netDelta
  , normalization := w.normalization
  , movingMarkResidual := w.movingMarkResidual
  , normalizationResidual := w.normalizationResidual
  , asymptoticResidual := w.asymptoticResidual
  , positiveD := w.positiveD
  , positiveDelta := w.netPositive
  , literalMarkedNormalization := w.literalMarkedNormalization
  , sameNormalization := w.sameNormalization
  , movingMarkResidualNonnegative := fun i =>
      (w.residualsNonnegative i).1
  , normalizationResidualNonnegative := fun i =>
      (w.residualsNonnegative i).2.1
  , asymptoticResidualNonnegative := fun i =>
      (w.residualsNonnegative i).2.2.2
  , combinedResidualPaid := w.paidResidualBudget
  , reserve := w.netReserve
  , gb3Receiver := w.gb3Receiver }

theorem CSK10IndexedL5Budget.compilesToBidi
    (w : CSK10IndexedL5Budget ι)
    (rate : ι → ℝ)
    (slowReceiver : ∀ i,
      (w.toReserveFamily.paidRouteAt i).route.floorData.E ≤
        (rate i + (w.toReserveFamily.paidRouteAt i).movingMarkResidual
          + (w.toReserveFamily.paidRouteAt i).normalizationResidual)
          * (w.toReserveFamily.paidRouteAt i).route.floorData.D)
    (rateBudget : ∀ i,
      rate i ≤
        (w.toReserveFamily.paidRouteAt i).route.floorData.delta / 4) :
    False := by
  exact indexedReserveFamilyContradicts
    w.toReserveFamily rate slowReceiver rateBudget

end DASHI.YM.P408
