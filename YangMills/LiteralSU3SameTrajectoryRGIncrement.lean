import Mathlib
import YangMills.LiteralSU3CollarAveragedComparison
import YangMills.LiteralSU3NormalizedRatioPointwise

/-!
# Same-trajectory summable RG increments

This module is the shared middle between the literal collar comparison and the
downstream E1/D2/N1 consumers.  It deliberately uses one scalar increment
carrier throughout:

* the two branch contributions are the normalized Wilson and quadratic collar
  contributions;
* the increment is their actual difference;
* the continuum scalar is the sum of that same increment sequence.

The collar estimate is therefore not copied into a second ``continuum''
record.  The only analytic input left in this module is the summability of the
literal increment sequence (or an equivalent geometric majorant).  No
continuum measure, Hamiltonian, or non-Gaussianity claim is manufactured here.

The architecture follows the top-down summable-increment route in
`BalabanTopDownSummableRGIncrementExact.agda`: convergence is along one
selected trajectory, not a global contraction assertion over unrelated
cutoffs.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace RequestProject.YangMills

/-! ## The collar increment at one scale -/

/-- The six scalar quantities needed by the exact good/bad collar algebra.

`Wbad` and `Wgood` are the Wilson branch contributions, while `Qbad` and
`Qgood` are the corresponding quadratic reference contributions.  The fields
are intentionally scalar and source-facing: the literal Wilson construction
supplies them after its normalized Fubini comparison has been established.
-/
structure LiteralSU3CollarStepDatum where
  M : ℝ
  δ : ℝ
  ε : ℝ
  hM : 0 ≤ M
  hδ : 0 ≤ δ
  hε : 0 ≤ ε
  Wbad : ℝ
  Qbad : ℝ
  Wgood : ℝ
  Qgood : ℝ
  hWbad : |Wbad| ≤ M * δ
  hQbad : |Qbad| ≤ M * δ
  hGood : |Wgood - Qgood| ≤ ε

/-- The total Wilson-minus-quadratic collar increment. -/
def LiteralSU3CollarStepDatum.increment
    (d : LiteralSU3CollarStepDatum) : ℝ :=
  (d.Wbad + d.Wgood) - (d.Qbad + d.Qgood)

/-- The exact scalar bound produced by the good/bad split. -/
def LiteralSU3CollarStepDatum.bound
    (d : LiteralSU3CollarStepDatum) : ℝ :=
  2 * d.M * d.δ + d.ε

theorem literalSU3CollarStepDatum_increment_bound
    (d : LiteralSU3CollarStepDatum) :
    |d.increment| ≤ d.bound := by
  unfold LiteralSU3CollarStepDatum.increment
    LiteralSU3CollarStepDatum.bound
  exact collar_averaged_comparison_of_good_bad
    d.Wbad d.Qbad d.Wgood d.Qgood d.M d.δ d.ε
    (collar_bad_branch_two_measure_bound
      d.Wbad d.Qbad d.M d.δ d.hM d.hδ d.hWbad d.hQbad)
    d.hGood d.hM d.hδ d.hε

/-! ## Normalized one-step estimate -/

/-- The normalized ratio estimate in the form consumed by one RG step.

The numerator and denominator errors are both supplied by the same pointwise
Wilson-versus-quadratic weight estimate.  The result is the exact `2 M ε / Z`
bound; no independent normalization constant is introduced. -/
theorem literalSU3_normalized_step_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (F w q : X → ℝ) {M ε : ℝ}
    (hM : 0 ≤ M)
    (hF : ∀ x, |F x| ≤ M)
    (hpoint : ∀ x, |w x - q x| ≤ ε)
    (hFw : Integrable (fun x => F x * w x) μ)
    (hFq : Integrable (fun x => F x * q x) μ)
    (hw : Integrable w μ) (hq : Integrable q μ)
    (hZw : 0 < ∫ x, w x ∂μ)
    (hZq : 0 < ∫ x, q x ∂μ)
    (hNq :
      |(∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤ M) :
    |(∫ x, F x * w x ∂μ) / (∫ x, w x ∂μ) -
        (∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤
      2 * M * ε / (∫ x, w x ∂μ) := by
  have h := normalized_integral_ratio_of_pointwise_error_source μ F w q
    hM hF hpoint hFw hFq hw hq hZw hZq hNq
  calc
    |(∫ x, F x * w x ∂μ) / (∫ x, w x ∂μ) -
        (∫ x, F x * q x ∂μ) / (∫ x, q x ∂μ)| ≤
        (M * ε) / (∫ x, w x ∂μ) +
          M * (ε / (∫ x, w x ∂μ)) := h
    _ = 2 * M * ε / (∫ x, w x ∂μ) := by ring

/-! ## One literal trajectory -/

/-- A same-trajectory RG source.

`increment m` is tied by `increment_eq` to the collar comparison datum at the
same scale.  `summable_abs` is the one genuine all-scale input.  The optional
geometric majorant is retained because it is the form consumed by the
finite-scale RG estimates, but it does not replace the summability proof.
-/
structure LiteralSU3SameTrajectoryRGIncrement where
  increment : ℕ → ℝ
  collar : ℕ → LiteralSU3CollarStepDatum
  increment_eq :
    ∀ m, increment m = (collar m).increment
  summable_abs : Summable (fun m => |increment m|)
  q : ℝ
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  C : ℝ
  C_nonneg : 0 ≤ C
  geometric_majorant :
    ∀ m, |increment m| ≤ C * q ^ m

/-- The finite-prefix value carried by the same RG trajectory. -/
noncomputable def sameTrajectoryPartialValue
    (src : LiteralSU3SameTrajectoryRGIncrement) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, src.increment m

/-- The limiting value of the same trajectory. -/
noncomputable def sameTrajectoryContinuumValue
    (src : LiteralSU3SameTrajectoryRGIncrement) : ℝ :=
  ∑' m, src.increment m

theorem sameTrajectory_increment_bound
    (src : LiteralSU3SameTrajectoryRGIncrement) (m : ℕ) :
    |src.increment m| ≤ (src.collar m).bound := by
  rw [src.increment_eq m]
  exact literalSU3CollarStepDatum_increment_bound (src.collar m)

theorem sameTrajectory_increment_summable
    (src : LiteralSU3SameTrajectoryRGIncrement) :
    Summable src.increment := by
  have hnorm : Summable (fun m => ‖src.increment m‖) := by
    simpa [Real.norm_eq_abs] using src.summable_abs
  exact hnorm.of_norm

theorem sameTrajectory_summable_abs_of_geometric_majorant
    (increment : ℕ → ℝ) {q C : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C)
    (hbound : ∀ m, |increment m| ≤ C * q ^ m) :
    Summable (fun m => |increment m|) := by
  have hgeom : Summable (fun m : ℕ => C * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  exact Summable.of_nonneg_of_le
    (fun m => abs_nonneg (increment m)) hbound hgeom

/-- Construct the trajectory source from the geometric majorant itself.

This is the useful all-scale entry point: once the literal collar estimates
produce `C` and `q < 1`, absolute summability is derived rather than stored as
an unrelated assumption. -/
def literalSU3SameTrajectoryRGIncrement_of_geometric
    (increment : ℕ → ℝ)
    (collar : ℕ → LiteralSU3CollarStepDatum)
    (hincrement : ∀ m, increment m = (collar m).increment)
    {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C)
    (hbound : ∀ m, |increment m| ≤ C * q ^ m) :
    LiteralSU3SameTrajectoryRGIncrement :=
  { increment := increment
    collar := collar
    increment_eq := hincrement
    summable_abs := sameTrajectory_summable_abs_of_geometric_majorant
      increment hq0 hq1 hC hbound
    q := q
    q_nonneg := hq0
    q_lt_one := hq1
    C := C
    C_nonneg := hC
    geometric_majorant := hbound }

theorem sameTrajectory_abs_tsum_le_geometric
    (increment : ℕ → ℝ) {q C : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C)
    (hbound : ∀ m, |increment m| ≤ C * q ^ m) :
    (∑' m, |increment m|) ≤ C / (1 - q) := by
  have hsum := sameTrajectory_summable_abs_of_geometric_majorant
    increment hq0 hq1 hC hbound
  have hgeom : Summable (fun m : ℕ => C * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hle := hsum.tsum_le_tsum hbound hgeom
  have heq : (∑' m : ℕ, C * q ^ m) = C / (1 - q) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  rwa [heq] at hle

/-- E1 convergence of the finite-prefix observable along the selected
trajectory.  The limit is the `tsum` of that same trajectory, so this theorem
does not change the source carrier. -/
theorem sameTrajectory_partialValue_tendsto
    (src : LiteralSU3SameTrajectoryRGIncrement) :
    Tendsto (sameTrajectoryPartialValue src) atTop
      (𝓝 (sameTrajectoryContinuumValue src)) := by
  have h := (sameTrajectory_increment_summable src).hasSum
  simpa [sameTrajectoryPartialValue, sameTrajectoryContinuumValue] using
    h.tendsto_sum_nat

/-! ## Consumer-facing same-object interfaces -/

/-- The E1 consumer is the exact trajectory convergence theorem. -/
structure LiteralSU3SameTrajectoryE1Source where
  rg : LiteralSU3SameTrajectoryRGIncrement
  continuumValue : ℝ
  sameObject : continuumValue = sameTrajectoryContinuumValue rg

theorem literalSU3SameTrajectoryE1
    (src : LiteralSU3SameTrajectoryE1Source) :
    Tendsto (sameTrajectoryPartialValue src.rg) atTop (𝓝 src.continuumValue) := by
  rw [src.sameObject]
  exact sameTrajectory_partialValue_tendsto src.rg

/-- D2 data attached to the *same* E1 source.

The transfer decay is kept as a source field because summable scalar RG
increments do not by themselves prove Hamiltonian spectral exclusion.  The
`sameE1` equality prevents a second continuum trajectory from being silently
substituted at the D2 boundary.
-/
structure LiteralSU3SameTrajectoryD2Source where
  rg : LiteralSU3SameTrajectoryRGIncrement
  continuumValue : ℝ
  transferDecay : ℕ → ℝ
  gap : ℝ
  gap_pos : 0 < gap
  decay_bound : ∀ n, |transferDecay n| ≤ Real.exp (-gap * n)
  sameE1 : continuumValue = sameTrajectoryContinuumValue rg

theorem literalSU3SameTrajectoryD2_same_object
    (src : LiteralSU3SameTrajectoryD2Source) :
    src.continuumValue = sameTrajectoryContinuumValue src.rg :=
  src.sameE1

/-- N1 data attached to the same E1 source.

The lower bound is explicit and source-native.  This record is an interface
for the renormalized observable proof, not a claim that the lower bound follows
from summability alone.
-/
structure LiteralSU3SameTrajectoryN1Source where
  rg : LiteralSU3SameTrajectoryRGIncrement
  continuumValue : ℝ
  cumulant : ℝ
  κ₄ : ℝ
  κ₄_pos : 0 < κ₄
  cumulant_lower : κ₄ ≤ |cumulant|
  sameE1 : continuumValue = sameTrajectoryContinuumValue rg

theorem literalSU3SameTrajectoryN1_same_object
    (src : LiteralSU3SameTrajectoryN1Source) :
    src.continuumValue = sameTrajectoryContinuumValue src.rg :=
  src.sameE1

/-- The three downstream views are jointly available from one shared middle.

This is the weld used by the E1/D2/N1 compilers: all three records carry the
same `LiteralSU3SameTrajectoryE1Source`, and both downstream same-object
equalities are exposed without changing the trajectory. -/
structure LiteralSU3SameTrajectoryE1D2N1Weld where
  e1 : LiteralSU3SameTrajectoryE1Source
  d2 : LiteralSU3SameTrajectoryD2Source
  n1 : LiteralSU3SameTrajectoryN1Source
  d2_same_trajectory : d2.rg = e1.rg
  n1_same_trajectory : n1.rg = e1.rg

theorem literalSU3SameTrajectoryE1D2N1Weld_same_trajectory
    (weld : LiteralSU3SameTrajectoryE1D2N1Weld) :
    weld.e1.continuumValue = sameTrajectoryContinuumValue weld.e1.rg ∧
      weld.d2.continuumValue = sameTrajectoryContinuumValue weld.e1.rg ∧
      weld.n1.continuumValue = sameTrajectoryContinuumValue weld.e1.rg := by
  refine ⟨weld.e1.sameObject, ?_, ?_⟩
  · calc
      weld.d2.continuumValue = sameTrajectoryContinuumValue weld.d2.rg :=
        weld.d2.sameE1
      _ = sameTrajectoryContinuumValue weld.e1.rg := by
        rw [weld.d2_same_trajectory]
  · calc
      weld.n1.continuumValue = sameTrajectoryContinuumValue weld.n1.rg :=
        weld.n1.sameE1
      _ = sameTrajectoryContinuumValue weld.e1.rg := by
        rw [weld.n1_same_trajectory]

/-! ## Fail-closed promotion state -/

def literalSU3SameTrajectoryClayPromotion : Bool := false

theorem literalSU3SameTrajectoryClayPromotion_false :
    literalSU3SameTrajectoryClayPromotion = false := rfl

end RequestProject.YangMills
