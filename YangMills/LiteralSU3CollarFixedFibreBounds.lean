import Mathlib
import YangMills.LiteralSU3CollarLocalGaussianSource

/-!
# Fixed-fibre collar bounds

This file records the source-native finite-fibre statements needed before the
normalized collar estimate.  The Wilson floor is deliberately stated for the
internal Wilson weight: the exterior factor is independent of the internal
fibre and is cancelled by `su3_collar_action_split`.

The plaquette hypothesis in the chart theorem is on the chart field (the
assembled field with exterior coordinates set to the neutral section).  A
transport theorem from an arbitrary exterior representative to that chart
field is a separate geometric obligation and is therefore not hidden here.
-/

noncomputable section

namespace RequestProject.YangMills

open MeasureTheory Set
open scoped BigOperators

def su3CollarCubeEpsilon (R : ℕ) (r : ℝ) : ℝ :=
  min (1 / (108 * (R + 2 : ℝ) ^ 2))
    (r ^ 2 / (54 * Real.pi ^ 2 * (R + 2 : ℝ) ^ 2))

private lemma su3CollarCubeEpsilon_nonneg (R : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ su3CollarCubeEpsilon R r := by
  unfold su3CollarCubeEpsilon
  positivity

private lemma su3CollarCubeEpsilon_cost_lt (R : ℕ) {r : ℝ} (hr : 0 < r) :
    9 * (R + 2 : ℝ) ^ 2 * su3CollarCubeEpsilon R r < (1 : ℝ) / 6 := by
  unfold su3CollarCubeEpsilon
  have hR : 0 < (R + 2 : ℝ) := by positivity
  have hR2 : 0 < (R + 2 : ℝ) ^ 2 := sq_pos_of_pos hR
  calc
    9 * (R + 2 : ℝ) ^ 2 *
        min (1 / (108 * (R + 2 : ℝ) ^ 2))
          (r ^ 2 / (54 * Real.pi ^ 2 * (R + 2 : ℝ) ^ 2)) ≤
        9 * (R + 2 : ℝ) ^ 2 * (1 / (108 * (R + 2 : ℝ) ^ 2)) := by
          gcongr
    _ = (1 : ℝ) / 12 := by field_simp
    _ < (1 : ℝ) / 6 := by norm_num

private lemma su3CollarCubeEpsilon_radius_bound (R : ℕ) {r : ℝ} (hr : 0 < r) :
    6 * (9 * (R + 2 : ℝ) ^ 2 * su3CollarCubeEpsilon R r) ≤
      r ^ 2 / Real.pi ^ 2 := by
  unfold su3CollarCubeEpsilon
  have hR : 0 < (R + 2 : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR2 : 0 < (R + 2 : ℝ) ^ 2 := sq_pos_of_pos hR
  calc
    6 * (9 * (R + 2 : ℝ) ^ 2 *
        min (1 / (108 * (R + 2 : ℝ) ^ 2))
          (r ^ 2 / (54 * Real.pi ^ 2 * (R + 2 : ℝ) ^ 2))) ≤
        6 * (9 * (R + 2 : ℝ) ^ 2 *
          (r ^ 2 / (54 * Real.pi ^ 2 * (R + 2 : ℝ) ^ 2)) := by
            gcongr
    _ = r ^ 2 / Real.pi ^ 2 := by field_simp

private theorem su3CollarInsertOnes_eq_on_cube_local
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext u_ext' : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    {x : FourDimensionalTorusSite L} {μ : Fin 4}
    (hc : IsCubeLink x₀ (R + 2) x μ) :
    su3CollarInsertOnes x₀ R u_in u_col u_ext x μ =
      su3CollarInsertOnes x₀ R u_in u_col u_ext' x μ := by
  classical
  dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes,
    su3CollarSplitCombine]
  by_cases ht : IsCubeTreeEdge x₀ (R + 2) x μ
  · simp [ht]
  · simp [ht, hc]

private theorem su3CollarChartGoodFibre_neutral_of_all_cube_plaquettes_small
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {r : ℝ} (hr : 0 < r)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hsmall : ∀ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
      su3ClassCost (fourDimensionalPlaquette
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1))
        p.1 p.2.1 p.2.2) < su3CollarCubeEpsilon R r) :
    u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col (fun _ => 1) := by
  intro x μ hlink
  let U := su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)
  have hRL' : (R + 2) + 1 ≤ L := by omega
  have hε : 0 ≤ su3CollarCubeEpsilon R r :=
    su3CollarCubeEpsilon_nonneg R hr
  have hcost :
      su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) ≤
        9 * (R + 2 : ℝ) ^ 2 * su3CollarCubeEpsilon R r := by
    simpa [U, su3CubeTreeGaugeLinks] using
      (su3_cube_tree_gauge_link_cost_le hRL' x₀ U hε hsmall hlink)
  have hcost_lt :
      su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) < (1 : ℝ) / 6 :=
    lt_of_le_of_lt hcost (su3CollarCubeEpsilon_cost_lt R hr)
  have hball :
      su3CubeTreeGaugeLinks x₀ (R + 2) U x μ ∈
        su3ClassCostBall ((1 : ℝ) / 6) := hcost_lt
  have hcost_nonneg :
      0 ≤ su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) :=
    (su3_class_cost_bounds _).1
  have hsq :
      6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) ≤
        r ^ 2 / Real.pi ^ 2 := by
    calc
      6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) ≤
          6 * (9 * (R + 2 : ℝ) ^ 2 * su3CollarCubeEpsilon R r) := by
        gcongr
      _ ≤ r ^ 2 / Real.pi ^ 2 := su3CollarCubeEpsilon_radius_bound R hr
  have hsqrt :
      Real.sqrt (6 * su3ClassCost
        (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ)) ≤ r / Real.pi := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hpi : 0 < Real.pi := Real.pi_pos
      have hnonneg : 0 ≤ r / Real.pi := by positivity
      nlinarith [hsq]
  have hop := (su3_logCoords_op_norm_bounds_of_ball hball).2
  have hnorm :
      ‖su3ToOp (su3HermMatrix (su3LogCoords
        (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ)))‖ ≤ r := by
    calc
      _ ≤ (Real.pi / 2) * Real.sqrt
          (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ)) := hop
      _ ≤ (Real.pi / 2) * (r / Real.pi) := by
        gcongr
      _ = r / 2 := by field_simp
      _ ≤ r := by linarith
  have hfixed : su3CubeTreeGaugeLinks x₀ (R + 2) U = U := by
    exact su3_collar_insertOnes_eq_tree_gauge_fixed hRL' x₀ u_in u_col (fun _ => 1)
  refine ⟨hball, ?_⟩
  rw [show literalSU3ChartLog
      (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) =
      su3LogCoords (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) by
    simp [literalSU3ChartLog, Set.indicator_of_mem hball]]
  exact hnorm

theorem su3CollarChartGoodFibre_of_all_cube_plaquettes_small
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {r : ℝ} (hr : 0 < r)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hsmall : ∀ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
      su3ClassCost (fourDimensionalPlaquette
        (su3CollarInsertOnes x₀ R u_in u_col u_ext)
        p.1 p.2.1 p.2.2) < su3CollarCubeEpsilon R r) :
    u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext := by
  intro x μ hlink
  let U := su3CollarInsertOnes x₀ R u_in u_col u_ext
  have hRL' : (R + 2) + 1 ≤ L := by omega
  have hε : 0 ≤ su3CollarCubeEpsilon R r :=
    su3CollarCubeEpsilon_nonneg R hr
  have hcost :
      su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) ≤
        9 * (R + 2 : ℝ) ^ 2 * su3CollarCubeEpsilon R r := by
    simpa [U, su3CubeTreeGaugeLinks] using
      (su3_cube_tree_gauge_link_cost_le hRL' x₀ U hε hsmall hlink)
  have hcost_lt :
      su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) < (1 : ℝ) / 6 :=
    lt_of_le_of_lt hcost (su3CollarCubeEpsilon_cost_lt R hr)
  have hball : su3CubeTreeGaugeLinks x₀ (R + 2) U x μ ∈
      su3ClassCostBall ((1 : ℝ) / 6) := hcost_lt
  have hsq : 6 * su3ClassCost
      (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) ≤ r ^ 2 / Real.pi ^ 2 := by
    calc
      6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) ≤
          6 * (9 * (R + 2 : ℝ) ^ 2 * su3CollarCubeEpsilon R r) := by
        gcongr
      _ ≤ r ^ 2 / Real.pi ^ 2 := su3CollarCubeEpsilon_radius_bound R hr
  have hsqrt : Real.sqrt (6 * su3ClassCost
      (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ)) ≤ r / Real.pi := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hnonneg : 0 ≤ r / Real.pi := by positivity
      nlinarith [hsq]
  have hop := (su3_logCoords_op_norm_bounds_of_ball hball).2
  have hnorm : ‖su3ToOp (su3HermMatrix (su3LogCoords
      (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ)))‖ ≤ r := by
    calc
      _ ≤ (Real.pi / 2) * Real.sqrt
          (6 * su3ClassCost (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ)) := hop
      _ ≤ (Real.pi / 2) * (r / Real.pi) := by
        gcongr
      _ = r / 2 := by field_simp
      _ ≤ r := by linarith
  refine ⟨hball, ?_⟩
  rw [show literalSU3ChartLog
      (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) =
      su3LogCoords (su3CubeTreeGaugeLinks x₀ (R + 2) U x μ) by
    simp [literalSU3ChartLog, Set.indicator_of_mem hball]]
  exact hnorm

theorem su3CollarInAction_ge_of_not_mem_chartGoodFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hnot : u_in ∉ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    β * su3CollarCubeEpsilon R r ≤
      su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β := by
  have hbad : ∃ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
      su3CollarCubeEpsilon R r ≤
        su3ClassCost (fourDimensionalPlaquette
          (su3CollarInsertOnes x₀ R u_in u_col u_ext)
          p.1 p.2.1 p.2.2) := by
    by_contra hnone
    push_neg at hnone
    exact hnot (su3CollarChartGoodFibre_of_all_cube_plaquettes_small
      x₀ R hRL hr u_in u_col u_ext hnone)
  exact su3CollarInAction_ge_of_not_mem_chartGoodFibre_of_bad_plaquette
    x₀ R hRL hβ hr u_in u_col u_ext hnot hbad

theorem su3CollarInAction_ge_of_not_mem_chartGoodFibre_of_bad_plaquette
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (hRL : R + 3 ≤ L) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hnot : u_in ∉ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)
    (hbad : ∃ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
      su3CollarCubeEpsilon R r ≤
        su3ClassCost (fourDimensionalPlaquette
          (su3CollarInsertOnes x₀ R u_in u_col u_ext)
          p.1 p.2.1 p.2.2)) :
    β * su3CollarCubeEpsilon R r ≤
      su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β := by
  obtain ⟨p, hp, hpcost⟩ := hbad
  have hsum : su3CollarCubeEpsilon R r ≤
      ∑ q ∈ su3CubePlaquetteSet L x₀ (R + 2),
        su3ClassCost (fourDimensionalPlaquette
          (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1))
          q.1 q.2.1 q.2.2) := by
    exact le_trans hpcost (Finset.single_le_sum
      (fun q hq => (su3_class_cost_bounds _).1) hp)
  unfold su3CollarInAction su3CubeAction
  exact mul_le_mul_of_nonneg_left hsum hβ

theorem literalSU3CollarWilsonGoodFibreDenominatorFloor
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ} (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hmass : 0 <
      ((su3CollarInternalHaar L x₀ R)
        (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)).toReal) :
    let μ := su3CollarInternalHaar L x₀ R
    let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
    let zW := Real.exp (-(
      2 * β * ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ))) *
      (μ G).toReal
    0 < zW ∧
      zW ≤ ∫ u_in, G.indicator
        (fun u => Real.exp (-(su3CollarInAction L x₀ R
          (su3CollarInsertOnes x₀ R u u_col u_ext) β))) u_in ∂μ ∧
      zW ≤ ∫ u_in, Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u u_col u_ext) β)) ∂μ := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let K : ℝ := 2 * β * ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ)
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u => Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u u_col u_ext) β))
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ, su3CollarInternalHaar]
    infer_instance
  have hwmeas : Measurable w := by
    simpa [w, μ] using measurable_literalSU3CollarWilsonWeight x₀ R β u_col u_ext
  have hwint : Integrable w μ := by
    refine Integrable.of_bound hwmeas.aestronglyMeasurable 1 ?_
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_of_pos]
    · exact (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u u_col u_ext)).2
    · exact (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u u_col u_ext)).1
  have hact : ∀ u,
      su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u u_col u_ext) β ≤ K := by
    intro u
    unfold su3CollarInAction su3CubeAction K
    apply mul_le_mul_of_nonneg_left _ hβ
    calc
      (∑ p ∈ su3CubePlaquetteSet L x₀ (R + 2),
          su3ClassCost (fourDimensionalPlaquette
            (su3CollarInsertOnes x₀ R u u_col u_ext) p.1 p.2.1 p.2.2)) ≤
          ∑ _p ∈ su3CubePlaquetteSet L x₀ (R + 2), (2 : ℝ) := by
        exact Finset.sum_le_sum fun p _ => (su3_class_cost_bounds _).2
      _ = 2 * ((su3CubePlaquetteSet L x₀ (R + 2)).card : ℝ) := by
        simp [Finset.sum_const, mul_comm]
  have hpoint : ∀ u, Real.exp (-K) ≤ w u := by
    intro u
    exact Real.exp_le_exp.mpr (neg_le_neg (hact u))
  have hconst : Integrable (fun _ : _ => Real.exp (-K)) μ := integrable_const _
  have hGint : Integrable (G.indicator w) μ := hwint.indicator
    (measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)
  have hGconst : Integrable (G.indicator (fun _ => Real.exp (-K))) μ :=
    hconst.indicator (measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)
  have hle : ∀ᵐ u ∂μ, G.indicator (fun _ => Real.exp (-K)) u ≤
      G.indicator w u := by
    filter_upwards [] with u
    by_cases hu : u ∈ G
    · simp [Set.indicator_of_mem hu, hpoint]
    · simp [Set.indicator_of_notMem hu]
  have hint := integral_mono_ae hGconst hGint hle
  have hleft : (∫ u, G.indicator (fun _ => Real.exp (-K)) u ∂μ) =
      Real.exp (-K) * (μ G).toReal := by
    rw [integral_indicator (measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)]
    rw [integral_const, MeasureTheory.Measure.real_def, smul_eq_mul]
    rfl
  have hmass' : 0 < (μ G).toReal := by simpa [μ, G] using hmass
  have hz : 0 < Real.exp (-K) * (μ G).toReal := mul_pos (Real.exp_pos _) hmass'
  have huniv : ∫ u, G.indicator w u ∂μ ≤ ∫ u, w u ∂μ := by
    rw [← integral_indicator_one (measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)]
    exact integral_mono_ae (hwint.indicator measurableSet_univ) hGint (by
      filter_upwards [] with u
      by_cases hu : u ∈ G <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu,
        Real.exp_nonneg])
  exact ⟨by simpa [μ, G, K] using hz, by simpa [hleft, μ, G, K] using hint, by
    exact le_trans (by simpa [hleft, μ, G, K] using hint) huniv⟩

theorem literalSU3CollarFixedFibreBadPartitionBound
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r ε z : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hz : 0 < z)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hgap : ∀ u_in,
      u_in ∉ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext →
      ε ≤ su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)
    (hfloor : z ≤ ∫ u_in, Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)) ∂
      (su3CollarInternalHaar L x₀ R)) :
    ∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)ᶜ.indicator
      (fun u => Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_col u_ext) β)) u) ∂
      (su3CollarInternalHaar L x₀ R) ≤
      Real.exp (-ε) / z * ∫ u_in, Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_col u_ext) β)) ∂
        (su3CollarInternalHaar L x₀ R) := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u => Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u u_col u_ext) β))
  have hwmeas : Measurable w := by
    simpa [w, μ] using measurable_literalSU3CollarWilsonWeight x₀ R β u_col u_ext
  have hwint : Integrable w μ := by
    refine Integrable.of_bound hwmeas.aestronglyMeasurable 1 ?_
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_of_pos]
    · exact (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u u_col u_ext)).2
    · exact (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R u u_col u_ext)).1
  have hbadint : Integrable (Gᶜ.indicator w) μ := hwint.indicator
    (measurableSet_literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).compl
  have hpoint : ∀ u, Gᶜ.indicator w u ≤ Real.exp (-ε) := by
    intro u
    by_cases hu : u ∈ G
    · simp [Set.indicator_of_notMem hu]
    · simp only [Set.indicator_of_mem (show u ∈ Gᶜ from hu), w]
      exact Real.exp_le_exp.mpr (neg_le_neg (hgap u hu))
  have hbad : (∫ u, Gᶜ.indicator w u ∂μ) ≤ Real.exp (-ε) := by
    calc
      _ ≤ ∫ _u, Real.exp (-ε) ∂μ := integral_mono hbadint (integrable_const _) hpoint
      _ = Real.exp (-ε) := by simp [μ, MeasureTheory.probReal_univ]
  have hratio : Real.exp (-ε) ≤ Real.exp (-ε) / z *
      ∫ u, w u ∂μ := by
    apply (le_div_iff₀ hz).2
    calc
      Real.exp (-ε) * z ≤ Real.exp (-ε) * ∫ u, w u ∂μ :=
        mul_le_mul_of_nonneg_left hfloor (Real.exp_nonneg _)
      _ = Real.exp (-ε) / z * (∫ u, w u ∂μ) * z := by
        field_simp [ne_of_gt hz]
  calc
    ∫ u_in, Gᶜ.indicator w u_in ∂μ ≤ Real.exp (-ε) := hbad
    _ ≤ Real.exp (-ε) / z * ∫ u, w u ∂μ := hratio

/-! The preceding estimate is an internal-fibre statement.  This theorem
records the exact same estimate for the full Wilson density: the rest action
is a positive scalar on the fixed `(u_col,u_ext)` fibre and therefore cancels
from the ratio. -/
theorem literalSU3CollarFullWeightFixedFibreBadBound
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r ε z : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hz : 0 < z)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hgap : ∀ u_in,
      u_in ∉ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext →
      ε ≤ su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)
    (hfloor : z ≤ ∫ u_in, Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)) ∂
      (su3CollarInternalHaar L x₀ R)) :
    ∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext)ᶜ.indicator
      (fun u => literalSU3CollarWilsonWeight x₀ R β u_col u_ext u) u_in ∂
      (su3CollarInternalHaar L x₀ R) ≤
      Real.exp (-ε) / z * ∫ u_in,
        literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in ∂
          (su3CollarInternalHaar L x₀ R) := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u => Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u u_col u_ext) β))
  let c : ℝ := Real.exp (-(su3CollarRestAction L x₀ R
      (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hfac : ∀ u,
      literalSU3CollarWilsonWeight x₀ R β u_col u_ext u = c * w u := by
    intro u
    unfold literalSU3CollarWilsonWeight
    rw [su3_collar_action_split L x₀ R]
    rw [su3_collar_inAction_indep_ext L x₀ R u u_col u_ext (fun _ => 1) β]
    rw [su3_collar_restAction_indep_in L x₀ R u (fun _ => 1) u_col u_ext β]
    dsimp [c, w]
    rw [neg_add, Real.exp_add]
    ring
  have hinternal := literalSU3CollarFixedFibreBadPartitionBound
    x₀ R hβ hε hz u_col u_ext hgap hfloor
  have hbadfac :
      (∫ u, Gᶜ.indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂μ) =
        c * (∫ u, Gᶜ.indicator w u ∂μ) := by
    calc
      (∫ u, Gᶜ.indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂μ) =
          ∫ u, c * (Gᶜ.indicator w u) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with u
            by_cases hu : u ∈ G
            · simp [Set.indicator_of_notMem hu]
            · simp [Set.indicator_of_mem hu, hfac u]
      _ = c * (∫ u, Gᶜ.indicator w u ∂μ) := by
        rw [MeasureTheory.integral_const_mul]
  have hfullfac :
      (∫ u, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u ∂μ) =
        c * (∫ u, w u ∂μ) := by
    calc
      (∫ u, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u ∂μ) =
          ∫ u, c * w u ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with u
            exact hfac u
      _ = c * (∫ u, w u ∂μ) := by
        rw [MeasureTheory.integral_const_mul]
  calc
    (∫ u, Gᶜ.indicator
      (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u ∂μ) =
        c * (∫ u, Gᶜ.indicator w u ∂μ) := hbadfac
    _ ≤ c * (Real.exp (-ε) / z * (∫ u, w u ∂μ)) := by
      exact mul_le_mul_of_nonneg_left hinternal hc
    _ = Real.exp (-ε) / z * (c * (∫ u, w u ∂μ)) := by ring
    _ = Real.exp (-ε) / z *
        (∫ u, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u ∂μ) := by
      rw [hfullfac]

/-! Ratio comparison on an arbitrary measurable good fibre.  The concrete
chart fibre can be used here without silently identifying it with the neutral
exterior fibre used by the older `literalSU3CollarGoodBranch_ratio_bound`.
The pointwise estimate is an explicit source argument, so the theorem is
usable once the selected-fibre Wilson/Gaussian error has been supplied. -/
theorem literalSU3CollarGoodBranchNormalizedErrorBound
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r M zW zG err : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hM : 0 ≤ M) (hzW : 0 < zW) (hzG : 0 < zG) (herr : 0 ≤ err)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (hF : ∀ u_in, |F u_in| ≤ M)
    (hpoint : ∀ u_in,
      |(literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
          (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in -
       (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
          (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in| ≤ err)
    (hFw : Integrable (fun u_in => F u_in *
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in)
      (su3CollarInternalHaar L x₀ R))
    (hFq : Integrable (fun u_in => F u_in *
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in)
      (su3CollarInternalHaar L x₀ R))
    (hw : Integrable ((literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
      (literalSU3CollarWilsonWeight x₀ R β u_col u_ext))
      (su3CollarInternalHaar L x₀ R))
    (hq : Integrable ((literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
      (literalSU3CollarGaussianWeight x₀ R β u_col u_ext))
      (su3CollarInternalHaar L x₀ R))
    (hfloorW : zW ≤ ∫ u_in,
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R))
    (hfloorG : zG ≤ ∫ u_in,
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R))
    (hNq : |(∫ u_in, F u_in *
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R))| ≤ M) :
    |(∫ u_in, F u_in *
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarWilsonWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R)) -
     (∫ u_in, F u_in *
      (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R)) /
      (∫ u_in, (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext).indicator
        (literalSU3CollarGaussianWeight x₀ R β u_col u_ext) u_in ∂
        (su3CollarInternalHaar L x₀ R))| ≤ 2 * M * (err / zW) := by
  let μ := su3CollarInternalHaar L x₀ R
  let G := literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  let w := G.indicator (literalSU3CollarWilsonWeight x₀ R β u_col u_ext)
  let q := G.indicator (literalSU3CollarGaussianWeight x₀ R β u_col u_ext)
  have hZw : 0 < ∫ u, w u ∂μ := lt_of_lt_of_le hzW hfloorW
  have hZq : 0 < ∫ u, q u ∂μ := lt_of_lt_of_le hzG hfloorG
  have hratio := normalized_integral_ratio_of_pointwise_error_source
    μ F w q hM hF hpoint hFw hFq hw hq hZw hZq hNq
  have hden : err / (∫ u, w u ∂μ) ≤ err / zW := by
    apply (div_le_div_iff₀ hZw hzW).2
    exact mul_le_mul_of_nonneg_left hfloorW herr
  calc
    |(∫ u_in, F u_in * w u_in ∂μ) / (∫ u, w u ∂μ) -
        (∫ u_in, F u_in * q u_in ∂μ) / (∫ u, q u ∂μ)| ≤
        (M * err) / (∫ u, w u ∂μ) +
          M * (err / (∫ u, w u ∂μ)) := hratio
    _ = 2 * M * (err / (∫ u, w u ∂μ)) := by ring
    _ ≤ 2 * M * (err / zW) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = 2 * M * (err / zW) := rfl

end RequestProject.YangMills
