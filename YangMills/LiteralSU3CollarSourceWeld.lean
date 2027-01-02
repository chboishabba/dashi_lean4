import Mathlib
import YangMills.LiteralSU3CollarChartGoodBad
import YangMills.LiteralSU3NextPhaseWeld
import YangMills.LiteralSU3NormalizedRatioPointwise

/-!
# Literal SU(3) collar source weld

This module closes the finite, same-fibre transport that sits immediately
before the physical one-step estimate.  The selected chart fibre is defined by
the four-link chart coverage predicate, so every point in it carries the
coverage witness used by the quadratic-action identification.  The Gaussian
denominator theorem is stated with the exact local action upper-bound input;
it does not replace that input with a global estimate.

The bad-branch lemma is fully algebraic and measure-theoretic.  It transports
a weighted bad-mass estimate into a normalized ratio bound on the same
measure, which is the missing bridge between the collar probability theorem
and the normalized Wilson comparison.
-/

noncomputable section

namespace RequestProject.YangMills

open MeasureTheory Set
open scoped BigOperators

/-! ## 1. Selected full chart fibre and coverage -/

def literalSU3CollarFullChartFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  {u_in | LiteralSU3CubeChartCoverage x₀ (R + 2)
      (su3CollarInsertOnes x₀ R u_in u_col u_ext)}

theorem literalSU3CollarFullChartFibre_coverage
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hu : u_in ∈ literalSU3CollarFullChartFibre x₀ R u_col u_ext) :
    LiteralSU3CubeChartCoverage x₀ (R + 2)
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) :=
  hu

theorem literalSU3CollarFullChartFibre_chart_action_eq
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hu : u_in ∈ literalSU3CollarFullChartFibre x₀ R u_col u_ext) :
    literalSU3ChartCubeQuadAction x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β =
      su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β := by
  exact literalSU3ChartCubeQuadAction_eq_of_coverage
    x₀ (R + 2) (su3CollarInsertOnes x₀ R u_in u_col u_ext) β
    (literalSU3CollarFullChartFibre_coverage x₀ R u_col u_ext u_in hu)

/-! The physically selected fibre is the preimage of the already-proved
localized cube event.  The next edge lemma makes the four links of every cube
plaquette explicit, so localization on all cube links really does imply the
four-link coverage required by the chart-action identity. -/

private lemma literalSU3_shift_cubeSite
    {L R : ℕ} (x₀ : FourDimensionalTorusSite L)
    (c : Fin 4 → Fin (R + 1)) (μ : Fin 4)
    (hcμ : (c μ).val < R) :
    fourDimensionalShift (su3CubeSite x₀ (fun α => (c α).val)) μ =
      su3CubeSite x₀
        (fun α => (Function.update c μ
          ⟨(c μ).val + 1, by omega⟩ α).val) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp [fourDimensionalShift, su3CubeSite, Nat.cast_add, add_assoc]
  · simp [fourDimensionalShift, su3CubeSite, hα]

theorem literalSU3CubePlaquette_edges_mem
    {L R : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L}
    {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ su3CubePlaquetteSet L x₀ R) :
    IsCubeLink x₀ R p.1 p.2.1 ∧
      IsCubeLink x₀ R (fourDimensionalShift p.1 p.2.1) p.2.2 ∧
      IsCubeLink x₀ R (fourDimensionalShift p.1 p.2.2) p.2.1 ∧
      IsCubeLink x₀ R p.1 p.2.2 := by
  classical
  have hp_f : p ∈ fourDimensionalPlaquetteSet L :=
    su3CubePlaquetteSet_subset L x₀ R hp
  have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp_f).2
  have hne : p.2.1 ≠ p.2.2 := ne_of_lt hlt
  obtain ⟨c, hc1, hc2, hsite⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨⟨c, hc1, hsite⟩, ?_, ?_, ⟨c, hc2, hsite⟩⟩
  · let c₁ : Fin 4 → Fin (R + 1) :=
      Function.update c p.2.1 ⟨(c p.2.1).val + 1, by omega⟩
    refine ⟨c₁, ?_, ?_⟩
    · simpa [c₁, hne.symm] using hc2
    · rw [← hsite]
      exact (literalSU3_shift_cubeSite x₀ c p.2.1 hc1).symm
  · let c₂ : Fin 4 → Fin (R + 1) :=
      Function.update c p.2.2 ⟨(c p.2.2).val + 1, by omega⟩
    refine ⟨c₂, ?_, ?_⟩
    · simpa [c₂, hne] using hc1
    · rw [← hsite]
      exact (literalSU3_shift_cubeSite x₀ c p.2.2 hc2).symm

def literalSU3CollarLocalizedChartFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  (su3CubeGaugeLocalizedEvent x₀ (R + 2)).preimage
    (fun u_in => su3CollarInsertOnes x₀ R u_in u_col u_ext)

theorem measurableSet_literalSU3CollarLocalizedChartFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    MeasurableSet (literalSU3CollarLocalizedChartFibre x₀ R u_col u_ext) := by
  unfold literalSU3CollarLocalizedChartFibre
  exact (su3CubeGaugeLocalizedEvent_measurable L x₀ (R + 2)).preimage
    (measurable_literalSU3CollarInsertOnes_internal x₀ R u_col u_ext)

theorem literalSU3CollarLocalizedChartFibre_coverage
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hu : u_in ∈ literalSU3CollarLocalizedChartFibre x₀ R u_col u_ext) :
    LiteralSU3CubeChartCoverage x₀ (R + 2)
      (su3CollarInsertOnes x₀ R u_in u_col u_ext) := by
  dsimp [literalSU3CollarLocalizedChartFibre] at hu
  unfold su3CubeGaugeLocalizedEvent at hu
  intro p hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := literalSU3CubePlaquette_edges_mem hp
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simpa [su3CubeTreeGaugeLinks] using hu _ _ ‹_›

/-! A measurable chart carrier for the actual internal fibre.  The logarithm
is represented by `literalSU3ChartLog`, so measurability is proved on the full
carrier rather than assumed for an unrestricted `su3LogCoords`. -/

def literalSU3CollarChartGoodFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  {u_in | ∀ x μ, IsCubeLink x₀ (R + 2) x μ →
    su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ ∈
        su3ClassCostBall ((1 : ℝ) / 6) ∧
    ‖su3ToOp (su3HermMatrix (literalSU3ChartLog
      (su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ)))‖ ≤ r}

theorem measurableSet_literalSU3CollarChartGoodFibre
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    MeasurableSet (literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) := by
  let A : Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
    literalSU3CollarChartGoodFibre x₀ R r u_col u_ext
  have hfull : Measurable (fun u_in =>
      su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext)) := by
    simpa [su3CubeTreeGaugeLinks] using
      (su3_cube_tree_gauge_transform_measurable L x₀ (R + 2)).comp
        (measurable_literalSU3CollarInsertOnes_internal x₀ R u_col u_ext)
  have heq : A = ⋂ e ∈ su3CubeLinkSet L x₀ (R + 2),
      {u_in | (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) e.1.1 e.1.2 ∈
          su3ClassCostBall ((1 : ℝ) / 6)) ∧
        ‖su3ToOp (su3HermMatrix (literalSU3ChartLog
          (su3CubeTreeGaugeLinks x₀ (R + 2)
            (su3CollarInsertOnes x₀ R u_in u_col u_ext) e.1.1 e.1.2)))‖ ≤ r} := by
    ext u_in
    simp [A, literalSU3CollarChartGoodFibre, su3CubeLinkSet]
  rw [heq]
  apply Finset.measurableSet_biInter
  intro e _
  have hlink : Measurable (fun u_in =>
      su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) e.1.1 e.1.2) := by
    exact (measurable_pi_apply e.1.2).comp
      ((measurable_pi_apply e.1.1).comp hfull)
  have hball : MeasurableSet {u_in |
      su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) e.1.1 e.1.2 ∈
          su3ClassCostBall ((1 : ℝ) / 6)} :=
    (isOpen_su3_class_cost_ball (1 / 6)).measurableSet.preimage hlink
  have hlog : Measurable (fun u_in =>
      literalSU3ChartLog
        (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) e.1.1 e.1.2)) :=
    measurable_literalSU3ChartLog.comp hlink
  have hop : Measurable (fun u_in =>
      ‖su3ToOp (su3HermMatrix (literalSU3ChartLog
        (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) e.1.1 e.1.2)))‖) := by
    measurability
  exact hball.inter (measurableSet_Iic.preimage hop)

theorem literalSU3CollarChartGoodFibre_coverage
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (r : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hu : u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    ∀ x μ, IsCubeLink x₀ (R + 2) x μ →
      su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ ∈
          su3ClassCostBall ((1 : ℝ) / 6) ∧
      ‖su3ToOp (su3HermMatrix (su3LogCoords
        (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ)))‖ ≤ r := by
  intro x μ hlink
  have h := hu x μ hlink
  refine ⟨h.1, ?_⟩
  rw [show literalSU3ChartLog
      (su3CubeTreeGaugeLinks x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ) =
      su3LogCoords
        (su3CubeTreeGaugeLinks x₀ (R + 2)
          (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ) by
    simp [literalSU3ChartLog, Set.indicator_of_mem h.1]] at h
  exact h.2

theorem literalSU3CollarChartGoodFibre_weight_error
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (hu : u_in ∈ literalSU3CollarChartGoodFibre x₀ R r u_col u_ext) :
    |Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β)) -
      Real.exp (-(su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))| ≤
      6 * (R + 3 : ℝ) ^ 4 * β *
        (su3FourFactorProdConst r * r ^ 3) := by
  apply su3_collar_good_field_weight_error
    (x₀ := x₀)
    (links := su3CollarInsertOnes x₀ R u_in u_col u_ext)
    hβ hr
  exact literalSU3CollarChartGoodFibre_coverage
    x₀ R r u_col u_ext u_in hu

/-! ## 2. Fixed-fibre Gaussian denominator floor -/

structure LiteralSU3GaussianChartFloorData
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  beta_nonneg : 0 ≤ β
  chart : Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
  chart_measurable : MeasurableSet chart
  chart_mass_pos : 0 <
    ((su3CollarInternalHaar L x₀ R) chart).toReal
  gaussian_measurable : Measurable
    (fun u_in => literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)
  gaussian_integrable : Integrable
    (fun u_in => literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in)
    (su3CollarInternalHaar L x₀ R)
  action_upper : ∀ u_in ∈ chart,
    su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β +
      su3CollarRestAction L x₀ R
        (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β ≤ 𝓚

theorem LiteralSU3GaussianChartFloorData.denominator_floor
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β 𝓚 : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3GaussianChartFloorData x₀ R β u_col u_ext) :
    0 < Real.exp (-𝓚) *
        ((su3CollarInternalHaar L x₀ R) source.chart).toReal ∧
      Real.exp (-𝓚) *
          ((su3CollarInternalHaar L x₀ R) source.chart).toReal ≤
        ∫ u_in, literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
          ∂(su3CollarInternalHaar L x₀ R) := by
  let μ : Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
    su3CollarInternalHaar L x₀ R
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    literalSU3CollarGaussianWeight x₀ R β u_col u_ext
  have hconst_int : Integrable
      (source.chart.indicator (fun _ => Real.exp (-𝓚))) μ := by
    exact (integrable_const _).indicator source.chart_measurable
  have hw_ind : Integrable (source.chart.indicator w) μ := by
    exact source.gaussian_integrable.indicator source.chart_measurable
  have hpoint : ∀ u_in, 0 ≤ w u_in := by
    intro u_in
    exact literalSU3CollarGaussianWeight_nonneg x₀ source.beta_nonneg
      u_col u_ext u_in
  have hle : ∀ᵐ u_in ∂μ,
      source.chart.indicator (fun _ => Real.exp (-𝓚)) u_in ≤
        source.chart.indicator w u_in := by
    filter_upwards [] with u_in
    by_cases hu : u_in ∈ source.chart
    · simp only [Set.indicator_of_mem hu]
      exact Real.exp_le_exp.mpr (neg_le_neg
        (source.action_upper u_in hu))
    · simp only [Set.indicator_of_notMem hu]
      exact hpoint u_in
  have hint := integral_mono_ae hconst_int hw_ind hle
  have hleft :
      (∫ u_in, source.chart.indicator (fun _ => Real.exp (-𝓚)) u_in ∂μ) =
        Real.exp (-𝓚) * (μ source.chart).toReal := by
    have hind : source.chart.indicator (fun _ => Real.exp (-𝓚)) =
        fun u_in => Real.exp (-𝓚) *
          source.chart.indicator (fun _ : _ => (1 : ℝ)) u_in := by
      funext u_in
      by_cases hu : u_in ∈ source.chart <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]
    rw [hind, integral_const_mul,
      MeasureTheory.integral_indicator_one source.chart_measurable,
      MeasureTheory.Measure.real_def]
    rfl
  constructor
  · exact mul_pos (Real.exp_pos _) source.chart_mass_pos
  · rw [← hleft]
    exact hint

/-! ## 3. Weighted bad mass transported into a normalized ratio -/

theorem normalized_bad_branch_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (F w : X → ℝ) (bad : Set X) {M δ Z : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hZ : 0 < Z)
    (hbad_meas : MeasurableSet bad)
    (hF : ∀ x, |F x| ≤ M)
    (hw : Integrable w μ)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hFwbad : Integrable (fun x => F x * bad.indicator w x) μ)
    (hbad_mass : ∫ x, bad.indicator w x ∂μ ≤ δ * Z) :
    |(∫ x, F x * bad.indicator w x ∂μ) / Z| ≤ M * δ := by
  have hbadw : Integrable (bad.indicator w) μ :=
    hw.indicator hbad_meas
  have hbad_nonneg : ∀ x, 0 ≤ bad.indicator w x := by
    intro x
    by_cases hx : x ∈ bad
    · simp only [Set.indicator_of_mem hx]
      exact hw_nonneg x
    · simp only [Set.indicator_of_notMem hx]
      exact le_rfl
  have hpoint : ∀ x, |F x * bad.indicator w x| ≤
      M * bad.indicator w x := by
    intro x
    rw [abs_mul]
    exact mul_le_mul (hF x) (abs_of_nonneg (hbad_nonneg x))
      (abs_nonneg _) hM
  have habs :
      |∫ x, F x * bad.indicator w x ∂μ| ≤
        M * ∫ x, bad.indicator w x ∂μ := by
    calc
      |∫ x, F x * bad.indicator w x ∂μ| ≤
          ∫ x, |F x * bad.indicator w x| ∂μ :=
        abs_integral_le_integral_abs _
      _ ≤ ∫ x, M * bad.indicator w x ∂μ :=
        integral_mono hFwbad.norm (hbadw.const_mul M)
          (Filter.Eventually.of_forall hpoint)
      _ = M * ∫ x, bad.indicator w x ∂μ := by
        rw [integral_const_mul]
  rw [abs_div, abs_of_pos hZ]
  apply (div_le_iff₀ hZ).2
  calc
    |∫ x, F x * bad.indicator w x ∂μ| ≤
        M * ∫ x, bad.indicator w x ∂μ := habs
    _ ≤ M * (δ * Z) := mul_le_mul_of_nonneg_left hbad_mass hM
    _ = (M * δ) * Z := by ring

theorem normalized_bad_branch_from_probability
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (F : X → ℝ) (bad : Set X) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hbad_meas : MeasurableSet bad)
    (hF : ∀ x, |F x| ≤ M)
    (hFbad : Integrable (fun x => bad.indicator F x) μ)
    (hprob : (μ bad).toReal ≤ δ) :
    |∫ x, bad.indicator F x ∂μ| ≤ M * δ := by
  have hmass :
      ∫ x, bad.indicator (fun _ : X => (1 : ℝ)) x ∂μ ≤ δ := by
    rw [MeasureTheory.integral_indicator_one hbad_meas,
      MeasureTheory.Measure.real_def]
    exact hprob
  have hFbad' : Integrable
      (fun x => F x * bad.indicator (fun _ : X => (1 : ℝ)) x) μ := by
    simpa [Set.indicator] using hFbad
  have h := normalized_bad_branch_bound μ F (fun _ : X => (1 : ℝ))
    bad hM hδ (by norm_num) hbad_meas hF
    (integrable_const _) (fun _ => by norm_num) hFbad' hmass
  simpa using h

theorem literalSU3CollarBadObservable_from_literal_probability
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (hEven : Even L) (x₀ : FourDimensionalTorusSite L)
    {β δ M : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta (R + 2) δ ≤ β)
    (hE : MeasurableSet (su3CollarSmallFieldEvent L x₀ R β))
    (F : FourDimensionalGroupLinks SU3Matrix L → ℝ)
    (hM : 0 ≤ M) (hF : ∀ links, |F links| ≤ M)
    (hFbad : Integrable
      ((su3CollarSmallFieldEvent L x₀ R β)ᶜ.indicator F)
      ((su3FiniteWilsonProbability L β
        (by linarith [su3_gaussian_cube_beta_ge_one (R + 2) δ]) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))) :
    |∫ links,
        (su3CollarSmallFieldEvent L x₀ R β)ᶜ.indicator F links
        ∂((su3FiniteWilsonProbability L β
          (by linarith [su3_gaussian_cube_beta_ge_one (R + 2) δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L))| ≤ M * δ := by
  let hβ0 : 0 ≤ β := by
    linarith [su3_gaussian_cube_beta_ge_one (R + 2) δ]
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β hβ0 :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hbad : (μ (su3CollarSmallFieldEvent L x₀ R β)ᶜ).toReal ≤ δ := by
    dsimp [μ, hβ0]
    exact literalSU3CollarWeightedBadMass_from_literal_probability
      L hRL hEven x₀ hδ hβ hE
  exact normalized_bad_branch_from_probability μ F
    (su3CollarSmallFieldEvent L x₀ R β)ᶜ hM (by linarith)
    hE.compl hF hFbad hbad

/-! ## 4. Uniform numerical source interface -/

structure LiteralSU3UniformNumericalSource where
  C q : ℝ
  C_nonneg : 0 ≤ C
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  increment : ℕ → ℝ
  bound : ∀ m, |increment m| ≤ C * q ^ m

theorem LiteralSU3UniformNumericalSource.toMajorant
    (source : LiteralSU3UniformNumericalSource) :
    LiteralSU3UniformOneStepSource :=
  { C := source.C
    q := source.q
    C_nonneg := source.C_nonneg
    q_nonneg := source.q_nonneg
    q_lt_one := source.q_lt_one
    increment := source.increment
    bound := source.bound }

end RequestProject.YangMills
