import YangMills.LiteralSU3ExpChartHaarLowerBound

/-!
# Literal SU(3) Weak-Coupling Local Plaquette Suppression Uniform in Volume

## Source Attribution
- **External sources:**
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (4D lattice Wilson plaquette action and compact-group Haar measure).
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (lattice gauge invariance and weak-coupling plaquette expectation bounds).
  - R. L. Dobrushin, "The description of a random field by means of conditional
    probabilities and conditions of its regularity",
    *Theory of Probability & Its Applications* 13 (1968), 197–224,
    DOI `10.1137/1113026`
    (Dobrushin conditional specification context and finite-volume vs. uniform bounds).
  - B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
    2nd ed., Graduate Texts in Mathematics 222, Springer, 2015,
    DOI `10.1007/978-3-319-13467-3`
    (8D `su(3)` exponential chart feeding `YangMills.LiteralSU3ExpChartHaarLowerBound`).
  - Mathlib convex/probability primitives: `convexOn_exp`, `ConvexOn.map_integral_le`,
    `MeasureTheory.mul_meas_ge_le_integral_of_nonneg`, `MeasureTheory.integral_tilted`,
    `MeasureTheory.withDensity_apply`, and `MeasureTheory.setLIntegral_map`.
- **DASHI formalization & exact scope boundary:**
  - Reuses the exact literal `SU3Matrix` carrier, `su3ClassCost`,
    `fourDimensionalClassAction`, `su3FiniteWilsonProbability`, `su3WilsonPartition`, and
    the 8D exponential-chart partition lower bound `su3_finite_torus_partition_quantitative_lower_bound`
    from `YangMills.LiteralSU3ExpChartHaarLowerBound` (commit `fc9ee9ad7`).
  - **What is proved here (uniform in ALL `L : ℕ` with `[NeZero L]`, ALL `β ≥ 1`, ALL `ε > 0`):**
    1. By Jensen's inequality (`convexOn_exp.map_integral_le`) applied to
       `exp (+fourDimensionalClassAction)` under `su3FiniteWilsonProbability L β hβ`,
       `E_{L,β}[fourDimensionalClassAction] ≤ - Real.log (su3WilsonPartition L β)`.
    2. Evaluating `su3_finite_torus_partition_quantitative_lower_bound` at `r = 1 / (6 * β)`
       cancels the global `L^4` volume factor identically, yielding the `L`-independent bound
       `E_{L,β}[mean plaquette cost] ≤ su3WeakCouplingLogFactor β / (3 * β)`.
    3. By 4D torus site-translation invariance and coordinate-axis swap symmetry
       (plus `su3ClassCost (U⁻¹) = su3ClassCost U`), every plaquette
       `p ∈ fourDimensionalPlaquetteSet L` has identical expectation, so every single
       plaquette satisfies the `L`-uniform expectation bound and the Markov tail bound
       `P_{L,β}(su3ClassCost (P_p) ≥ ε) ≤ su3WeakCouplingLogFactor β / (3 * β * ε)`.
    4. **Exact negative controls / obstructions formalized explicitly:**
       - `su3_wilson_single_link_marginal_eq_haar`: for `2 ≤ L`, vertex gauge invariance forces
         the marginal law of any single unfixed link `links x₀ μ₀` to equal
         `compactGroupNativeHaar SU3Matrix`, independent of `β` (no weak-coupling single-link
         suppression exists without gauge fixing).
       - `su3_frustrated_pair_cost_sum_ge_four_thirds` and
         `su3_one_link_frustrated_conditional_prob_ge_half`: for `g₀ = diag(-1, -1, 1) ∈ SU3Matrix`,
         `su3ClassCost U + su3ClassCost (U * g₀) ≥ 4 / 3` for every `U : SU3Matrix`,
         so a single link exposed to equal numbers of `1` and `g₀` staples has conditional Gibbs
         probability `≥ 1 / 2` of incurring plaquette cost `≥ 2 / 3` for every `β ≥ 0`
         (exponential Peierls suppression is NOT derivable from worst-case 1-link conditional
         Haar disintegration).
  - **What is NOT claimed:** exponential `exp(-c * β * ε)` single-plaquette Peierls
    suppression, maximal-tree gauge-fixed factorization, `β → ∞` renormalization group,
    physical-time `C₀`/generator, continuum mass gap, `D1`/`E1`/`D2`/`N1`, or Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

section Helpers

private theorem su3_class_cost_inv (U : SU3Matrix) :
    su3ClassCost U⁻¹ = su3ClassCost U := by
  unfold su3ClassCost
  have htr : ((U⁻¹).1).trace = star (U.1.trace) := by
    have hinv : (U⁻¹).1 = Matrix.conjTranspose U.1 := rfl
    rw [hinv]
    exact Matrix.trace_conjTranspose U.1
  rw [htr, Complex.star_def, Complex.conj_re]

private theorem su3_plaquette_swap_axes
    {G : Type*} [Group G] {L : ℕ}
    (links : FourDimensionalGroupLinks G L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette links x ν μ =
      (fourDimensionalPlaquette links x μ ν)⁻¹ := by
  unfold fourDimensionalPlaquette
  group

private noncomputable def su3WilsonProbMeasure
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    Measure (FourDimensionalGroupLinks SU3Matrix L) :=
  ((su3FiniteWilsonProbability L β hβ :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
    Measure (FourDimensionalGroupLinks SU3Matrix L))

private noncomputable def su3HaarMeasure (L : ℕ) [NeZero L] :
    Measure (FourDimensionalGroupLinks SU3Matrix L) :=
  ((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
    Measure (FourDimensionalGroupLinks SU3Matrix L))

private theorem su3_action_nonneg_and_le
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    0 ≤ fourDimensionalClassAction L su3ClassCost links β ∧
      fourDimensionalClassAction L su3ClassCost links β ≤
        β * (12 * (L ^ 4 : ℝ)) := by
  unfold fourDimensionalClassAction
  have hsum_nonneg :
      0 ≤ ∑ p ∈ fourDimensionalPlaquetteSet L,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) := by
    refine Finset.sum_nonneg ?_
    intro p _
    exact (su3_class_cost_bounds _).1
  have hsum_le :
      ∑ p ∈ fourDimensionalPlaquetteSet L,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) ≤
          12 * (L ^ 4 : ℝ) := by
    calc
      ∑ p ∈ fourDimensionalPlaquetteSet L,
          su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
        ≤ ∑ _p ∈ fourDimensionalPlaquetteSet L, (2 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro p _
            exact (su3_class_cost_bounds _).2
      _ = ((fourDimensionalPlaquetteSet L).card : ℝ) * 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((6 * L ^ 4 : ℕ) : ℝ) * 2 := by
            rw [su3_four_dimensional_plaquette_set_card]
      _ = 12 * (L ^ 4 : ℝ) := by
            push_cast
            ring
  exact ⟨mul_nonneg hβ hsum_nonneg, mul_le_mul_of_nonneg_left hsum_le hβ⟩

private theorem su3_eval_link_measurable
    (L : ℕ) (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L => links x μ) :=
  (measurable_pi_apply μ).comp (measurable_pi_apply x)

private theorem su3_plaquette_measurable
    (L : ℕ) (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      fourDimensionalPlaquette links p.1 p.2.1 p.2.2) := by
  unfold fourDimensionalPlaquette
  exact (((su3_eval_link_measurable L p.1 p.2.1).mul
    (su3_eval_link_measurable L (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
    (su3_eval_link_measurable L (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul
    (su3_eval_link_measurable L p.1 p.2.2).inv

private theorem su3_plaquette_cost_measurable
    (L : ℕ) (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) :=
  su3_class_cost_measurable.comp (su3_plaquette_measurable L p)

private theorem su3_action_measurable
    (L : ℕ) [NeZero L] (β : ℝ) :
    Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      fourDimensionalClassAction L su3ClassCost links β) := by
  unfold fourDimensionalClassAction
  refine (Finset.measurable_sum (fourDimensionalPlaquetteSet L) fun p _ =>
    su3_plaquette_cost_measurable L p).const_mul β

private theorem su3_plaquette_cost_integrable
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Integrable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))
      (su3WilsonProbMeasure L β hβ) := by
  letI : IsProbabilityMeasure (su3WilsonProbMeasure L β hβ) := by
    dsimp [su3WilsonProbMeasure]
    infer_instance
  refine Integrable.of_bound (su3_plaquette_cost_measurable L p).aestronglyMeasurable 2 ?_
  refine ae_of_all _ fun links => ?_
  have hbd := su3_class_cost_bounds (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
  rw [Real.norm_of_nonneg hbd.1]
  exact hbd.2

private theorem su3_action_integrable
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      fourDimensionalClassAction L su3ClassCost links β)
      (su3WilsonProbMeasure L β hβ) := by
  letI : IsProbabilityMeasure (su3WilsonProbMeasure L β hβ) := by
    dsimp [su3WilsonProbMeasure]
    infer_instance
  refine Integrable.of_bound
    (su3_action_measurable L β).aestronglyMeasurable
    (β * (12 * (L ^ 4 : ℝ))) ?_
  refine ae_of_all _ fun links => ?_
  have hbd := su3_action_nonneg_and_le L β hβ links
  rw [Real.norm_of_nonneg hbd.1]
  exact hbd.2

private theorem su3_exp_action_integrable
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      Real.exp (fourDimensionalClassAction L su3ClassCost links β))
      (su3WilsonProbMeasure L β hβ) := by
  letI : IsProbabilityMeasure (su3WilsonProbMeasure L β hβ) := by
    dsimp [su3WilsonProbMeasure]
    infer_instance
  refine Integrable.of_bound
    (Real.measurable_exp.comp
      (su3_action_measurable L β)).aestronglyMeasurable
    (Real.exp (β * (12 * (L ^ 4 : ℝ)))) ?_
  refine ae_of_all _ fun links => ?_
  have hbd := su3_action_nonneg_and_le L β hβ links
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr hbd.2

end Helpers

section JensenAndPartition

/-- Strict positivity of the finite-torus literal `SU(3)` Wilson partition function. -/
theorem su3_wilson_partition_pos
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    0 < su3WilsonPartition L β := by
  have hlow := su3_finite_torus_partition_quantitative_lower_bound L β hβ
    (r := (1 : ℝ) / 6) (by norm_num) (le_refl _)
  have hc : 0 < su3HaarBallLowerCoeff := su3_haar_ball_lower_coeff_pos
  have hpos :
      0 < (su3HaarBallLowerCoeff * ((1 : ℝ) / 6) ^ 4) ^ (4 * L ^ 4) *
        Real.exp (-(96 * β * (L ^ 4 : ℝ) * ((1 : ℝ) / 6))) := by
    positivity
  exact lt_of_lt_of_le hpos hlow

/-- Under `su3FiniteWilsonProbability L β hβ`, the Boltzmann weight cancels the
Gibbs density so `E[exp(+action)] = 1 / su3WilsonPartition L β`. -/
theorem su3_wilson_expected_exp_action_eq_inv_partition
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    (∫ links, Real.exp (fourDimensionalClassAction L su3ClassCost links β)
      ∂su3WilsonProbMeasure L β hβ) =
      1 / su3WilsonPartition L β := by
  change (∫ links, Real.exp (fourDimensionalClassAction L su3ClassCost links β)
    ∂((su3HaarMeasure L).tilted
      (fun links => -(fourDimensionalClassAction L su3ClassCost links β)))) = _
  rw [MeasureTheory.integral_tilted]
  have hZ :
      (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
        ∂su3HaarMeasure L) = su3WilsonPartition L β := rfl
  simp_rw [smul_eq_mul, hZ]
  have hpt :
      ∀ links : FourDimensionalGroupLinks SU3Matrix L,
        (Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) /
            su3WilsonPartition L β) *
          Real.exp (fourDimensionalClassAction L su3ClassCost links β) =
          1 / su3WilsonPartition L β := by
    intro links
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    simp
  simp_rw [hpt]
  letI : IsProbabilityMeasure (su3HaarMeasure L) := by
    dsimp [su3HaarMeasure]
    infer_instance
  rw [MeasureTheory.integral_const, probReal_univ, one_smul]

/-- **Jensen action-density bound:** for all `L ≥ 1` and `β ≥ 0`,
`E_{L,β}[fourDimensionalClassAction] ≤ - Real.log (su3WilsonPartition L β)`. -/
theorem su3_wilson_expected_action_le_neg_log_partition
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    (∫ links, fourDimensionalClassAction L su3ClassCost links β
      ∂su3WilsonProbMeasure L β hβ) ≤
      -Real.log (su3WilsonPartition L β) := by
  letI : IsProbabilityMeasure (su3WilsonProbMeasure L β hβ) := by
    dsimp [su3WilsonProbMeasure]
    infer_instance
  have hjensen :
      Real.exp (∫ links, fourDimensionalClassAction L su3ClassCost links β
        ∂su3WilsonProbMeasure L β hβ) ≤
        ∫ links, Real.exp (fourDimensionalClassAction L su3ClassCost links β)
          ∂su3WilsonProbMeasure L β hβ :=
    convexOn_exp.map_integral_le
      Real.continuous_exp.continuousOn
      isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _)
      (su3_action_integrable L β hβ)
      (su3_exp_action_integrable L β hβ)
  rw [su3_wilson_expected_exp_action_eq_inv_partition L β hβ] at hjensen
  have hZpos : 0 < su3WilsonPartition L β := su3_wilson_partition_pos L β hβ
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rwa [Real.log_exp, one_div, Real.log_inv] at hlog

/-- Explicit `L`-independent weak-coupling logarithmic coefficient from the 8D `SU(3)`
exponential-chart Haar-ball lower bound (`su3HaarBallLowerCoeff`). -/
noncomputable def su3WeakCouplingLogFactor (β : ℝ) : ℝ :=
  8 * Real.log (6 * β) + 2 * Real.log (1 / su3HaarBallLowerCoeff) + 8

theorem su3_haar_ball_lower_coeff_le_one :
    su3HaarBallLowerCoeff ≤ 1 := by
  unfold su3HaarBallLowerCoeff
  let μ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hprob : (μ (su3ClassCostBall ((1 : ℝ) / 6))).toReal ≤ 1 := by
    have h1 : μ (su3ClassCostBall ((1 : ℝ) / 6)) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at h1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  have h13 : (1 : ℝ) ≤ (13 : ℝ) ^ 8 := by norm_num
  calc
    (μ (su3ClassCostBall ((1 : ℝ) / 6))).toReal / (13 : ℝ) ^ 8
      ≤ 1 / (13 : ℝ) ^ 8 := div_le_div_of_nonneg_right hprob (by positivity)
    _ ≤ 1 := div_le_one_of_le₀ h13 (by positivity)

theorem su3_weak_coupling_log_factor_pos {β : ℝ} (hβ1 : 1 ≤ β) :
    0 < su3WeakCouplingLogFactor β := by
  unfold su3WeakCouplingLogFactor
  have h6β : 1 ≤ 6 * β := by linarith
  have hlog1 : 0 ≤ Real.log (6 * β) := Real.log_nonneg h6β
  have hc_pos : 0 < su3HaarBallLowerCoeff := su3_haar_ball_lower_coeff_pos
  have hinv_ge : 1 ≤ 1 / su3HaarBallLowerCoeff :=
    (one_le_div hc_pos).mpr su3_haar_ball_lower_coeff_le_one
  have hlog2 : 0 ≤ Real.log (1 / su3HaarBallLowerCoeff) := Real.log_nonneg hinv_ge
  linarith

/-- **Volume-uniform mean plaquette cost bound:** using
`su3_finite_torus_partition_quantitative_lower_bound` at `r = 1 / (6 * β)`, the `L^4`
extensive factor cancels identically between `- Real.log (su3WilsonPartition L β)` and
the `6 * L^4` plaquette count, yielding an `L`-independent `O((log β + 1) / β)` bound
for all `L ≥ 1` and all `β ≥ 1`. -/
theorem su3_wilson_mean_plaquette_cost_le
    (L : ℕ) [NeZero L] (β : ℝ) (hβ1 : 1 ≤ β) :
    (∑ p ∈ fourDimensionalPlaquetteSet L,
      ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
        ∂su3WilsonProbMeasure L β (by linarith)) / (6 * (L ^ 4 : ℝ)) ≤
      su3WeakCouplingLogFactor β / (3 * β) := by
  have hβ0 : 0 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hLpos : (0 : ℝ) < (L ^ 4 : ℝ) := by
    have hL : 0 < L := NeZero.pos L
    positivity
  let r : ℝ := 1 / (6 * β)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ (1 : ℝ) / 6 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpart := su3_finite_torus_partition_quantitative_lower_bound L β hβ0 hr0 hr1
  have hc : 0 < su3HaarBallLowerCoeff := su3_haar_ball_lower_coeff_pos
  have hBpos :
      0 < (su3HaarBallLowerCoeff * r ^ 4) ^ (4 * L ^ 4) *
        Real.exp (-(96 * β * (L ^ 4 : ℝ) * r)) := by positivity
  have hlog_part :
      -Real.log (su3WilsonPartition L β) ≤
        -Real.log ((su3HaarBallLowerCoeff * r ^ 4) ^ (4 * L ^ 4) *
          Real.exp (-(96 * β * (L ^ 4 : ℝ) * r))) := by
    exact neg_le_neg (Real.log_le_log hBpos hpart)
  have hlog_eval :
      -Real.log ((su3HaarBallLowerCoeff * r ^ 4) ^ (4 * L ^ 4) *
          Real.exp (-(96 * β * (L ^ 4 : ℝ) * r))) =
        (L ^ 4 : ℝ) *
          (16 * Real.log (6 * β) + 4 * Real.log (1 / su3HaarBallLowerCoeff) + 16) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_mul hc.ne' (pow_ne_zero 4 hr0.ne'),
      Real.log_pow, Real.log_exp]
    have hlogc : Real.log su3HaarBallLowerCoeff = -Real.log (1 / su3HaarBallLowerCoeff) := by
      rw [one_div, Real.log_inv, neg_neg]
    have hlogr : Real.log r = -Real.log (6 * β) := by
      dsimp [r]
      rw [one_div, Real.log_inv]
    have h96 : 96 * β * (L ^ 4 : ℝ) * r = 16 * (L ^ 4 : ℝ) := by
      dsimp [r]
      field_simp [hβpos.ne']
      ring
    rw [hlogc, hlogr, h96]
    push_cast
    ring
  have hjensen := su3_wilson_expected_action_le_neg_log_partition L β hβ0
  have hact_eq :
      (∫ links, fourDimensionalClassAction L su3ClassCost links β
        ∂su3WilsonProbMeasure L β hβ0) =
        β * ∑ p ∈ fourDimensionalPlaquetteSet L,
          ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
            ∂su3WilsonProbMeasure L β hβ0 := by
    have hfn :
        (fun links : FourDimensionalGroupLinks SU3Matrix L =>
          fourDimensionalClassAction L su3ClassCost links β) =
        (fun links : FourDimensionalGroupLinks SU3Matrix L =>
          β * ∑ p ∈ fourDimensionalPlaquetteSet L,
            su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) := rfl
    rw [hfn, MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum]
    intro p _
    exact su3_plaquette_cost_integrable L β hβ0 p
  have hcomb :
      β * ∑ p ∈ fourDimensionalPlaquetteSet L,
          ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
            ∂su3WilsonProbMeasure L β hβ0 ≤
        (L ^ 4 : ℝ) *
          (16 * Real.log (6 * β) + 4 * Real.log (1 / su3HaarBallLowerCoeff) + 16) := by
    calc
      β * ∑ p ∈ fourDimensionalPlaquetteSet L,
          ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
            ∂su3WilsonProbMeasure L β hβ0
        = ∫ links, fourDimensionalClassAction L su3ClassCost links β
            ∂su3WilsonProbMeasure L β hβ0 := hact_eq.symm
      _ ≤ -Real.log (su3WilsonPartition L β) := hjensen
      _ ≤ -Real.log ((su3HaarBallLowerCoeff * r ^ 4) ^ (4 * L ^ 4) *
            Real.exp (-(96 * β * (L ^ 4 : ℝ) * r))) := hlog_part
      _ = (L ^ 4 : ℝ) *
            (16 * Real.log (6 * β) + 4 * Real.log (1 / su3HaarBallLowerCoeff) + 16) := hlog_eval
  have hden1 : 0 < 6 * (L ^ 4 : ℝ) := by positivity
  have hden2 : 0 < 3 * β := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  unfold su3WeakCouplingLogFactor
  nlinarith

end JensenAndPartition

section TorusSymmetry

private def su3CoordPermLinks
    (L : ℕ)
    (eCoord : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    FourDimensionalGroupLinks SU3Matrix L :=
  fun x μ => links (eCoord (x, μ)).1 (eCoord (x, μ)).2

private noncomputable def su3CoordPermEquiv
    (L : ℕ)
    (eCoord : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4)) :
    FourDimensionalGroupLinks SU3Matrix L ≃ᵐ FourDimensionalGroupLinks SU3Matrix L where
  toFun := su3CoordPermLinks L eCoord
  invFun := su3CoordPermLinks L eCoord.symm
  left_inv links := by
    funext x μ
    simp [su3CoordPermLinks]
  right_inv links := by
    funext x μ
    simp [su3CoordPermLinks]
  measurable_toFun := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact (measurable_pi_apply (eCoord (x, μ)).2).comp
      (measurable_pi_apply (eCoord (x, μ)).1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact (measurable_pi_apply (eCoord.symm (x, μ)).2).comp
      (measurable_pi_apply (eCoord.symm (x, μ)).1)

private theorem su3_coordPermEquiv_apply
    (L : ℕ)
    (eCoord : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3CoordPermEquiv L eCoord links x μ =
      links (eCoord (x, μ)).1 (eCoord (x, μ)).2 := rfl

private theorem su3_native_haar_coord_perm_measurePreserving
    (L : ℕ) [NeZero L]
    (eCoord : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4)) :
    MeasurePreserving (su3CoordPermEquiv L eCoord)
      (su3HaarMeasure L) (su3HaarMeasure L) := by
  change MeasurePreserving (su3CoordPermLinks L eCoord)
    (su3HaarMeasure L) (su3HaarMeasure L)
  dsimp [su3HaarMeasure]
  rw [four_dimensional_native_haar_eq_product_haar_closed SU3Matrix L]
  let Coord := FourDimensionalTorusSite L × Fin 4
  let h : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  haveI : IsProbabilityMeasure h := inferInstance
  let eFlat : FourDimensionalGroupLinks SU3Matrix L ≃ᵐ (Coord → SU3Matrix) :=
    (MeasurableEquiv.curry (FourDimensionalTorusSite L) (Fin 4) SU3Matrix).symm
  have heFlat : MeasurePreserving eFlat
      ((fourDimensionalProductLinkHaar SU3Matrix L :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))
      (Measure.pi (fun _ : Coord => h)) := by
    refine ⟨eFlat.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hprod_coe :
        ((fourDimensionalProductLinkHaar SU3Matrix L :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) =
        Measure.pi (fun _ : FourDimensionalTorusSite L => Measure.pi (fun _ : Fin 4 => h)) := by
      ext t ht
      simp [fourDimensionalProductLinkHaar, ProbabilityMeasure.pi, h]
    rw [hprod_coe, Measure.map_apply eFlat.measurable (MeasurableSet.univ_pi hs)]
    have hpre :
        eFlat ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun x : FourDimensionalTorusSite L =>
            Set.univ.pi (fun μ : Fin 4 => s (x, μ))) := by
      ext links
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun hx x μ => hx (x, μ), fun hx ⟨x, μ⟩ => hx x μ⟩
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ x : FourDimensionalTorusSite L,
        (Measure.pi (fun _ : Fin 4 => h)) (Set.univ.pi (fun μ : Fin 4 => s (x, μ))) =
          ∏ μ : Fin 4, h (s (x, μ)) := fun x => Measure.pi_pi _ _
    simp_rw [hinner]
    exact (Fintype.prod_prod_type' (fun x μ => h (s (x, μ)))).symm
  let ePerm : (Coord → SU3Matrix) ≃ᵐ (Coord → SU3Matrix) :=
    { toFun := fun f q => f (eCoord q)
      invFun := fun f q => f (eCoord.symm q)
      left_inv := fun f => by funext q; simp
      right_inv := fun f => by funext q; simp
      measurable_toFun := measurable_pi_lambda _ fun q => measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun q => measurable_pi_apply _ }
  have hePerm : MeasurePreserving ePerm
      (Measure.pi (fun _ : Coord => h)) (Measure.pi (fun _ : Coord => h)) := by
    have hfun : (⇑ePerm : (Coord → SU3Matrix) → (Coord → SU3Matrix)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Coord => SU3Matrix) eCoord.symm) := by
      funext f q
      simp only [ePerm, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
        Equiv.piCongrLeft_apply, Equiv.symm_symm, eq_rec_constant]
      rfl
    exact hfun ▸ measurePreserving_piCongrLeft (fun _ => h) eCoord.symm
  have hcomp : su3CoordPermLinks L eCoord = eFlat.symm ∘ ePerm ∘ eFlat := by
    funext links x μ
    simp only [Function.comp_apply, eFlat, MeasurableEquiv.symm_symm]
    rw [MeasurableEquiv.curry_apply]
    rfl
  rw [hcomp]
  exact heFlat.symm.comp (hePerm.comp heFlat)

private theorem su3_wilson_expectation_invariant_of_measurePreserving
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (T : FourDimensionalGroupLinks SU3Matrix L ≃ᵐ FourDimensionalGroupLinks SU3Matrix L)
    (hHaar : MeasurePreserving T (su3HaarMeasure L) (su3HaarMeasure L))
    (hAct : ∀ links,
      fourDimensionalClassAction L su3ClassCost (T links) β =
        fourDimensionalClassAction L su3ClassCost links β)
    (f : FourDimensionalGroupLinks SU3Matrix L → ℝ) :
    (∫ links, f (T links) ∂su3WilsonProbMeasure L β hβ) =
      ∫ links, f links ∂su3WilsonProbMeasure L β hβ := by
  have htilted (g : FourDimensionalGroupLinks SU3Matrix L → ℝ) :
      (∫ links, g links ∂su3WilsonProbMeasure L β hβ) =
        (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * g links
          ∂su3HaarMeasure L) /
          (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
            ∂su3HaarMeasure L) := by
    change (∫ links, g links
      ∂((su3HaarMeasure L).tilted
        (fun links => -(fourDimensionalClassAction L su3ClassCost links β)))) = _
    rw [MeasureTheory.integral_tilted]
    simp only [smul_eq_mul]
    simp_rw [div_mul_eq_mul_div]
    rw [MeasureTheory.integral_div]
  rw [htilted (fun links => f (T links)), htilted f]
  congr 1
  have hpre :
      (fun links =>
        Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * f (T links)) =
      (fun links =>
        (Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * f links)) ∘ T := by
    funext links
    simp [Function.comp_apply, hAct links]
  rw [hpre]
  exact hHaar.integral_comp'
    (fun links => Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * f links)

private def su3SiteTranslateEquiv (L : ℕ) (a : FourDimensionalTorusSite L) :
    (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4) :=
  Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 4))

private theorem su3_siteTranslateEquiv_apply
    {L : ℕ} (a : FourDimensionalTorusSite L) (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3SiteTranslateEquiv L a (x, μ) = (x + a, μ) := rfl

private theorem su3_shift_add_right
    {L : ℕ} (x a : FourDimensionalTorusSite L) (ρ : Fin 4) :
    fourDimensionalShift (x + a) ρ = fourDimensionalShift x ρ + a := by
  ext α
  by_cases hα : α = ρ
  · subst hα
    simp [fourDimensionalShift, add_assoc, add_comm, add_left_comm]
  · simp [fourDimensionalShift, hα]

private theorem su3_plaquette_siteTranslate
    {L : ℕ} (a : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette (su3CoordPermEquiv L (su3SiteTranslateEquiv L a) links) x μ ν =
      fourDimensionalPlaquette links (x + a) μ ν := by
  unfold fourDimensionalPlaquette
  simp only [su3_coordPermEquiv_apply, su3_siteTranslateEquiv_apply]
  rw [su3_shift_add_right x a μ, su3_shift_add_right x a ν]

private theorem su3_wilson_action_siteTranslate_invariant
    (L : ℕ) [NeZero L] (a : FourDimensionalTorusSite L) (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    fourDimensionalClassAction L su3ClassCost
      (su3CoordPermEquiv L (su3SiteTranslateEquiv L a) links) β =
      fourDimensionalClassAction L su3ClassCost links β := by
  unfold fourDimensionalClassAction
  refine congrArg (β * ·) ?_
  refine Finset.sum_equiv
    (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 4 × Fin 4))) ?_ ?_
  · intro p
    simp only [fourDimensionalPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.prodCongr_apply, Prod.map_snd, Equiv.refl_apply]
  · intro p _
    exact congrArg su3ClassCost (su3_plaquette_siteTranslate a links p.1 p.2.1 p.2.2)

private def su3AxisSiteMap (L : ℕ) (π : Equiv.Perm (Fin 4))
    (x : FourDimensionalTorusSite L) : FourDimensionalTorusSite L :=
  fun α => x (π.symm α)

private def su3AxisSiteEquiv (L : ℕ) (π : Equiv.Perm (Fin 4)) :
    FourDimensionalTorusSite L ≃ FourDimensionalTorusSite L where
  toFun := su3AxisSiteMap L π
  invFun := fun x α => x (π α)
  left_inv := fun x => by funext α; simp [su3AxisSiteMap]
  right_inv := fun x => by funext α; simp [su3AxisSiteMap]

private def su3AxisCoordEquiv (L : ℕ) (π : Equiv.Perm (Fin 4)) :
    (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4) :=
  Equiv.prodCongr (su3AxisSiteEquiv L π) π

private theorem su3_axisCoordEquiv_apply
    {L : ℕ} (π : Equiv.Perm (Fin 4)) (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3AxisCoordEquiv L π (x, μ) = (su3AxisSiteMap L π x, π μ) := rfl

private theorem su3_axisSiteMap_shift
    {L : ℕ} (π : Equiv.Perm (Fin 4)) (x : FourDimensionalTorusSite L) (ρ : Fin 4) :
    su3AxisSiteMap L π (fourDimensionalShift x ρ) =
      fourDimensionalShift (su3AxisSiteMap L π x) (π ρ) := by
  ext α
  dsimp [su3AxisSiteMap, fourDimensionalShift]
  by_cases hα : α = π ρ
  · subst hα
    rw [π.symm_apply_apply, Function.update_self, Function.update_self]
  · have hsymm : π.symm α ≠ ρ := by
      intro h
      exact hα (by simpa using congrArg π h)
    rw [Function.update_of_ne hsymm, Function.update_of_ne hα]
    rfl

private theorem su3_plaquette_axisPerm
    {L : ℕ} (π : Equiv.Perm (Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette (su3CoordPermEquiv L (su3AxisCoordEquiv L π) links) x μ ν =
      fourDimensionalPlaquette links (su3AxisSiteMap L π x) (π μ) (π ν) := by
  unfold fourDimensionalPlaquette
  simp only [su3_coordPermEquiv_apply, su3_axisCoordEquiv_apply]
  rw [su3_axisSiteMap_shift π x μ, su3_axisSiteMap_shift π x ν]

private theorem su3_wilson_action_axisPerm_invariant
    (L : ℕ) [NeZero L] (π : Equiv.Perm (Fin 4)) (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    fourDimensionalClassAction L su3ClassCost
      (su3CoordPermEquiv L (su3AxisCoordEquiv L π) links) β =
      fourDimensionalClassAction L su3ClassCost links β := by
  unfold fourDimensionalClassAction
  refine congrArg (β * ·) ?_
  refine Finset.sum_bij'
    (fun p _ =>
      (su3AxisSiteEquiv L π p.1,
        if π p.2.1 < π p.2.2 then (π p.2.1, π p.2.2) else (π p.2.2, π p.2.1)))
    (fun q _ =>
      ((su3AxisSiteEquiv L π).symm q.1,
        if π.symm q.2.1 < π.symm q.2.2 then (π.symm q.2.1, π.symm q.2.2)
        else (π.symm q.2.2, π.symm q.2.1)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hμν : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (fun e => hμν.ne (π.injective e.symm))
  · intro q hq
    have hαβ : q.2.1 < q.2.2 := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (fun e => hαβ.ne (π.symm.injective e.symm))
  · intro p hp
    have hμν : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp).2
    by_cases h : π p.2.1 < π p.2.2
    · refine Prod.ext ((su3AxisSiteEquiv L π).left_inv p.1) ?_
      simp [h, hμν]
    · refine Prod.ext ((su3AxisSiteEquiv L π).left_inv p.1) ?_
      simp [h, not_lt_of_gt hμν]
  · intro q hq
    have hαβ : q.2.1 < q.2.2 := (Finset.mem_filter.mp hq).2
    by_cases h : π.symm q.2.1 < π.symm q.2.2
    · refine Prod.ext ((su3AxisSiteEquiv L π).right_inv q.1) ?_
      simp [h, hαβ]
    · refine Prod.ext ((su3AxisSiteEquiv L π).right_inv q.1) ?_
      simp [h, not_lt_of_gt hαβ]
  · intro p _
    rw [su3_plaquette_axisPerm]
    dsimp only [su3AxisSiteEquiv, Equiv.coe_fn_mk]
    split_ifs with h
    · rfl
    · rw [su3_plaquette_swap_axes links (su3AxisSiteMap L π p.1) (π p.2.2) (π p.2.1)]
      exact (su3_class_cost_inv _).symm

private theorem exists_perm_pair
    {μ₁ ν₁ μ₂ ν₂ : Fin 4} (h₁ : μ₁ ≠ ν₁) (h₂ : μ₂ ≠ ν₂) :
    ∃ π : Equiv.Perm (Fin 4), π μ₁ = μ₂ ∧ π ν₁ = ν₂ := by
  let π₁ : Equiv.Perm (Fin 4) := Equiv.swap μ₁ μ₂
  let ν₁' : Fin 4 := π₁ ν₁
  have hν₁' : ν₁' ≠ μ₂ := by
    intro h
    apply h₁
    apply π₁.injective
    simpa [ν₁', π₁] using h.symm
  let π : Equiv.Perm (Fin 4) := (Equiv.swap ν₁' ν₂) * π₁
  refine ⟨π, ?_, ?_⟩
  · change Equiv.swap ν₁' ν₂ (π₁ μ₁) = μ₂
    have hμ : π₁ μ₁ = μ₂ := Equiv.swap_apply_left μ₁ μ₂
    rw [hμ, Equiv.swap_apply_of_ne_of_ne hν₁'.symm h₂]
  · change Equiv.swap ν₁' ν₂ (π₁ ν₁) = ν₂
    exact Equiv.swap_apply_left ν₁' ν₂

/-- Exact 4D torus homogeneity and isotropy: under `su3FiniteWilsonProbability L β hβ`,
every oriented plaquette `p ∈ fourDimensionalPlaquetteSet L` has the exact same expected
class cost. -/
theorem su3_wilson_single_plaquette_cost_expectation_eq
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    {p q : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ fourDimensionalPlaquetteSet L)
    (hq : q ∈ fourDimensionalPlaquetteSet L) :
    (∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
      ∂su3WilsonProbMeasure L β hβ) =
      ∫ links, su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2)
        ∂su3WilsonProbMeasure L β hβ := by
  have hp_ne : p.2.1 ≠ p.2.2 := ((Finset.mem_filter.mp hp).2).ne
  have hq_ne : q.2.1 ≠ q.2.2 := ((Finset.mem_filter.mp hq).2).ne
  obtain ⟨π, hπ1, hπ2⟩ := exists_perm_pair hp_ne hq_ne
  let a : FourDimensionalTorusSite L := q.1 - su3AxisSiteMap L π p.1
  have hsite : su3AxisSiteMap L π p.1 + a = q.1 := by
    dsimp [a]
    abel
  have h_axis :=
    su3_wilson_expectation_invariant_of_measurePreserving L β hβ
      (su3CoordPermEquiv L (su3AxisCoordEquiv L π))
      (su3_native_haar_coord_perm_measurePreserving L (su3AxisCoordEquiv L π))
      (su3_wilson_action_axisPerm_invariant L π β)
      (fun links => su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))
  have h_shift :=
    su3_wilson_expectation_invariant_of_measurePreserving L β hβ
      (su3CoordPermEquiv L (su3SiteTranslateEquiv L a))
      (su3_native_haar_coord_perm_measurePreserving L (su3SiteTranslateEquiv L a))
      (su3_wilson_action_siteTranslate_invariant L a β)
      (fun links => su3ClassCost
        (fourDimensionalPlaquette links (su3AxisSiteMap L π p.1) q.2.1 q.2.2))
  have hstep1 :
      (∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
        ∂su3WilsonProbMeasure L β hβ) =
      ∫ links, su3ClassCost
        (fourDimensionalPlaquette links (su3AxisSiteMap L π p.1) q.2.1 q.2.2)
        ∂su3WilsonProbMeasure L β hβ := by
    rw [← h_axis]
    congr 1
    funext links
    rw [su3_plaquette_axisPerm, hπ1, hπ2]
  have hstep2 :
      (∫ links, su3ClassCost
        (fourDimensionalPlaquette links (su3AxisSiteMap L π p.1) q.2.1 q.2.2)
        ∂su3WilsonProbMeasure L β hβ) =
      ∫ links, su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2)
        ∂su3WilsonProbMeasure L β hβ := by
    rw [← h_shift]
    congr 1
    funext links
    rw [su3_plaquette_siteTranslate, hsite]
  exact hstep1.trans hstep2

end TorusSymmetry

section LocalPlaquetteSuppression

/-- **Main local weak-coupling expectation theorem (uniform in ALL volumes `L ≥ 1`):**
For every `L ≥ 1`, every `β ≥ 1`, and every plaquette `p ∈ fourDimensionalPlaquetteSet L`,
the expected literal `SU(3)` Wilson plaquette cost under `su3FiniteWilsonProbability L β hβ`
is bounded independently of `L` by `su3WeakCouplingLogFactor β / (3 * β)`. -/
theorem su3_wilson_single_plaquette_cost_expectation_le
    (L : ℕ) [NeZero L] (β : ℝ) (hβ1 : 1 ≤ β)
    {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ fourDimensionalPlaquetteSet L) :
    (∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
      ∂((su3FiniteWilsonProbability L β (by linarith) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))) ≤
      su3WeakCouplingLogFactor β / (3 * β) := by
  change (∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
    ∂su3WilsonProbMeasure L β (by linarith)) ≤ _
  have hmean := su3_wilson_mean_plaquette_cost_le L β hβ1
  have hsum_eq :
      ∑ q ∈ fourDimensionalPlaquetteSet L,
        ∫ links, su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2)
          ∂su3WilsonProbMeasure L β (by linarith) =
        (6 * (L ^ 4 : ℝ)) *
          ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
            ∂su3WilsonProbMeasure L β (by linarith) := by
    have hcongr :
        ∑ q ∈ fourDimensionalPlaquetteSet L,
          ∫ links, su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2)
            ∂su3WilsonProbMeasure L β (by linarith) =
          ∑ _q ∈ fourDimensionalPlaquetteSet L,
            ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
              ∂su3WilsonProbMeasure L β (by linarith) := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      exact su3_wilson_single_plaquette_cost_expectation_eq L β (by linarith) hq hp
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, su3_four_dimensional_plaquette_set_card]
    push_cast
    rfl
  have hLpos : (0 : ℝ) < 6 * (L ^ 4 : ℝ) := by
    have hL : 0 < L := NeZero.pos L
    positivity
  have hdiv :
      (∑ q ∈ fourDimensionalPlaquetteSet L,
        ∫ links, su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2)
          ∂su3WilsonProbMeasure L β (by linarith)) / (6 * (L ^ 4 : ℝ)) =
        ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
          ∂su3WilsonProbMeasure L β (by linarith) := by
    rw [hsum_eq, mul_div_cancel_left₀ _ hLpos.ne']
  rwa [hdiv] at hmean

/-- **Main local weak-coupling suppression theorem (uniform in ALL volumes `L ≥ 1`):**
For every `L ≥ 1`, every `β ≥ 1`, every threshold `ε > 0`, and every plaquette
`p ∈ fourDimensionalPlaquetteSet L`, the high-cost literal `SU(3)` plaquette probability under
`su3FiniteWilsonProbability L β hβ` satisfies
`(su3FiniteWilsonProbability L β hβ {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal ≤ su3WeakCouplingLogFactor β / (3 * β * ε)`,
using the 8D `SU(3)` Haar-ball lower bound from `fc9ee9ad7` with `L^4` cancelling identically. -/
theorem su3_wilson_single_plaquette_high_cost_prob_le
    (L : ℕ) [NeZero L] (β : ℝ) (hβ1 : 1 ≤ β) {ε : ℝ} (hε : 0 < ε)
    {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ fourDimensionalPlaquetteSet L) :
    ((((su3FiniteWilsonProbability L β (by linarith) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
        {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal) ≤
      su3WeakCouplingLogFactor β / (3 * β * ε) := by
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    su3WilsonProbMeasure L β (by linarith)
  have hmarkov :
      ε * μ.real {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)} ≤
        ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) ∂μ :=
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun links => (su3_class_cost_bounds _).1)
      (su3_plaquette_cost_integrable L β (by linarith) p)
      ε
  have hexp := su3_wilson_single_plaquette_cost_expectation_le L β hβ1 hp
  have hle :
      ε * (μ {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal ≤
        su3WeakCouplingLogFactor β / (3 * β) := by
    calc
      ε * (μ {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal
        = ε * μ.real {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)} := by
            simp [Measure.real_def]
      _ ≤ ∫ links, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) ∂μ := hmarkov
      _ ≤ su3WeakCouplingLogFactor β / (3 * β) := hexp
  have hdiv :
      (μ {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal ≤
        (su3WeakCouplingLogFactor β / (3 * β)) / ε :=
    (le_div_iff₀' hε).mpr hle
  rwa [div_div] at hdiv

end LocalPlaquetteSuppression

section NegativeControlsAndObstructions

private theorem su3_haar_isMulLeftInvariant (L : ℕ) [NeZero L] :
    Measure.IsMulLeftInvariant (su3HaarMeasure L) := by
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) := Measure.haar
  haveI : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  let finite : FiniteMeasure (FourDimensionalGroupLinks SU3Matrix L) := ⟨μ, inferInstance⟩
  letI : Measure.IsMulLeftInvariant (finite : Measure (FourDimensionalGroupLinks SU3Matrix L)) :=
    ⟨fun g => MeasureTheory.map_mul_left_eq_self μ g⟩
  have hμ : μ ≠ 0 := NeZero.ne μ
  have hfinite : finite ≠ 0 := by
    intro h
    apply hμ
    exact congrArg (fun ν : FiniteMeasure (FourDimensionalGroupLinks SU3Matrix L) =>
      (ν : Measure (FourDimensionalGroupLinks SU3Matrix L))) h
  refine ⟨fun a => ?_⟩
  change Measure.map (fun x => a * x)
    ((finite.normalize : ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)) =
    ((finite.normalize : ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
  rw [finite.toMeasure_normalize_eq_of_nonzero hfinite, Measure.map_smul,
    MeasureTheory.map_mul_left_eq_self]

private theorem su3_haar_isMulRightInvariant (L : ℕ) [NeZero L] :
    Measure.IsMulRightInvariant (su3HaarMeasure L) := by
  letI : IsProbabilityMeasure (su3HaarMeasure L) := by
    dsimp [su3HaarMeasure]
    infer_instance
  letI : Measure.IsMulLeftInvariant (su3HaarMeasure L) := su3_haar_isMulLeftInvariant L
  refine ⟨fun b => ?_⟩
  let ν : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    Measure.map (fun x => x * b) (su3HaarMeasure L)
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_id.mul measurable_const).aemeasurable
  letI : Measure.IsMulLeftInvariant ν := by
    dsimp [ν]
    infer_instance
  exact compact_group_left_invariant_probability_unique ν (su3HaarMeasure L)

private theorem su3_gaugeTransform_measurable
    (L : ℕ) (g : FourDimensionalGroupGauge SU3Matrix L) :
    Measurable (fourDimensionalGaugeTransform g) := by
  let a : FourDimensionalGroupLinks SU3Matrix L := fun x _ => g x
  let b : FourDimensionalGroupLinks SU3Matrix L := fun x μ => (g (fourDimensionalShift x μ))⁻¹
  have hgauge_eq :
      fourDimensionalGaugeTransform g =
        (fun links : FourDimensionalGroupLinks SU3Matrix L => links * b) ∘
          (fun links : FourDimensionalGroupLinks SU3Matrix L => a * links) := by
    funext links x μ
    rfl
  rw [hgauge_eq]
  exact (measurable_id.mul measurable_const).comp (measurable_const.mul measurable_id)

private theorem su3_wilson_gaugeTransform_invariant
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (g : FourDimensionalGroupGauge SU3Matrix L) :
    Measure.map (fourDimensionalGaugeTransform g) (su3WilsonProbMeasure L β hβ) =
      su3WilsonProbMeasure L β hβ := by
  let a : FourDimensionalGroupLinks SU3Matrix L := fun x _ => g x
  let b : FourDimensionalGroupLinks SU3Matrix L := fun x μ => (g (fourDimensionalShift x μ))⁻¹
  haveI : Measure.IsMulLeftInvariant (su3HaarMeasure L) := su3_haar_isMulLeftInvariant L
  haveI : Measure.IsMulRightInvariant (su3HaarMeasure L) := su3_haar_isMulRightInvariant L
  let mL : FourDimensionalGroupLinks SU3Matrix L → FourDimensionalGroupLinks SU3Matrix L :=
    fun links => a * links
  let mR : FourDimensionalGroupLinks SU3Matrix L → FourDimensionalGroupLinks SU3Matrix L :=
    fun links => links * b
  have hmL : Measurable mL := measurable_const.mul measurable_id
  have hmR : Measurable mR := measurable_id.mul measurable_const
  have hgauge_eq : fourDimensionalGaugeTransform g = mR ∘ mL := by
    funext links x μ
    rfl
  have hT_meas : Measurable (fourDimensionalGaugeTransform g) := su3_gaugeTransform_measurable L g
  have hHaar_map : Measure.map (fourDimensionalGaugeTransform g) (su3HaarMeasure L) =
      su3HaarMeasure L := by
    rw [hgauge_eq, ← Measure.map_map hmR hmL]
    rw [MeasureTheory.map_mul_left_eq_self (su3HaarMeasure L) a,
      MeasureTheory.map_mul_right_eq_self (su3HaarMeasure L) b]
  ext s hs
  rw [Measure.map_apply hT_meas hs]
  change ((su3HaarMeasure L).tilted
      (fun links => -(fourDimensionalClassAction L su3ClassCost links β)))
      (fourDimensionalGaugeTransform g ⁻¹' s) =
    ((su3HaarMeasure L).tilted
      (fun links => -(fourDimensionalClassAction L su3ClassCost links β))) s
  rw [Measure.tilted, MeasureTheory.withDensity_apply _ (hs.preimage hT_meas),
    MeasureTheory.withDensity_apply _ hs]
  have hcongr :
      ∫⁻ x in fourDimensionalGaugeTransform g ⁻¹' s,
        ENNReal.ofReal
          (Real.exp (-(fourDimensionalClassAction L su3ClassCost x β)) /
            ∫ z, Real.exp (-(fourDimensionalClassAction L su3ClassCost z β))
              ∂su3HaarMeasure L) ∂su3HaarMeasure L =
      ∫⁻ x in fourDimensionalGaugeTransform g ⁻¹' s,
        ENNReal.ofReal
          (Real.exp (-(fourDimensionalClassAction L su3ClassCost
            (fourDimensionalGaugeTransform g x) β)) /
            ∫ z, Real.exp (-(fourDimensionalClassAction L su3ClassCost z β))
              ∂su3HaarMeasure L) ∂su3HaarMeasure L := by
    refine setLIntegral_congr_fun (hs.preimage hT_meas) ?_
    intro x _
    dsimp only
    rw [four_dimensional_class_action_gauge_invariant L su3ClassCost
      su3_class_cost_conj_invariant g x β]
  rw [hcongr]
  have hmap :=
    MeasureTheory.setLIntegral_map (μ := su3HaarMeasure L) (s := s)
      (f := fun y => ENNReal.ofReal
        (Real.exp (-(fourDimensionalClassAction L su3ClassCost y β)) /
          ∫ z, Real.exp (-(fourDimensionalClassAction L su3ClassCost z β))
            ∂su3HaarMeasure L))
      (g := fourDimensionalGaugeTransform g)
      hs
      (((Real.measurable_exp.comp
        (su3_action_measurable L β).neg).div_const _).ennreal_ofReal)
      hT_meas
  rw [hHaar_map] at hmap
  exact hmap.symm

/-- **Unfixed single-link marginal impossibility:** for every `L ≥ 2`, `β ≥ 0`, site `x₀`,
and direction `μ₀`, vertex gauge invariance forces the marginal law of the single unfixed
link `links x₀ μ₀` under `su3FiniteWilsonProbability L β hβ` to equal
`compactGroupNativeHaar SU3Matrix`, completely independent of `β`. Thus any weak-coupling
local suppression statement must target gauge-invariant observables (such as plaquettes) or
gauge-fixed configurations, not unfixed single links. -/
theorem su3_wilson_single_link_marginal_eq_haar
    (L : ℕ) [NeZero L] (hL2 : 2 ≤ L) (β : ℝ) (hβ : 0 ≤ β)
    (x₀ : FourDimensionalTorusSite L) (μ₀ : Fin 4) :
    Measure.map (fun links : FourDimensionalGroupLinks SU3Matrix L => links x₀ μ₀)
      ((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)) =
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix) := by
  let ν : Measure SU3Matrix :=
    Measure.map (fun links : FourDimensionalGroupLinks SU3Matrix L => links x₀ μ₀)
      (su3WilsonProbMeasure L β hβ)
  change ν = _
  have hproj_meas : Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L => links x₀ μ₀) :=
    (measurable_pi_apply μ₀).comp (measurable_pi_apply x₀)
  letI : IsProbabilityMeasure (su3WilsonProbMeasure L β hβ) := by
    dsimp [su3WilsonProbMeasure]
    infer_instance
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map hproj_meas.aemeasurable
  have hshift_ne : fourDimensionalShift x₀ μ₀ ≠ x₀ := by
    intro h
    have hcoord := congrFun h μ₀
    simp only [fourDimensionalShift, Function.update_self] at hcoord
    have h1zero : (1 : ZMod L) = 0 := by
      have hsub := congrArg (fun t : ZMod L => t - x₀ μ₀) hcoord
      simpa using hsub
    haveI : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero h1zero
  haveI : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun h => ?_⟩
    let g : FourDimensionalGroupGauge SU3Matrix L := fun y => if y = x₀ then h else 1
    have hgauge_proj :
        (fun links : FourDimensionalGroupLinks SU3Matrix L =>
          (fourDimensionalGaugeTransform g links) x₀ μ₀) =
          (fun links => h * links x₀ μ₀) := by
      funext links
      simp [fourDimensionalGaugeTransform, g, hshift_ne]
    have hmul_meas : Measurable (fun u : SU3Matrix => h * u) :=
      measurable_const.mul measurable_id
    calc
      Measure.map (fun u : SU3Matrix => h * u) ν
        = Measure.map (fun links : FourDimensionalGroupLinks SU3Matrix L => h * links x₀ μ₀)
            (su3WilsonProbMeasure L β hβ) := by
              rw [Measure.map_map hmul_meas hproj_meas]
              rfl
      _ = Measure.map (fun links : FourDimensionalGroupLinks SU3Matrix L =>
            (fourDimensionalGaugeTransform g links) x₀ μ₀)
            (su3WilsonProbMeasure L β hβ) := by
              rw [hgauge_proj]
      _ = Measure.map (fun links => links x₀ μ₀)
            (Measure.map (fourDimensionalGaugeTransform g) (su3WilsonProbMeasure L β hβ)) := by
              rw [Measure.map_map hproj_meas (su3_gaugeTransform_measurable L g)]
              rfl
      _ = ν := by
              rw [su3_wilson_gaugeTransform_invariant L β hβ g]
  haveI : Measure.IsMulLeftInvariant
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix) :=
    ⟨fun h => compact_group_native_haar_left_invariant SU3Matrix h⟩
  exact compact_group_left_invariant_probability_unique ν
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)

/-- Diagonal involution `diag(-1, -1, 1) ∈ SU3Matrix` generating worst-case staple
frustration in a single-link conditional distribution. -/
def su3DiagSignMatrix : SU3Matrix :=
  ⟨Matrix.diagonal ![-1, -1, (1 : ℂ)], by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    · rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp⟩

private theorem su3_diagSignMatrix_mul_self :
    su3DiagSignMatrix * su3DiagSignMatrix = (1 : SU3Matrix) := by
  ext i j
  change (su3DiagSignMatrix.1 * su3DiagSignMatrix.1) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
  dsimp [su3DiagSignMatrix]
  rw [Matrix.diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp

/-- **Algebraic 1-link conditional frustration identity:** for every `U : SU3Matrix`,
`su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix) ≥ 4 / 3`. -/
theorem su3_frustrated_pair_cost_sum_ge_four_thirds (U : SU3Matrix) :
    (4 : ℝ) / 3 ≤ su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix) := by
  have htr :
      (U.1).trace + (U.1 * su3DiagSignMatrix.1).trace = 2 * U.1 2 2 := by
    have hmul :
        (U.1 * su3DiagSignMatrix.1).trace = -(U.1 0 0) - U.1 1 1 + U.1 2 2 := by
      dsimp only [su3DiagSignMatrix, Matrix.trace, Matrix.diag]
      rw [Fin.sum_univ_three]
      simp [Matrix.mul_apply, Fin.sum_univ_three]
      ring
    have hU : (U.1).trace = U.1 0 0 + U.1 1 1 + U.1 2 2 := by
      dsimp only [Matrix.trace, Matrix.diag]
      rw [Fin.sum_univ_three]
    rw [hmul, hU]
    ring
  have hre :
      ((U.1).trace).re + ((U.1 * su3DiagSignMatrix.1).trace).re = 2 * (U.1 2 2).re := by
    rw [← Complex.add_re, htr]
    simp
  have h22 : (U.1 2 2).re ≤ 1 := by
    have h := su3_frobenius_feature_abs_le_one (2, 2, false) U
    change |(U.1 2 2).re| ≤ 1 at h
    exact (abs_le.mp h).2
  have hsum :
      su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix) =
        2 - 2 * (U.1 2 2).re / 3 := by
    unfold su3ClassCost
    change (1 - ((U.1).trace).re / 3) + (1 - ((U.1 * su3DiagSignMatrix.1).trace).re / 3) = _
    linarith [hre]
  rw [hsum]
  linarith

/-- Normalized one-link Gibbs conditional measure in the frustrated 3-vs-3 staple background
(`3` staples equal `1` and `3` equal `su3DiagSignMatrix`), valid for every `β ≥ 0`. -/
noncomputable def su3FrustratedOneLinkConditionalProb (β : ℝ) :
    ProbabilityMeasure SU3Matrix :=
  let μ : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let action : SU3Matrix → ℝ :=
    fun U => 3 * β * (su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix))
  ⟨μ.tilted (fun U => -action U), by
    refine MeasureTheory.isProbabilityMeasure_tilted ?_
    refine Integrable.of_bound ?_ (Real.exp (12 * |β|)) ?_
    · refine (Real.measurable_exp.comp ?_).aestronglyMeasurable
      exact (((su3_class_cost_measurable.add
        (su3_class_cost_measurable.comp (measurable_id.mul measurable_const))).const_mul
          (3 * β)).neg)
    · refine ae_of_all _ fun U => ?_
      have h1 := su3_class_cost_bounds U
      have h2 := su3_class_cost_bounds (U * su3DiagSignMatrix)
      have hle : -(3 * β * (su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix))) ≤ 12 * |β| := by
        have hbd : |3 * β * (su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix))| ≤ 12 * |β| := by
          rw [abs_mul, abs_mul]
          have hpos : |su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix)| ≤ 4 := by
            rw [abs_of_nonneg (by linarith [h1.1, h2.1])]
            linarith [h1.2, h2.2]
          calc
            |(3 : ℝ)| * |β| * |su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix)|
              ≤ 3 * |β| * 4 := by
                  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
                  exact mul_le_mul_of_nonneg_left hpos (by positivity)
            _ = 12 * |β| := by ring
        linarith [neg_abs_le (3 * β * (su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix)))]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hle⟩

/-- **First mathematical mismatch against uniform 1-link conditional Peierls suppression:**
Even for arbitrarily large `β ≥ 0`, the frustrated 3-vs-3 one-link conditional Gibbs law
assigns probability `≥ 1 / 2` to `{U | 2 / 3 ≤ su3ClassCost U}`. Thus exponential
weak-coupling Peierls suppression `exp(-c * β * ε)` cannot hold uniformly over all
exterior link conditionings in a naive 1-link Haar disintegration. -/
theorem su3_one_link_frustrated_conditional_prob_ge_half (β : ℝ) :
    (1 : ℝ) / 2 ≤
      (((su3FrustratedOneLinkConditionalProb β : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix)
          {U : SU3Matrix | (2 : ℝ) / 3 ≤ su3ClassCost U}).toReal := by
  let haar1 : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let cond : Measure SU3Matrix :=
    ((su3FrustratedOneLinkConditionalProb β : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  let S : SU3Matrix → ℝ :=
    fun U => -(3 * β * (su3ClassCost U + su3ClassCost (U * su3DiagSignMatrix)))
  have hS_inv : ∀ U : SU3Matrix, S (U * su3DiagSignMatrix) = S U := by
    intro U
    dsimp [S]
    rw [mul_assoc U su3DiagSignMatrix su3DiagSignMatrix, su3_diagSignMatrix_mul_self, mul_one,
      add_comm]
  haveI : Measure.IsMulRightInvariant haar1 :=
    compact_group_native_haar_right_invariant SU3Matrix
  have hT_meas : Measurable (fun U : SU3Matrix => U * su3DiagSignMatrix) :=
    measurable_id.mul measurable_const
  have hcond_eq : cond = haar1.tilted S := rfl
  have hcond_inv : Measure.map (fun U : SU3Matrix => U * su3DiagSignMatrix) cond = cond := by
    ext s hs
    rw [hcond_eq, Measure.map_apply hT_meas hs,
      Measure.tilted, MeasureTheory.withDensity_apply _ (hs.preimage hT_meas),
      MeasureTheory.withDensity_apply _ hs]
    have hcongr :
        ∫⁻ x in (fun U : SU3Matrix => U * su3DiagSignMatrix) ⁻¹' s,
          ENNReal.ofReal (Real.exp (S x) / ∫ y, Real.exp (S y) ∂haar1) ∂haar1 =
        ∫⁻ x in (fun U : SU3Matrix => U * su3DiagSignMatrix) ⁻¹' s,
          ENNReal.ofReal
            (Real.exp (S (x * su3DiagSignMatrix)) / ∫ y, Real.exp (S y) ∂haar1) ∂haar1 := by
      refine setLIntegral_congr_fun (hs.preimage hT_meas) ?_
      intro x _
      dsimp only
      rw [hS_inv x]
    rw [hcongr]
    have hmap :=
      MeasureTheory.setLIntegral_map (μ := haar1) (s := s)
        (f := fun y => ENNReal.ofReal (Real.exp (S y) / ∫ z, Real.exp (S z) ∂haar1))
        (g := fun U : SU3Matrix => U * su3DiagSignMatrix)
        hs
        (((Real.measurable_exp.comp
          (((su3_class_cost_measurable.add
            (su3_class_cost_measurable.comp hT_meas)).const_mul (3 * β)).neg)).div_const _).ennreal_ofReal)
        hT_meas
    rw [MeasureTheory.map_mul_right_eq_self haar1 su3DiagSignMatrix] at hmap
    exact hmap.symm
  let A : Set SU3Matrix := {U : SU3Matrix | (2 : ℝ) / 3 ≤ su3ClassCost U}
  have hA_meas : MeasurableSet A := measurableSet_Ici.preimage su3_class_cost_measurable
  have huniv : A ∪ (fun U : SU3Matrix => U * su3DiagSignMatrix) ⁻¹' A = Set.univ := by
    ext U
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true, A]
    by_contra hnone
    push_neg at hnone
    have hsum := su3_frustrated_pair_cost_sum_ge_four_thirds U
    linarith [hnone.1, hnone.2]
  have hpre_eq :
      cond ((fun U : SU3Matrix => U * su3DiagSignMatrix) ⁻¹' A) = cond A := by
    rw [← Measure.map_apply hT_meas hA_meas, hcond_inv]
  letI : IsProbabilityMeasure cond := by
    dsimp [cond]
    infer_instance
  have h1 : (1 : ENNReal) ≤ cond A + cond A := by
    calc
      (1 : ENNReal) = cond Set.univ := measure_univ.symm
      _ = cond (A ∪ (fun U : SU3Matrix => U * su3DiagSignMatrix) ⁻¹' A) := by rw [huniv]
      _ ≤ cond A + cond ((fun U : SU3Matrix => U * su3DiagSignMatrix) ⁻¹' A) :=
            measure_union_le _ _
      _ = cond A + cond A := by rw [hpre_eq]
  have htwo_real : (1 : ℝ) ≤ (cond A).toReal + (cond A).toReal := by
    have hne : cond A ≠ ⊤ := measure_ne_top cond A
    have h' := ENNReal.toReal_le_of_le_ofReal (by positivity : (0 : ℝ) ≤ (cond A).toReal + (cond A).toReal)
      (by simpa [ENNReal.ofReal_add, ENNReal.toReal_nonneg, hne] using h1)
    simpa using h'
  change (1 : ℝ) / 2 ≤ (cond A).toReal
  linarith

end NegativeControlsAndObstructions

end RequestProject.YangMills
