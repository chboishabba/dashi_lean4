import YangMills.LiteralSU3PeierlsNonPercolation

/-!
# Literal SU(3) Maximal-Tree Gauge-Fixed Finite-Cube Exponential-Chart Localization

## Source Attribution
- **External sources (classical lattice gauge fixing & Lie exponential chart):**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (maximal-tree / axial gauge fixing on a finite hypercube relating links to products of
    elementary plaquettes).
  - T. Bałaban, "Large Field Renormalization. I. The Basic Step of the R Operation",
    *Communications in Mathematical Physics* 122 (1989), 175–202,
    DOI `10.1007/BF01257412`
    (localization of gauge-fixed small-field cube links to a bounded Lie-algebra neighborhood).
  - B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
    2nd ed., Graduate Texts in Mathematics 222, Springer, 2015,
    DOI `10.1007/978-3-319-13467-3`
    (explicit `su(3)` exponential chart and logarithmic coordinate inverse).
- **DASHI formalization & exact scope boundary:**
  - Reuses the exact literal `SU3Matrix` carrier, `fourDimensionalGaugeTransform`,
    `four_dimensional_plaquette_gauge_covariant`, `four_dimensional_class_action_gauge_invariant`,
    `su3_class_cost_conj_invariant`, `su3ClassCostBall`, `su3FrobeniusSq`,
    `su3_frobenius_sq_sub_one_eq_six_class_cost`, `su3ExpChart`, `su3LogCoords`,
    `su3_expChart_su3LogCoords_eq`, `su3FiniteWilsonProbability`, and
    `su3_even_L_box_small_field_dominance` (`4709246a3dfa88b7a607af54ffcf1473caf83826`).
  - **What is proved here (constructive, finite-cube on all even 4D tori `L = 2 * M` with
    `R + 1 ≤ L`):**
    1. Canonical spanning-tree axial gauge `su3CubeTreeGauge` on any rooted `(R + 1) ^ 4` torus
       cube `su3CubeSite x₀ c`, fixing all tree links in the cube to `(1 : SU3Matrix)` and
       preserving measurability and the Wilson action `fourDimensionalClassAction`.
    2. Frobenius-norm telescoping estimate (`su3_cube_tree_gauge_link_cost_le`): whenever every
       plaquette in `su3CubePlaquetteSet L x₀ R` has cost `< ε`, every internal cube link of the
       gauge-transformed configuration satisfies `su3ClassCost (U x μ) ≤ 9 * (R : ℝ) ^ 2 * ε`.
    3. At `ε = 1 / (60 * (R + 1 : ℝ) ^ 2)`, every small-field cube configuration gauge-transforms
       into `su3ClassCostBall (1 / 6)` on all internal cube links, hence each cube link lies in the
       8D exponential chart image `su3ExpChart (su3LogCoords (U x μ)) = U x μ` with bounded
       coordinates `|su3LogCoords (U x μ) k| ≤ 2`.
    4. Combining with `su3_even_L_box_small_field_dominance` gives an explicit threshold
       `su3CubeLocalizationBeta R δ` above which this chart-localized cube event has Wilson Gibbs
       probability at least `1 - δ`, uniformly in all even `L` with `R + 1 ≤ L`.
  - **What is NOT claimed:** odd-`L` bounds, `β → ∞` / continuum RG limits, `β`-uniform
    small-field renormalization group steps, physical-time `C₀`/generator, continuum mass gap,
    `D1`/`E1`/`D2`/`N1`, or Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

section CubeGeometryAndGauge

/-- Lattice site of a finite 4D cube anchored at `x₀` with non-negative `ℕ` offsets `c`. -/
def su3CubeSite {L : ℕ} (x₀ : FourDimensionalTorusSite L) (c : Fin 4 → ℕ) :
    FourDimensionalTorusSite L :=
  fun α => x₀ α + (c α : ZMod L)

/-- Canonical 4-tuple of `ℕ` coordinates `(i₀, i₁, i₂, i₃)`. -/
def cube4 (i₀ i₁ i₂ i₃ : ℕ) : Fin 4 → ℕ :=
  fun α => if α = 0 then i₀ else if α = 1 then i₁ else if α = 2 then i₂ else i₃

/-- Predicate that `(x, μ)` is an internal edge of the `[0..R]^4` cube rooted at `x₀`. -/
def IsCubeLink {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) : Prop :=
  ∃ c : Fin 4 → Fin (R + 1), (c μ).val < R ∧ su3CubeSite x₀ (fun α => (c α).val) = x

/-- Predicate that `(x, μ)` lies on the canonical spanning tree of the `[0..R]^4` cube
rooted at `x₀` (path ordering `0 → 1 → 2 → 3`). -/
def IsCubeTreeEdge {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) : Prop :=
  ∃ i₀ i₁ i₂ i₃ : ℕ, i₀ ≤ R ∧ i₁ ≤ R ∧ i₂ ≤ R ∧ i₃ ≤ R ∧
    ((μ = 0 ∧ i₀ < R ∧ i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 0) ∨
     (μ = 1 ∧ i₁ < R ∧ i₂ = 0 ∧ i₃ = 0) ∨
     (μ = 2 ∧ i₂ < R ∧ i₃ = 0) ∨
     (μ = 3 ∧ i₃ < R)) ∧
    su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃) = x

/-- Finite set of all plaquettes `(x, μ, ν)` (`μ < ν`) contained in the `[0..R]^4` cube at `x₀`. -/
noncomputable def su3CubePlaquetteSet
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4) := by
  classical
  exact (fourDimensionalPlaquetteSet L).filter (fun p =>
    ∃ c : Fin 4 → Fin (R + 1),
      (c p.2.1).val < R ∧ (c p.2.2).val < R ∧ su3CubeSite x₀ (fun α => (c α).val) = p.1)

theorem su3CubePlaquetteSet_subset
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    su3CubePlaquetteSet L x₀ R ⊆ fourDimensionalPlaquetteSet L := by
  classical
  exact Finset.filter_subset _ _

theorem su3CubePlaquetteSet_card_le
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    (su3CubePlaquetteSet L x₀ R).card ≤ 6 * (R + 1) ^ 4 := by
  classical
  let D := {d : Fin 4 × Fin 4 // d.1 < d.2}
  have hD : Fintype.card D = 6 := by decide
  let dom : Finset ((Fin 4 → Fin (R + 1)) × D) := Finset.univ
  have hsub :
      su3CubePlaquetteSet L x₀ R ⊆
        dom.image (fun z => (su3CubeSite x₀ (fun α => (z.1 α).val), z.2.1)) := by
    intro p hp
    have hp1 : p ∈ fourDimensionalPlaquetteSet L := su3CubePlaquetteSet_subset L x₀ R hp
    have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp1).2
    have hcube := (Finset.mem_filter.mp hp).2
    rcases hcube with ⟨c, _, _, hc⟩
    refine Finset.mem_image.mpr ⟨(c, ⟨p.2, hlt⟩), Finset.mem_univ _, ?_⟩
    exact Prod.ext hc rfl
  calc
    (su3CubePlaquetteSet L x₀ R).card
      ≤ (dom.image (fun z => (su3CubeSite x₀ (fun α => (z.1 α).val), z.2.1))).card :=
          Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = Fintype.card ((Fin 4 → Fin (R + 1)) × D) := by simp [dom]
    _ = (R + 1) ^ 4 * 6 := by simp [Fintype.card_prod, Fintype.card_fin, hD]
    _ = 6 * (R + 1) ^ 4 := by ring

private lemma su3CubeSite_inj {L R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {c c' : Fin 4 → Fin (R + 1)}
    (h : su3CubeSite x₀ (fun α => (c α).val) = su3CubeSite x₀ (fun α => (c' α).val)) :
    c = c' := by
  funext α
  have hα : x₀ α + ((c α).val : ZMod L) = x₀ α + ((c' α).val : ZMod L) := congrFun h α
  have hcast : ((c α).val : ZMod L) = ((c' α).val : ZMod L) := add_left_cancel hα
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by have := (c α).isLt; omega),
    ZMod.val_natCast_of_lt (by have := (c' α).isLt; omega)] at hv
  exact Fin.ext hv

private lemma fourDimensionalShift_cube4
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (i₀ i₁ i₂ i₃ : ℕ) (μ : Fin 4) :
    fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) μ =
      su3CubeSite x₀ (Function.update (cube4 i₀ i₁ i₂ i₃) μ (cube4 i₀ i₁ i₂ i₃ μ + 1)) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp [fourDimensionalShift, su3CubeSite, Nat.cast_add, add_assoc]
  · simp [fourDimensionalShift, su3CubeSite, hα]

private def su3TreeSeg {L : ℕ} (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    ℕ → FourDimensionalGroupLinks SU3Matrix L → SU3Matrix
  | 0, _ => 1
  | k + 1, links =>
      su3TreeSeg x μ k links * links (fun α => x α + (if α = μ then (k : ZMod L) else 0)) μ

private lemma su3TreeSeg_measurable
    (L : ℕ) (x : FourDimensionalTorusSite L) (μ : Fin 4) (k : ℕ) :
    Measurable (su3TreeSeg x μ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    change Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      su3TreeSeg x μ k links * links (fun α => x α + (if α = μ then (k : ZMod L) else 0)) μ)
    exact ih.mul ((measurable_pi_apply μ).comp (measurable_pi_apply _))

private def su3TreeSite1 {L : ℕ} (x₀ : FourDimensionalTorusSite L) (i₀ : ℕ) :
    FourDimensionalTorusSite L :=
  fun α => if α = 0 then x₀ 0 + (i₀ : ZMod L) else x₀ α

private def su3TreeSite2 {L : ℕ} (x₀ : FourDimensionalTorusSite L) (i₀ i₁ : ℕ) :
    FourDimensionalTorusSite L :=
  fun α => if α = 0 then x₀ 0 + (i₀ : ZMod L)
    else if α = 1 then x₀ 1 + (i₁ : ZMod L) else x₀ α

private def su3TreeSite3 {L : ℕ} (x₀ : FourDimensionalTorusSite L) (i₀ i₁ i₂ : ℕ) :
    FourDimensionalTorusSite L :=
  fun α => if α = 0 then x₀ 0 + (i₀ : ZMod L)
    else if α = 1 then x₀ 1 + (i₁ : ZMod L)
    else if α = 2 then x₀ 2 + (i₂ : ZMod L) else x₀ α

/-- Ordered 4D tree holonomy from `x₀` to `su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)` along
axes `0 → 1 → 2 → 3`. -/
def su3TreeHolonomy {L : ℕ} (x₀ : FourDimensionalTorusSite L)
    (i₀ i₁ i₂ i₃ : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L) : SU3Matrix :=
  ((su3TreeSeg x₀ 0 i₀ links * su3TreeSeg (su3TreeSite1 x₀ i₀) 1 i₁ links) *
    su3TreeSeg (su3TreeSite2 x₀ i₀ i₁) 2 i₂ links) *
    su3TreeSeg (su3TreeSite3 x₀ i₀ i₁ i₂) 3 i₃ links

private lemma su3TreeHolonomy_measurable
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (i₀ i₁ i₂ i₃ : ℕ) :
    Measurable (su3TreeHolonomy x₀ i₀ i₁ i₂ i₃) :=
  (((su3TreeSeg_measurable L x₀ 0 i₀).mul
    (su3TreeSeg_measurable L (su3TreeSite1 x₀ i₀) 1 i₁)).mul
    (su3TreeSeg_measurable L (su3TreeSite2 x₀ i₀ i₁) 2 i₂)).mul
    (su3TreeSeg_measurable L (su3TreeSite3 x₀ i₀ i₁ i₂) 3 i₃)

/-- Canonical maximal-tree axial gauge transformation on `[0..R]^4` rooted at `x₀`
(extended by `1` outside the cube). -/
noncomputable def su3CubeTreeGauge
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) : FourDimensionalGroupGauge SU3Matrix L :=
  fun x => by
    classical
    exact if h : ∃ c : Fin 4 → Fin (R + 1), su3CubeSite x₀ (fun α => (c α).val) = x then
      let c := Classical.choose h
      su3TreeHolonomy x₀ (c 0).val (c 1).val (c 2).val (c 3).val links
    else 1

private lemma su3CubeTreeGauge_eval_measurable
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) (x : FourDimensionalTorusSite L) :
    Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      su3CubeTreeGauge x₀ R links x) := by
  classical
  by_cases h : ∃ c : Fin 4 → Fin (R + 1), su3CubeSite x₀ (fun α => (c α).val) = x
  · have heq :
        (fun links : FourDimensionalGroupLinks SU3Matrix L => su3CubeTreeGauge x₀ R links x) =
          su3TreeHolonomy x₀ ((Classical.choose h) 0).val ((Classical.choose h) 1).val
            ((Classical.choose h) 2).val ((Classical.choose h) 3).val := by
      funext links
      simp [su3CubeTreeGauge, h]
    rw [heq]
    exact su3TreeHolonomy_measurable L x₀ _ _ _ _
  · have heq :
        (fun links : FourDimensionalGroupLinks SU3Matrix L => su3CubeTreeGauge x₀ R links x) =
          fun _ => 1 := by
      funext links
      simp [su3CubeTreeGauge, h]
    rw [heq]
    exact measurable_const

private lemma su3CubeTreeGauge_link_measurable
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ) := by
  unfold fourDimensionalGaugeTransform
  exact ((su3CubeTreeGauge_eval_measurable L x₀ R x).mul
    ((measurable_pi_apply μ).comp (measurable_pi_apply x))).mul
    (su3CubeTreeGauge_eval_measurable L x₀ R (fourDimensionalShift x μ)).inv

/-- Public measurability of the canonical maximal-tree gauge-transformed link configuration map. -/
theorem su3_cube_tree_gauge_transform_measurable
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links) :=
  measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ =>
    su3CubeTreeGauge_link_measurable L x₀ R x μ

private lemma su3CubeTreeGauge_at_cube4
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    {i₀ i₁ i₂ i₃ : ℕ} (h0 : i₀ ≤ R) (h1 : i₁ ≤ R) (h2 : i₂ ≤ R) (h3 : i₃ ≤ R) :
    su3CubeTreeGauge x₀ R links (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) =
      su3TreeHolonomy x₀ i₀ i₁ i₂ i₃ links := by
  classical
  let c : Fin 4 → Fin (R + 1) :=
    fun α => if α = 0 then ⟨i₀, by omega⟩ else if α = 1 then ⟨i₁, by omega⟩
      else if α = 2 then ⟨i₂, by omega⟩ else ⟨i₃, by omega⟩
  have hc : su3CubeSite x₀ (fun α => (c α).val) = su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃) := by
    ext α; fin_cases α <;> rfl
  have hex : ∃ c' : Fin 4 → Fin (R + 1),
      su3CubeSite x₀ (fun α => (c' α).val) = su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃) := ⟨c, hc⟩
  have hcho : Classical.choose hex = c := su3CubeSite_inj hRL x₀ ((Classical.choose_spec hex).trans hc.symm)
  simp only [su3CubeTreeGauge, dif_pos hex, hcho]
  rfl

/-- Public root normalization of the canonical maximal-tree gauge: at the anchor `x₀`,
`su3CubeTreeGauge x₀ R links x₀ = 1`. -/
theorem su3_cube_tree_gauge_at_root
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3CubeTreeGauge x₀ R links x₀ = 1 := by
  have hsite : su3CubeSite x₀ (cube4 0 0 0 0) = x₀ := by
    ext α; fin_cases α <;> simp [su3CubeSite, cube4]
  have h := su3CubeTreeGauge_at_cube4 hRL x₀ links (Nat.zero_le R)
    (Nat.zero_le R) (Nat.zero_le R) (Nat.zero_le R)
  rw [hsite] at h
  rw [h]
  simp [su3TreeHolonomy, su3TreeSeg]

private lemma su3TreeHolonomy_step0
    {L : ℕ} (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) (i₀ : ℕ) :
    su3TreeHolonomy x₀ (i₀ + 1) 0 0 0 links =
      su3TreeHolonomy x₀ i₀ 0 0 0 links * links (su3CubeSite x₀ (cube4 i₀ 0 0 0)) 0 := by
  have hsite : (fun α => x₀ α + (if α = 0 then (i₀ : ZMod L) else 0)) =
      su3CubeSite x₀ (cube4 i₀ 0 0 0) := by
    ext α; fin_cases α <;> simp [su3CubeSite, cube4]
  simp [su3TreeHolonomy, su3TreeSeg, hsite]

private lemma su3TreeHolonomy_step1
    {L : ℕ} (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) (i₀ i₁ : ℕ) :
    su3TreeHolonomy x₀ i₀ (i₁ + 1) 0 0 links =
      su3TreeHolonomy x₀ i₀ i₁ 0 0 links * links (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 1 := by
  have hsite : (fun α => su3TreeSite1 x₀ i₀ α + (if α = 1 then (i₁ : ZMod L) else 0)) =
      su3CubeSite x₀ (cube4 i₀ i₁ 0 0) := by
    ext α; fin_cases α <;> simp [su3TreeSite1, su3CubeSite, cube4]
  simp [su3TreeHolonomy, su3TreeSeg, hsite, mul_assoc]

private lemma su3TreeHolonomy_step2
    {L : ℕ} (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) (i₀ i₁ i₂ : ℕ) :
    su3TreeHolonomy x₀ i₀ i₁ (i₂ + 1) 0 links =
      su3TreeHolonomy x₀ i₀ i₁ i₂ 0 links * links (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 2 := by
  have hsite : (fun α => su3TreeSite2 x₀ i₀ i₁ α + (if α = 2 then (i₂ : ZMod L) else 0)) =
      su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0) := by
    ext α; fin_cases α <;> simp [su3TreeSite2, su3CubeSite, cube4]
  simp [su3TreeHolonomy, su3TreeSeg, hsite, mul_assoc]

private lemma su3TreeHolonomy_step3
    {L : ℕ} (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) (i₀ i₁ i₂ i₃ : ℕ) :
    su3TreeHolonomy x₀ i₀ i₁ i₂ (i₃ + 1) links =
      su3TreeHolonomy x₀ i₀ i₁ i₂ i₃ links * links (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 3 := by
  have hsite : (fun α => su3TreeSite3 x₀ i₀ i₁ i₂ α + (if α = 3 then (i₃ : ZMod L) else 0)) =
      su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃) := by
    ext α; fin_cases α <;> simp [su3TreeSite3, su3CubeSite, cube4]
  simp [su3TreeHolonomy, su3TreeSeg, hsite, mul_assoc]

private theorem su3CubeTreeGauge_fixed_0
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) {i₀ : ℕ} (hi₀ : i₀ < R) :
    fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
      (su3CubeSite x₀ (cube4 i₀ 0 0 0)) 0 = 1 := by
  have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ 0 0 0)) 0 =
      su3CubeSite x₀ (cube4 (i₀ + 1) 0 0 0) := by
    rw [fourDimensionalShift_cube4]
    congr 1; ext α; fin_cases α <;> simp [cube4]
  dsimp [fourDimensionalGaugeTransform]
  rw [hsh, su3CubeTreeGauge_at_cube4 hRL x₀ links (by omega) (by omega) (by omega) (by omega),
    su3CubeTreeGauge_at_cube4 hRL x₀ links (by omega) (by omega) (by omega) (by omega),
    su3TreeHolonomy_step0]
  group

private theorem su3CubeTreeGauge_fixed_1
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) {i₀ i₁ : ℕ} (hi₀ : i₀ ≤ R) (hi₁ : i₁ < R) :
    fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
      (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 1 = 1 := by
  have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 1 =
      su3CubeSite x₀ (cube4 i₀ (i₁ + 1) 0 0) := by
    rw [fourDimensionalShift_cube4]
    congr 1; ext α; fin_cases α <;> simp [cube4]
  dsimp [fourDimensionalGaugeTransform]
  rw [hsh, su3CubeTreeGauge_at_cube4 hRL x₀ links hi₀ (by omega) (by omega) (by omega),
    su3CubeTreeGauge_at_cube4 hRL x₀ links hi₀ (by omega) (by omega) (by omega),
    su3TreeHolonomy_step1]
  group

private theorem su3CubeTreeGauge_fixed_2
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    {i₀ i₁ i₂ : ℕ} (hi₀ : i₀ ≤ R) (hi₁ : i₁ ≤ R) (hi₂ : i₂ < R) :
    fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
      (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 2 = 1 := by
  have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 2 =
      su3CubeSite x₀ (cube4 i₀ i₁ (i₂ + 1) 0) := by
    rw [fourDimensionalShift_cube4]
    congr 1; ext α; fin_cases α <;> simp [cube4]
  dsimp [fourDimensionalGaugeTransform]
  rw [hsh, su3CubeTreeGauge_at_cube4 hRL x₀ links hi₀ hi₁ (by omega) (by omega),
    su3CubeTreeGauge_at_cube4 hRL x₀ links hi₀ hi₁ (by omega) (by omega),
    su3TreeHolonomy_step2]
  group

private theorem su3CubeTreeGauge_fixed_3
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    {i₀ i₁ i₂ i₃ : ℕ} (hi₀ : i₀ ≤ R) (hi₁ : i₁ ≤ R) (hi₂ : i₂ ≤ R) (hi₃ : i₃ < R) :
    fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
      (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 3 = 1 := by
  have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 3 =
      su3CubeSite x₀ (cube4 i₀ i₁ i₂ (i₃ + 1)) := by
    rw [fourDimensionalShift_cube4]
    congr 1; ext α; fin_cases α <;> simp [cube4]
  dsimp [fourDimensionalGaugeTransform]
  rw [hsh, su3CubeTreeGauge_at_cube4 hRL x₀ links hi₀ hi₁ hi₂ (by omega),
    su3CubeTreeGauge_at_cube4 hRL x₀ links hi₀ hi₁ hi₂ (by omega),
    su3TreeHolonomy_step3]
  group

theorem su3_cube_tree_gauge_fixes_tree
    {L R : ℕ} (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    {x : FourDimensionalTorusSite L} {μ : Fin 4}
    (htree : IsCubeTreeEdge x₀ R x μ) :
    fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ = 1 := by
  rcases htree with ⟨i₀, i₁, i₂, i₃, h0, h1, h2, h3, hbr, rfl⟩
  rcases hbr with ⟨rfl, hi, rfl, rfl, rfl⟩ | ⟨rfl, hi, rfl, rfl⟩ | ⟨rfl, hi, rfl⟩ | ⟨rfl, hi⟩
  · exact su3CubeTreeGauge_fixed_0 hRL x₀ links hi
  · exact su3CubeTreeGauge_fixed_1 hRL x₀ links h0 hi
  · exact su3CubeTreeGauge_fixed_2 hRL x₀ links h0 h1 hi
  · exact su3CubeTreeGauge_fixed_3 hRL x₀ links h0 h1 h2 hi

end CubeGeometryAndGauge

section FrobeniusTelescoping

private noncomputable def su3FrobNorm (M : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  Real.sqrt (su3FrobeniusSq M)

private lemma su3_frob_sq_nonneg (M : Matrix (Fin 3) (Fin 3) ℂ) :
    0 ≤ su3FrobeniusSq M := by
  unfold su3FrobeniusSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma su3_frob_sq_eq_sum18 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq M =
      ∑ z : Fin 3 × Fin 3 × Bool,
        (if z.2.2 then (M z.1 z.2.1).re else (M z.1 z.2.1).im) ^ 2 := by
  unfold su3FrobeniusSq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp

private lemma su3_frob_norm_add_le (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobNorm (A + B) ≤ su3FrobNorm A + su3FrobNorm B := by
  unfold su3FrobNorm
  let c : Matrix (Fin 3) (Fin 3) ℂ → (Fin 3 × Fin 3 × Bool) → ℝ :=
    fun M z => if z.2.2 then (M z.1 z.2.1).re else (M z.1 z.2.1).im
  have hc_add : ∀ z, c (A + B) z = c A z + c B z := by
    intro z
    rcases z with ⟨i, j, b⟩
    cases b <;> simp [c]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3 × Bool))
    (c A) (c B)
  have hFA : su3FrobeniusSq A = ∑ z, c A z ^ 2 := su3_frob_sq_eq_sum18 A
  have hFB : su3FrobeniusSq B = ∑ z, c B z ^ 2 := su3_frob_sq_eq_sum18 B
  have hFAB : su3FrobeniusSq (A + B) = ∑ z, (c A z + c B z) ^ 2 := by
    rw [su3_frob_sq_eq_sum18]
    refine Finset.sum_congr rfl fun z _ => ?_
    change c (A + B) z ^ 2 = (c A z + c B z) ^ 2
    rw [hc_add z]
  have hinner_sq :
      (∑ z : Fin 3 × Fin 3 × Bool, c A z * c B z) ^ 2 ≤
        (Real.sqrt (su3FrobeniusSq A) * Real.sqrt (su3FrobeniusSq B)) ^ 2 := by
    calc
      (∑ z : Fin 3 × Fin 3 × Bool, c A z * c B z) ^ 2
        ≤ (∑ z, c A z ^ 2) * (∑ z, c B z ^ 2) := hcs
      _ = su3FrobeniusSq A * su3FrobeniusSq B := by rw [← hFA, ← hFB]
      _ = (Real.sqrt (su3FrobeniusSq A) * Real.sqrt (su3FrobeniusSq B)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (su3_frob_sq_nonneg A), Real.sq_sqrt (su3_frob_sq_nonneg B)]
  have hinner :
      ∑ z : Fin 3 × Fin 3 × Bool, c A z * c B z ≤
        Real.sqrt (su3FrobeniusSq A) * Real.sqrt (su3FrobeniusSq B) := by
    have hnn : 0 ≤ Real.sqrt (su3FrobeniusSq A) * Real.sqrt (su3FrobeniusSq B) := by positivity
    nlinarith [sq_nonneg (Real.sqrt (su3FrobeniusSq A) * Real.sqrt (su3FrobeniusSq B) -
      ∑ z : Fin 3 × Fin 3 × Bool, c A z * c B z)]
  have hsq :
      su3FrobeniusSq (A + B) ≤
        (Real.sqrt (su3FrobeniusSq A) + Real.sqrt (su3FrobeniusSq B)) ^ 2 := by
    have hexpand :
        ∑ z : Fin 3 × Fin 3 × Bool, (c A z + c B z) ^ 2 =
          (∑ z, c A z ^ 2) + 2 * (∑ z, c A z * c B z) + (∑ z, c B z ^ 2) := by
      simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hFAB, hexpand, ← hFA, ← hFB, add_sq,
      Real.sq_sqrt (su3_frob_sq_nonneg A), Real.sq_sqrt (su3_frob_sq_nonneg B)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma su3_frob_sq_eq_trace (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq M = ((Matrix.conjTranspose M * M).trace).re := by
  unfold su3FrobeniusSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma su3_frob_sq_mul_unitary_right (M : Matrix (Fin 3) (Fin 3) ℂ) (U : SU3Matrix) :
    su3FrobeniusSq (M * U.1) = su3FrobeniusSq M := by
  rw [su3_frob_sq_eq_trace, su3_frob_sq_eq_trace]
  have hunit : U.1 * Matrix.conjTranspose U.1 = 1 := (Matrix.mem_unitaryGroup_iff).mp U.prop.1
  rw [Matrix.conjTranspose_mul,
    Matrix.trace_mul_cycle (Matrix.conjTranspose U.1) (Matrix.conjTranspose M) (M * U.1),
    Matrix.mul_assoc M U.1 (Matrix.conjTranspose U.1), hunit, Matrix.mul_one,
    Matrix.trace_mul_comm M (Matrix.conjTranspose M)]

private lemma su3_frob_norm_mul_sub_one_le (A B : SU3Matrix) :
    su3FrobNorm ((A * B).1 - 1) ≤ su3FrobNorm (A.1 - 1) + su3FrobNorm (B.1 - 1) := by
  have hdecomp : (A * B).1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1) := by
    change A.1 * B.1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1)
    rw [sub_mul, Matrix.one_mul]
    ext i j
    simp
  have hnorm_right : su3FrobNorm ((A.1 - 1) * B.1) = su3FrobNorm (A.1 - 1) := by
    unfold su3FrobNorm
    rw [su3_frob_sq_mul_unitary_right]
  rw [hdecomp]
  exact (su3_frob_norm_add_le _ _).trans (by rw [hnorm_right])

private lemma su3_cost_inv_self (U : SU3Matrix) :
    su3ClassCost U⁻¹ = su3ClassCost U := by
  unfold su3ClassCost
  have hinv : (U⁻¹).1 = Matrix.conjTranspose U.1 := rfl
  rw [hinv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private lemma plaquette_step_eq_of_transverse_one
    {L : ℕ} (U : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (h1 : U x ν = 1) (h2 : U (fourDimensionalShift x μ) ν = 1) :
    U (fourDimensionalShift x ν) μ = (fourDimensionalPlaquette U x μ ν)⁻¹ * U x μ := by
  dsimp [fourDimensionalPlaquette]
  rw [h1, h2]
  group

private lemma cube_plaquette_frob_le
    {L R : ℕ} [NeZero L] (_hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) {ε : ℝ} (_hε : 0 ≤ ε)
    (hsmall : ∀ p ∈ su3CubePlaquetteSet L x₀ R,
      su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) < ε)
    (i₀ i₁ i₂ i₃ : ℕ) (h0 : i₀ ≤ R) (h1 : i₁ ≤ R) (h2 : i₂ ≤ R) (h3 : i₃ ≤ R)
    {μ ν : Fin 4} (hμν : μ < ν)
    (hμ_lt : cube4 i₀ i₁ i₂ i₃ μ < R) (hν_lt : cube4 i₀ i₁ i₂ i₃ ν < R) :
    su3FrobNorm
        (((fourDimensionalPlaquette (fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links)
          (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) μ ν)⁻¹).1 - 1) ≤
      Real.sqrt (6 * ε) := by
  classical
  let c : Fin 4 → Fin (R + 1) := fun α =>
    if α = 0 then ⟨i₀, by omega⟩ else if α = 1 then ⟨i₁, by omega⟩
    else if α = 2 then ⟨i₂, by omega⟩ else ⟨i₃, by omega⟩
  have hsite : su3CubeSite x₀ (fun α => (c α).val) = su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃) := by
    ext α; fin_cases α <;> rfl
  have hcμ : (c μ).val < R := by
    have : (c μ).val = cube4 i₀ i₁ i₂ i₃ μ := by fin_cases μ <;> rfl
    linarith
  have hcν : (c ν).val < R := by
    have : (c ν).val = cube4 i₀ i₁ i₂ i₃ ν := by fin_cases ν <;> rfl
    linarith
  have hp_mem :
      (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃), μ, ν) ∈ su3CubePlaquetteSet L x₀ R := by
    rw [su3CubePlaquetteSet, Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμν⟩, c, hcμ, hcν, hsite⟩
  have hcost_links := hsmall _ hp_mem
  have hcost_U :
      su3ClassCost
          ((fourDimensionalPlaquette (fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links)
            (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) μ ν)⁻¹) < ε := by
    rw [su3_cost_inv_self, four_dimensional_plaquette_gauge_covariant, su3_class_cost_conj_invariant]
    exact hcost_links
  unfold su3FrobNorm
  rw [su3_frobenius_sq_sub_one_eq_six_class_cost]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma su3_cube_tree_gauge_link_frob_le
    {L R : ℕ} [NeZero L] (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ p ∈ su3CubePlaquetteSet L x₀ R,
      su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) < ε) :
    (∀ i₀ i₁ i₂ i₃ : ℕ, i₀ ≤ R → i₁ ≤ R → i₂ < R → i₃ ≤ R →
      su3FrobNorm ((fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
        (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 2).1 - 1) ≤ (i₃ : ℝ) * Real.sqrt (6 * ε)) ∧
    (∀ i₀ i₁ i₂ i₃ : ℕ, i₀ ≤ R → i₁ < R → i₂ ≤ R → i₃ ≤ R →
      su3FrobNorm ((fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
        (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 1).1 - 1) ≤
          ((i₂ : ℝ) + (i₃ : ℝ)) * Real.sqrt (6 * ε)) ∧
    (∀ i₀ i₁ i₂ i₃ : ℕ, i₀ < R → i₁ ≤ R → i₂ ≤ R → i₃ ≤ R →
      su3FrobNorm ((fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
        (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 0).1 - 1) ≤
          ((i₁ : ℝ) + (i₂ : ℝ) + (i₃ : ℝ)) * Real.sqrt (6 * ε)) := by
  let U := fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
  let sε := Real.sqrt (6 * ε)
  have h2 : ∀ i₀ i₁ i₂ i₃ : ℕ, i₀ ≤ R → i₁ ≤ R → i₂ < R → i₃ ≤ R →
      su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 2).1 - 1) ≤ (i₃ : ℝ) * sε := by
    intro i₀ i₁ i₂ i₃ h0 h1 h2 h3
    induction i₃ with
    | zero =>
      dsimp [U]
      rw [su3CubeTreeGauge_fixed_2 hRL x₀ links h0 h1 h2]
      dsimp only [su3FrobNorm]
      rw [su3_frobenius_sq_sub_one_eq_six_class_cost, su3_class_cost_one]
      simp
    | succ i₃ ih =>
      have hsh2 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 2 =
          su3CubeSite x₀ (cube4 i₀ i₁ (i₂ + 1) i₃) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hsh3 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 3 =
          su3CubeSite x₀ (cube4 i₀ i₁ i₂ (i₃ + 1)) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hstep := plaquette_step_eq_of_transverse_one U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 2 3
        (su3CubeTreeGauge_fixed_3 hRL x₀ links h0 h1 h2.le (by omega))
        (by rw [hsh2]; exact su3CubeTreeGauge_fixed_3 hRL x₀ links h0 h1 (by omega) (by omega))
      rw [hsh3] at hstep
      have hfrob :
          su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ (i₃ + 1))) 2).1 - 1) ≤
            su3FrobNorm (((fourDimensionalPlaquette U
              (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 2 3)⁻¹).1 - 1) +
            su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 2).1 - 1) := by
        rw [hstep]
        exact su3_frob_norm_mul_sub_one_le _ _
      have hP := cube_plaquette_frob_le hRL x₀ links hε hsmall i₀ i₁ i₂ i₃ h0 h1 h2.le (by omega)
        (by decide : (2 : Fin 4) < 3) (by simpa [cube4] using h2) (by simp [cube4]; omega)
      have hih := ih (by omega)
      push_cast
      linarith
  have h1_base : ∀ i₀ i₁ i₂ : ℕ, i₀ ≤ R → i₁ < R → i₂ ≤ R →
      su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 1).1 - 1) ≤ (i₂ : ℝ) * sε := by
    intro i₀ i₁ i₂ h0 h1 h2
    induction i₂ with
    | zero =>
      dsimp [U]
      rw [su3CubeTreeGauge_fixed_1 hRL x₀ links h0 h1]
      dsimp only [su3FrobNorm]
      rw [su3_frobenius_sq_sub_one_eq_six_class_cost, su3_class_cost_one]
      simp
    | succ i₂ ih =>
      have hsh1 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 1 =
          su3CubeSite x₀ (cube4 i₀ (i₁ + 1) i₂ 0) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hsh2 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 2 =
          su3CubeSite x₀ (cube4 i₀ i₁ (i₂ + 1) 0) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hstep := plaquette_step_eq_of_transverse_one U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 1 2
        (su3CubeTreeGauge_fixed_2 hRL x₀ links h0 h1.le (by omega))
        (by rw [hsh1]; exact su3CubeTreeGauge_fixed_2 hRL x₀ links h0 (by omega) (by omega))
      rw [hsh2] at hstep
      have hfrob :
          su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ (i₂ + 1) 0)) 1).1 - 1) ≤
            su3FrobNorm (((fourDimensionalPlaquette U
              (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 1 2)⁻¹).1 - 1) +
            su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 1).1 - 1) := by
        rw [hstep]
        exact su3_frob_norm_mul_sub_one_le _ _
      have hP := cube_plaquette_frob_le hRL x₀ links hε hsmall i₀ i₁ i₂ 0 h0 h1.le (by omega)
        (Nat.zero_le R) (by decide : (1 : Fin 4) < 2)
        (by simpa [cube4] using h1) (by simp [cube4]; omega)
      have hih := ih (by omega)
      push_cast
      linarith
  have h1 : ∀ i₀ i₁ i₂ i₃ : ℕ, i₀ ≤ R → i₁ < R → i₂ ≤ R → i₃ ≤ R →
      su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 1).1 - 1) ≤
        ((i₂ : ℝ) + (i₃ : ℝ)) * sε := by
    intro i₀ i₁ i₂ i₃ h0 h1 h2 h3
    induction i₃ with
    | zero => simpa using h1_base i₀ i₁ i₂ h0 h1 h2
    | succ i₃ ih =>
      have hsh1 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 1 =
          su3CubeSite x₀ (cube4 i₀ (i₁ + 1) i₂ i₃) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hsh3 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 3 =
          su3CubeSite x₀ (cube4 i₀ i₁ i₂ (i₃ + 1)) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hstep := plaquette_step_eq_of_transverse_one U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 1 3
        (su3CubeTreeGauge_fixed_3 hRL x₀ links h0 h1.le h2 (by omega))
        (by rw [hsh1]; exact su3CubeTreeGauge_fixed_3 hRL x₀ links h0 (by omega) h2 (by omega))
      rw [hsh3] at hstep
      have hfrob :
          su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ (i₃ + 1))) 1).1 - 1) ≤
            su3FrobNorm (((fourDimensionalPlaquette U
              (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 1 3)⁻¹).1 - 1) +
            su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 1).1 - 1) := by
        rw [hstep]
        exact su3_frob_norm_mul_sub_one_le _ _
      have hP := cube_plaquette_frob_le hRL x₀ links hε hsmall i₀ i₁ i₂ i₃ h0 h1.le h2 (by omega)
        (by decide : (1 : Fin 4) < 3) (by simpa [cube4] using h1) (by simp [cube4]; omega)
      have hih := ih (by omega)
      push_cast
      linarith
  have h0_seg1 : ∀ i₀ i₁ : ℕ, i₀ < R → i₁ ≤ R →
      su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 0).1 - 1) ≤ (i₁ : ℝ) * sε := by
    intro i₀ i₁ h0 h1
    induction i₁ with
    | zero =>
      dsimp [U]
      rw [su3CubeTreeGauge_fixed_0 hRL x₀ links h0]
      dsimp only [su3FrobNorm]
      rw [su3_frobenius_sq_sub_one_eq_six_class_cost, su3_class_cost_one]
      simp
    | succ i₁ ih =>
      have hsh0 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 0 =
          su3CubeSite x₀ (cube4 (i₀ + 1) i₁ 0 0) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hsh1 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 1 =
          su3CubeSite x₀ (cube4 i₀ (i₁ + 1) 0 0) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hstep := plaquette_step_eq_of_transverse_one U (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 0 1
        (su3CubeTreeGauge_fixed_1 hRL x₀ links h0.le (by omega))
        (by rw [hsh0]; exact su3CubeTreeGauge_fixed_1 hRL x₀ links (by omega) (by omega))
      rw [hsh1] at hstep
      have hfrob :
          su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ (i₁ + 1) 0 0)) 0).1 - 1) ≤
            su3FrobNorm (((fourDimensionalPlaquette U
              (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 0 1)⁻¹).1 - 1) +
            su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) 0).1 - 1) := by
        rw [hstep]
        exact su3_frob_norm_mul_sub_one_le _ _
      have hP := cube_plaquette_frob_le hRL x₀ links hε hsmall i₀ i₁ 0 0 h0.le (by omega)
        (Nat.zero_le R) (Nat.zero_le R) (by decide : (0 : Fin 4) < 1)
        (by simpa [cube4] using h0) (by simp [cube4]; omega)
      have hih := ih (by omega)
      push_cast
      linarith
  have h0_seg2 : ∀ i₀ i₁ i₂ : ℕ, i₀ < R → i₁ ≤ R → i₂ ≤ R →
      su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 0).1 - 1) ≤
        ((i₁ : ℝ) + (i₂ : ℝ)) * sε := by
    intro i₀ i₁ i₂ h0 h1 h2
    induction i₂ with
    | zero => simpa using h0_seg1 i₀ i₁ h0 h1
    | succ i₂ ih =>
      have hsh0 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 0 =
          su3CubeSite x₀ (cube4 (i₀ + 1) i₁ i₂ 0) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hsh2 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 2 =
          su3CubeSite x₀ (cube4 i₀ i₁ (i₂ + 1) 0) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hstep := plaquette_step_eq_of_transverse_one U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 0 2
        (su3CubeTreeGauge_fixed_2 hRL x₀ links h0.le h1 (by omega))
        (by rw [hsh0]; exact su3CubeTreeGauge_fixed_2 hRL x₀ links (by omega) h1 (by omega))
      rw [hsh2] at hstep
      have hfrob :
          su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ (i₂ + 1) 0)) 0).1 - 1) ≤
            su3FrobNorm (((fourDimensionalPlaquette U
              (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 0 2)⁻¹).1 - 1) +
            su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) 0).1 - 1) := by
        rw [hstep]
        exact su3_frob_norm_mul_sub_one_le _ _
      have hP := cube_plaquette_frob_le hRL x₀ links hε hsmall i₀ i₁ i₂ 0 h0.le h1 (by omega)
        (Nat.zero_le R) (by decide : (0 : Fin 4) < 2)
        (by simpa [cube4] using h0) (by simp [cube4]; omega)
      have hih := ih (by omega)
      push_cast
      linarith
  have h0_seg3 : ∀ i₀ i₁ i₂ i₃ : ℕ, i₀ < R → i₁ ≤ R → i₂ ≤ R → i₃ ≤ R →
      su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 0).1 - 1) ≤
        ((i₁ : ℝ) + (i₂ : ℝ) + (i₃ : ℝ)) * sε := by
    intro i₀ i₁ i₂ i₃ h0 h1 h2 h3
    induction i₃ with
    | zero => simpa using h0_seg2 i₀ i₁ i₂ h0 h1 h2
    | succ i₃ ih =>
      have hsh0 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 0 =
          su3CubeSite x₀ (cube4 (i₀ + 1) i₁ i₂ i₃) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hsh3 : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 3 =
          su3CubeSite x₀ (cube4 i₀ i₁ i₂ (i₃ + 1)) := by
        rw [fourDimensionalShift_cube4]; congr 1; ext α; fin_cases α <;> simp [cube4]
      have hstep := plaquette_step_eq_of_transverse_one U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 0 3
        (su3CubeTreeGauge_fixed_3 hRL x₀ links h0.le h1 h2 (by omega))
        (by rw [hsh0]; exact su3CubeTreeGauge_fixed_3 hRL x₀ links (by omega) h1 h2 (by omega))
      rw [hsh3] at hstep
      have hfrob :
          su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ (i₃ + 1))) 0).1 - 1) ≤
            su3FrobNorm (((fourDimensionalPlaquette U
              (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 0 3)⁻¹).1 - 1) +
            su3FrobNorm ((U (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) 0).1 - 1) := by
        rw [hstep]
        exact su3_frob_norm_mul_sub_one_le _ _
      have hP := cube_plaquette_frob_le hRL x₀ links hε hsmall i₀ i₁ i₂ i₃ h0.le h1 h2 (by omega)
        (by decide : (0 : Fin 4) < 3) (by simpa [cube4] using h0) (by simp [cube4]; omega)
      have hih := ih (by omega)
      push_cast
      linarith
  exact ⟨h2, h1, h0_seg3⟩

/-- **Deterministic cube plaquette-to-link localization:**
when `R + 1 ≤ L` and every plaquette in `su3CubePlaquetteSet L x₀ R` has `su3ClassCost < ε`,
every internal cube link `IsCubeLink x₀ R x μ` of the canonically tree-gauge-fixed configuration
`fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links` satisfies
`su3ClassCost (U x μ) ≤ 9 * (R : ℝ) ^ 2 * ε`. -/
theorem su3_cube_tree_gauge_link_cost_le
    {L R : ℕ} [NeZero L] (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ p ∈ su3CubePlaquetteSet L x₀ R,
      su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) < ε)
    {x : FourDimensionalTorusSite L} {μ : Fin 4} (hlink : IsCubeLink x₀ R x μ) :
    su3ClassCost (fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ) ≤
      9 * (R : ℝ) ^ 2 * ε := by
  let U := fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
  rcases hlink with ⟨c, hμ, rfl⟩
  have heq : su3CubeSite x₀ (fun α => (c α).val) =
      su3CubeSite x₀ (cube4 (c 0).val (c 1).val (c 2).val (c 3).val) := by
    ext α; fin_cases α <;> rfl
  rw [heq]
  have hc0 : (c 0).val ≤ R := by omega
  have hc1 : (c 1).val ≤ R := by omega
  have hc2 : (c 2).val ≤ R := by omega
  have hc3 : (c 3).val ≤ R := by omega
  have hfrob_all := su3_cube_tree_gauge_link_frob_le hRL x₀ links hε hsmall
  have hsε : 0 ≤ Real.sqrt (6 * ε) := Real.sqrt_nonneg _
  have hfrob :
      su3FrobNorm ((U (su3CubeSite x₀ (cube4 (c 0).val (c 1).val (c 2).val (c 3).val)) μ).1 - 1) ≤
        3 * (R : ℝ) * Real.sqrt (6 * ε) := by
    fin_cases μ
    · have hb := hfrob_all.2.2 _ _ _ _ hμ hc1 hc2 hc3
      have hcoeff : ((c 1).val : ℝ) + (c 2).val + (c 3).val ≤ 3 * (R : ℝ) := by
        have h1' : ((c 1).val : ℝ) ≤ R := by exact_mod_cast hc1
        have h2' : ((c 2).val : ℝ) ≤ R := by exact_mod_cast hc2
        have h3' : ((c 3).val : ℝ) ≤ R := by exact_mod_cast hc3
        linarith
      exact hb.trans (mul_le_mul_of_nonneg_right hcoeff hsε)
    · have hb := hfrob_all.2.1 _ _ _ _ hc0 hμ hc2 hc3
      have hcoeff : ((c 2).val : ℝ) + (c 3).val ≤ 3 * (R : ℝ) := by
        have h2' : ((c 2).val : ℝ) ≤ R := by exact_mod_cast hc2
        have h3' : ((c 3).val : ℝ) ≤ R := by exact_mod_cast hc3
        have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        linarith
      exact hb.trans (mul_le_mul_of_nonneg_right hcoeff hsε)
    · have hb := hfrob_all.1 _ _ _ _ hc0 hc1 hμ hc3
      have hcoeff : ((c 3).val : ℝ) ≤ 3 * (R : ℝ) := by
        have h3' : ((c 3).val : ℝ) ≤ R := by exact_mod_cast hc3
        have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        linarith
      exact hb.trans (mul_le_mul_of_nonneg_right hcoeff hsε)
    · dsimp [U]
      have h3lt : (c 3).val < R := hμ
      change su3FrobNorm ((fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
        (su3CubeSite x₀ (cube4 (c 0).val (c 1).val (c 2).val (c 3).val)) 3).1 - 1) ≤
          3 * (R : ℝ) * Real.sqrt (6 * ε)
      rw [su3CubeTreeGauge_fixed_3 hRL x₀ links hc0 hc1 hc2 h3lt]
      dsimp only [su3FrobNorm]
      rw [su3_frobenius_sq_sub_one_eq_six_class_cost, su3_class_cost_one]
      simp only [mul_zero, Real.sqrt_zero]
      positivity
  have hsq :
      su3FrobeniusSq ((U (su3CubeSite x₀ (cube4 (c 0).val (c 1).val (c 2).val (c 3).val)) μ).1 - 1) ≤
        (3 * (R : ℝ) * Real.sqrt (6 * ε)) ^ 2 := by
    have hnn := su3_frob_sq_nonneg
      ((U (su3CubeSite x₀ (cube4 (c 0).val (c 1).val (c 2).val (c 3).val)) μ).1 - 1)
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfrob 2
    rw [Real.sq_sqrt hnn] at hpow
    exact hpow
  rw [su3_frobenius_sq_sub_one_eq_six_class_cost, mul_pow, Real.sq_sqrt (by linarith)] at hsq
  linarith

end FrobeniusTelescoping

section ChartLocalizationProbability

/-- Finite set of all internal cube edges `(x, μ)` in `[0..R]^4` at `x₀`. -/
noncomputable def su3CubeLinkSet
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Finset (FourDimensionalTorusSite L × Fin 4) := by
  classical
  exact Finset.univ.filter (fun e => IsCubeLink x₀ R e.1 e.2)

/-- Event that after canonical tree gauge fixing `su3CubeTreeGauge x₀ R`, every internal link of
the `[0..R]^4` cube lies in `su3ClassCostBall (1 / 6)` (hence is recovered by `su3ExpChart`). -/
noncomputable def su3CubeGaugeLocalizedEvent
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ∀ x μ, IsCubeLink x₀ R x μ →
    fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ ∈
      su3ClassCostBall ((1 : ℝ) / 6)}

theorem su3CubeGaugeLocalizedEvent_measurable
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    MeasurableSet (su3CubeGaugeLocalizedEvent x₀ R) := by
  have heq :
      su3CubeGaugeLocalizedEvent x₀ R =
        ⋂ e ∈ su3CubeLinkSet L x₀ R,
          {links : FourDimensionalGroupLinks SU3Matrix L |
            fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links e.1 e.2 ∈
              su3ClassCostBall ((1 : ℝ) / 6)} := by
    ext links
    simp [su3CubeGaugeLocalizedEvent, su3CubeLinkSet]
  rw [heq]
  apply Finset.measurableSet_biInter
  intro e _
  exact (isOpen_su3_class_cost_ball (1 / 6)).measurableSet.preimage
    (su3CubeTreeGauge_link_measurable L x₀ R e.1 e.2)

/-- Pointwise consequence of cube localization: every small-field cube configuration
(`ε = 1 / (60 * (R + 1)^2)`) gauge-transforms to tree links `= 1`, all cube links in
`su3ClassCostBall (1 / 6)` with exact `su3ExpChart (su3LogCoords _) = _` and `|coord| ≤ 2`,
and identical Wilson action. -/
theorem su3_cube_tree_gauge_localization_deterministic
    {L R : ℕ} [NeZero L] (hRL : R + 1 ≤ L) (x₀ : FourDimensionalTorusSite L)
    {links : FourDimensionalGroupLinks SU3Matrix L}
    (hsmall : links ∈ su3LocalSmallFieldEvent L (1 / (60 * (R + 1 : ℝ) ^ 2))
      (su3CubePlaquetteSet L x₀ R)) :
    let g := su3CubeTreeGauge x₀ R links
    let U := fourDimensionalGaugeTransform g links
    (∀ x μ, IsCubeTreeEdge x₀ R x μ → U x μ = 1) ∧
    (∀ x μ, IsCubeLink x₀ R x μ →
      U x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
      su3ExpChart (su3LogCoords (U x μ)) = U x μ ∧
      ∀ k : Fin 8, |su3LogCoords (U x μ) k| ≤ 2) ∧
    (∀ β : ℝ,
      fourDimensionalClassAction L su3ClassCost U β =
        fourDimensionalClassAction L su3ClassCost links β) := by
  refine ⟨fun x μ ht => su3_cube_tree_gauge_fixes_tree hRL x₀ links ht, fun x μ hl => ?_, fun β => ?_⟩
  · have hε : (0 : ℝ) ≤ 1 / (60 * (R + 1 : ℝ) ^ 2) := by positivity
    have hle := su3_cube_tree_gauge_link_cost_le hRL x₀ links hε hsmall hl
    have hlt : 9 * (R : ℝ) ^ 2 * (1 / (60 * (R + 1 : ℝ) ^ 2)) < 1 / 6 := by
      have hden : (0 : ℝ) < (R + 1 : ℝ) ^ 2 := by positivity
      have hRsq : (R : ℝ) ^ 2 < (R + 1 : ℝ) ^ 2 := by
        have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        nlinarith
      calc
        9 * (R : ℝ) ^ 2 * (1 / (60 * (R + 1 : ℝ) ^ 2))
          < 9 * (R + 1 : ℝ) ^ 2 * (1 / (60 * (R + 1 : ℝ) ^ 2)) := by
              have hinv : (0 : ℝ) < 1 / (60 * (R + 1 : ℝ) ^ 2) := by positivity
              nlinarith
        _ = 9 / 60 := by field_simp
        _ < 1 / 6 := by norm_num
    have hball : fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links x μ ∈
        su3ClassCostBall ((1 : ℝ) / 6) := lt_of_le_of_lt hle hlt
    exact ⟨hball, su3_expChart_su3LogCoords_eq hball⟩
  · exact four_dimensional_class_action_gauge_invariant L su3ClassCost
      su3_class_cost_conj_invariant (su3CubeTreeGauge x₀ R links) links β

/-- Explicit coupling threshold above which the gauge-fixed `[0..R]^4` cube lies inside
`su3ClassCostBall (1 / 6)` (and the 8D `su3ExpChart` domain) with probability `≥ 1 - δ`,
uniformly across all even tori `L = 2 * M` satisfying `R + 1 ≤ L`. -/
noncomputable def su3CubeLocalizationBeta (R : ℕ) (δ : ℝ) : ℝ :=
  su3BoxSmallFieldBeta (6 * (R + 1) ^ 4) (1 / (60 * (R + 1 : ℝ) ^ 2)) δ

theorem su3_cube_localization_beta_ge_crossover (R : ℕ) (δ : ℝ) :
    su3PeierlsCrossoverBeta (1 / (60 * (R + 1 : ℝ) ^ 2)) ≤ su3CubeLocalizationBeta R δ :=
  su3_box_small_field_beta_ge_crossover _ _ _

/-- **Finite-cube gauge-fixed exponential-chart localization theorem (uniform in even `L`):**
for any cube radius `R : ℕ`, any even torus `L : ℕ` (`[NeZero L]`, `Even L`) with `R + 1 ≤ L`,
any base site `x₀ : FourDimensionalTorusSite L`, any tolerance `δ > 0`, and any coupling
`β ≥ su3CubeLocalizationBeta R δ`, the normalized literal `SU(3)` Wilson Gibbs probability that
canonical tree gauge fixing maps EVERY link of the `[0..R]^4` cube into `su3ClassCostBall (1 / 6)`
— hence `su3ExpChart (su3LogCoords (U x μ)) = U x μ` with `|su3LogCoords (U x μ) k| ≤ 2` —
is at least `1 - δ`. -/
theorem su3_even_L_cube_tree_exp_chart_localization_prob
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 1 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3CubeLocalizationBeta R δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_peierls_crossover_beta_ge_one (1 / (60 * (R + 1 : ℝ) ^ 2)),
            su3_cube_localization_beta_ge_crossover R δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          {links | ∀ x μ, IsCubeLink x₀ R x μ →
            let U := fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
            U x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
            su3ExpChart (su3LogCoords (U x μ)) = U x μ ∧
            ∀ k : Fin 8, |su3LogCoords (U x μ) k| ≤ 2})) := by
  let ε : ℝ := 1 / (60 * (R + 1 : ℝ) ^ 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hdom := su3_even_L_box_small_field_dominance L hEven (6 * (R + 1) ^ 4) hε hδ hβ
    (su3CubePlaquetteSet_subset L x₀ R) (su3CubePlaquetteSet_card_le L x₀ R)
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one ε,
        su3_cube_localization_beta_ge_crossover R δ]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      su3LocalSmallFieldEvent L ε (su3CubePlaquetteSet L x₀ R) ⊆
        {links | ∀ x μ, IsCubeLink x₀ R x μ →
          let U := fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ R links) links
          U x μ ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
          su3ExpChart (su3LogCoords (U x μ)) = U x μ ∧
          ∀ k : Fin 8, |su3LogCoords (U x μ) k| ≤ 2} := by
    intro links hlinks x μ hlink
    exact (su3_cube_tree_gauge_localization_deterministic hRL x₀ hlinks).2.1 x μ hlink
  exact hdom.trans (measureReal_mono hsub (measure_ne_top μ _))

end ChartLocalizationProbability

end RequestProject.YangMills
