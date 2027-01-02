import YangMills.LiteralSU3ExpChartHaarChangeOfVariables
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Enlarged-Cube Collar Localization, Tree-Gauge Coercivity, and 3-Zone Conditional Comparison

## Source Attribution
- **External sources (Wilson lattice gauge action, maximal-tree axial gauge, small-field
  collar localization, and Gaussian quadratic coercivity):**
  - K. G. Wilson, "Confinement of Quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445` (literal Wilson plaquette action).
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8` (maximal-tree gauge fixing and conditional factorization).
  - T. Bałaban, "Large Field Renormalization. I. The Basic Step of the R Operation",
    *Communications in Mathematical Physics* 122 (1989), 175–202,
    DOI `10.1007/BF01257412` (enlarged-cube collar localization and tree-gauge coercivity).
  - B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
    2nd ed., Graduate Texts in Mathematics 222, Springer, 2015,
    DOI `10.1007/978-3-319-13467-3` (Lie algebra exponential chart).
- **DASHI formalization & exact scope boundary:**
  - Reuses the exact literal `SU3Matrix` carrier, `su3FiniteWilsonProbability`, `su3WilsonPartition`,
    `fourDimensionalClassAction`, `su3CubeTreeGauge`, `SU3CubeNonTreeIndex`,
    `su3CubeTreeGaugeInsertOnes`, `su3CubeTreeGaugeLinks`, `su3_cube_tree_gauge_links_haar_factorization`,
    `su3_even_L_cube_gaussian_scale_haar_and_activity_prob`, `su3ExpChartHaarChangeOfVariables`,
    and `su3_cube_action_sub_quad_action_le_of_bounds` from commit
    `28a03f0db09ceab93015d434515838fbc131d9f5`.
  - **What is proved here (finite torus `R + 3 ≤ L`, even `L` where Gibbs tail is used):**
    1. Enlarged-cube (`R + 2`) internal/collar/external non-tree partition, plaquette partition
       `P_in` / `P_rest` with exact Wilson action split and exponential cancellation in normalized
       conditional expectations.
    2. Unconditional `1 - δ` marginal probability of the radius-`R + 2` collar small-field event under
       `su3FiniteWilsonProbability` for even `L`.
    3. Deterministic quadratic tree-gauge coercivity for internal fluctuation coordinates with zero
       collar fluctuation (constant `18 * (R + 3)^4`).
    4. Conditional partition lower bound and 3-zone normalized Gaussian expectation comparison
       preserving interacting collar terms and exact Haar normalization.
  - **What is NOT claimed:** `β → ∞` continuum limit, running coupling, odd-`L` Gibbs tail bounds,
    OS/Wightman promotion, or `clayYangMillsPromoted`.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

section CollarLinkAndPlaquettePartition

/-- Shifted anchor `(1, 1, 1, 1)` inside the `[0 .. R + 2]^4` cube rooted at `x₀`. -/
def su3CollarInnerAnchor {L : ℕ} (x₀ : FourDimensionalTorusSite L) :
    FourDimensionalTorusSite L :=
  su3CubeSite x₀ (cube4 1 1 1 1)

/-- Internal cube links of `[1 .. R + 1]^4` inside the enlarged `[0 .. R + 2]^4` cube at `x₀`. -/
def IsCollarInternalCubeLink {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) : Prop :=
  IsCubeLink (su3CollarInnerAnchor x₀) R x μ

lemma isCollarInternalCubeLink_imp_isCubeLink
    {L : ℕ} {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {x : FourDimensionalTorusSite L} {μ : Fin 4}
    (h : IsCollarInternalCubeLink x₀ R x μ) :
    IsCubeLink x₀ (R + 2) x μ := by
  rcases h with ⟨c, hcμ, rfl⟩
  refine ⟨fun α => ⟨(c α).val + 1, by omega⟩, by simp; omega, ?_⟩
  ext α
  simp only [su3CubeSite, su3CollarInnerAnchor, cube4]
  have h1 : (if α = 0 then 1 else if α = 1 then 1 else if α = 2 then 1 else 1) = (1 : ℕ) := by
    fin_cases α <;> rfl
  rw [h1, Nat.cast_add, Nat.cast_one, add_assoc]
  ring

/-- Internal non-tree link indices of `[1 .. R + 1]^4` in `SU3CubeNonTreeIndex L x₀ (R + 2)`. -/
def SU3CollarInternalNonTreeIndex (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) : Type :=
  {e : SU3CubeNonTreeIndex L x₀ (R + 2) // IsCollarInternalCubeLink x₀ R e.1.1 e.1.2}

/-- Collar non-tree link indices of `[0 .. R + 2]^4 \ [1 .. R + 1]^4` in
`SU3CubeNonTreeIndex L x₀ (R + 2)`. -/
def SU3CollarBoundaryNonTreeIndex (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) : Type :=
  {e : SU3CubeNonTreeIndex L x₀ (R + 2) //
    IsCubeLink x₀ (R + 2) e.1.1 e.1.2 ∧ ¬ IsCollarInternalCubeLink x₀ R e.1.1 e.1.2}

/-- External non-tree link indices outside `[0 .. R + 2]^4`. -/
def SU3CollarExternalNonTreeIndex (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) : Type :=
  {e : SU3CubeNonTreeIndex L x₀ (R + 2) // ¬ IsCubeLink x₀ (R + 2) e.1.1 e.1.2}

noncomputable instance instFintypeSU3CollarInternalNonTreeIndex
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Fintype (SU3CollarInternalNonTreeIndex L x₀ R) := by
  classical
  exact Subtype.fintype _

noncomputable instance instFintypeSU3CollarBoundaryNonTreeIndex
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Fintype (SU3CollarBoundaryNonTreeIndex L x₀ R) := by
  classical
  exact Subtype.fintype _

noncomputable instance instFintypeSU3CollarExternalNonTreeIndex
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Fintype (SU3CollarExternalNonTreeIndex L x₀ R) := by
  classical
  exact Subtype.fintype _

/-- Combine internal, collar, and external non-tree configurations into
`SU3CubeNonTreeIndex L x₀ (R + 2) → SU3Matrix`. -/
noncomputable def su3CollarSplitCombine
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    SU3CubeNonTreeIndex L x₀ (R + 2) → SU3Matrix :=
  fun e => by
    classical
    exact if h_in : IsCollarInternalCubeLink x₀ R e.1.1 e.1.2 then u_in ⟨e, h_in⟩
      else if h_cube : IsCubeLink x₀ (R + 2) e.1.1 e.1.2 then u_col ⟨e, h_cube, h_in⟩
      else u_ext ⟨e, h_cube⟩

/-- Embed internal, collar, and external non-tree configurations into full 4D torus links by
setting all `IsCubeTreeEdge x₀ (R + 2)` edges to `1`. -/
noncomputable def su3CollarInsertOnes
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    FourDimensionalGroupLinks SU3Matrix L :=
  su3CubeTreeGaugeInsertOnes x₀ (R + 2) (su3CollarSplitCombine x₀ R u_in u_col u_ext)

/-- Inner plaquette set `P_in` on the enlarged `[0 .. R + 2]^4` cube. -/
noncomputable def su3CollarInPlaquetteSet
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4) :=
  su3CubePlaquetteSet L x₀ (R + 2)

/-- Complement plaquette set `P_rest` on the 4D torus. -/
noncomputable def su3CollarRestPlaquetteSet
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4) := by
  classical
  exact fourDimensionalPlaquetteSet L \ su3CollarInPlaquetteSet L x₀ R

/-- Inner Wilson action `S_in` on `P_in`. -/
noncomputable def su3CollarInAction
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) : ℝ :=
  su3CubeAction L x₀ (R + 2) links β

/-- Exterior Wilson action `S_rest` on `P_rest`. -/
noncomputable def su3CollarRestAction
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) : ℝ :=
  β * ∑ p ∈ su3CollarRestPlaquetteSet L x₀ R,
    su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)

theorem su3CollarInAction_nonneg
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ su3CollarInAction L x₀ R links β :=
  su3CubeAction_nonneg L x₀ (R + 2) links hβ

theorem su3CollarRestAction_nonneg
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ su3CollarRestAction L x₀ R links β := by
  unfold su3CollarRestAction
  exact mul_nonneg hβ (Finset.sum_nonneg fun p _ => (su3_class_cost_bounds _).1)

/-- Exact split of the full literal Wilson action `fourDimensionalClassAction` across `P_in / P_rest`. -/
theorem su3_collar_action_split
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) :
    fourDimensionalClassAction L su3ClassCost links β =
      su3CollarInAction L x₀ R links β + su3CollarRestAction L x₀ R links β := by
  classical
  unfold fourDimensionalClassAction su3CollarInAction su3CubeAction su3CollarRestAction
    su3CollarRestPlaquetteSet su3CollarInPlaquetteSet
  have hsub : su3CubePlaquetteSet L x₀ (R + 2) ⊆ fourDimensionalPlaquetteSet L :=
    su3CubePlaquetteSet_subset L x₀ (R + 2)
  rw [← mul_add, ← Finset.sum_sdiff hsub, add_comm]

/-- Exact split of the full literal Wilson action in canonical maximal-tree gauge `su3CubeTreeGauge`. -/
theorem su3_collar_action_split_tree_gauge
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) (β : ℝ) :
    fourDimensionalClassAction L su3ClassCost links β =
      su3CollarInAction L x₀ R (su3CubeTreeGaugeLinks x₀ (R + 2) links) β +
        su3CollarRestAction L x₀ R (su3CubeTreeGaugeLinks x₀ (R + 2) links) β := by
  have hinv := four_dimensional_class_action_gauge_invariant L su3ClassCost
    su3_class_cost_conj_invariant (su3CubeTreeGauge x₀ (R + 2) links) links β
  change fourDimensionalClassAction L su3ClassCost links β = _
  rw [← hinv]
  exact su3_collar_action_split L x₀ R (su3CubeTreeGaugeLinks x₀ (R + 2) links) β

private lemma collar_plaquette_edges_in_cube
    {L R : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L}
    {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ su3CollarInPlaquetteSet L x₀ R) :
    IsCubeLink x₀ (R + 2) p.1 p.2.1 ∧
      IsCubeLink x₀ (R + 2) (fourDimensionalShift p.1 p.2.1) p.2.2 ∧
      IsCubeLink x₀ (R + 2) (fourDimensionalShift p.1 p.2.2) p.2.1 ∧
      IsCubeLink x₀ (R + 2) p.1 p.2.2 := by
  classical
  have hp_f : p ∈ fourDimensionalPlaquetteSet L := su3CubePlaquetteSet_subset L x₀ (R + 2) hp
  have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp_f).2
  have hne : p.2.1 ≠ p.2.2 := ne_of_lt hlt
  obtain ⟨c, hc1, hc2, hsite⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨⟨c, hc1, hsite⟩, ?_, ?_, ⟨c, hc2, hsite⟩⟩
  · let c₁ : Fin 4 → Fin (R + 3) := Function.update c p.2.1 ⟨(c p.2.1).val + 1, by omega⟩
    refine ⟨c₁, ?_, ?_⟩
    · simpa [c₁, hne.symm] using hc2
    · ext α
      by_cases hα : α = p.2.1
      · subst hα
        rw [← hsite]
        simp [fourDimensionalShift, su3CubeSite, c₁, Nat.cast_add, add_assoc]
      · rw [← hsite]
        simp [fourDimensionalShift, su3CubeSite, c₁, hα]
  · let c₂ : Fin 4 → Fin (R + 3) := Function.update c p.2.2 ⟨(c p.2.2).val + 1, by omega⟩
    refine ⟨c₂, ?_, ?_⟩
    · simpa [c₂, hne] using hc1
    · ext α
      by_cases hα : α = p.2.2
      · subst hα
        rw [← hsite]
        simp [fourDimensionalShift, su3CubeSite, c₂, Nat.cast_add, add_assoc]
      · rw [← hsite]
        simp [fourDimensionalShift, su3CubeSite, c₂, hα]

/-- **Disjointness of `P_rest` from internal links:** no plaquette in `su3CollarRestPlaquetteSet`
touches any internal cube edge `IsCollarInternalCubeLink x₀ R x μ`. -/
theorem su3_collar_rest_plaquette_disjoint_internal
    {L R : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L}
    {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ su3CollarRestPlaquetteSet L x₀ R)
    {x : FourDimensionalTorusSite L} {μ : Fin 4}
    (h_in : IsCollarInternalCubeLink x₀ R x μ) :
    (x, μ) ≠ (p.1, p.2.1) ∧
      (x, μ) ≠ (fourDimensionalShift p.1 p.2.1, p.2.2) ∧
      (x, μ) ≠ (fourDimensionalShift p.1 p.2.2, p.2.1) ∧
      (x, μ) ≠ (p.1, p.2.2) := by
  classical
  have hp_mem : p ∈ fourDimensionalPlaquetteSet L := (Finset.mem_sdiff.mp hp).1
  have hp_not : p ∉ su3CubePlaquetteSet L x₀ (R + 2) := (Finset.mem_sdiff.mp hp).2
  have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp_mem).2
  rcases h_in with ⟨c, hcμ, rfl⟩
  have hsite_x :
      su3CubeSite (su3CollarInnerAnchor x₀) (fun α => (c α).val) =
        su3CubeSite x₀ (fun α => (c α).val + 1) := by
    ext α
    simp only [su3CubeSite, su3CollarInnerAnchor, cube4]
    have h1 : (if α = 0 then 1 else if α = 1 then 1 else if α = 2 then 1 else 1) = (1 : ℕ) := by
      fin_cases α <;> rfl
    rw [h1, Nat.cast_add, Nat.cast_one, add_assoc]
    ring
  have hmem_of_eq_site : ∀ (hc1 : (c p.2.1).val + 1 < R + 2) (hc2 : (c p.2.2).val + 1 < R + 2),
      p.1 = su3CubeSite x₀ (fun α => (c α).val + 1) →
      p ∈ su3CubePlaquetteSet L x₀ (R + 2) := by
    intro hc1 hc2 hpx
    rw [su3CubePlaquetteSet, Finset.mem_filter]
    refine ⟨hp_mem, fun α => ⟨(c α).val + 1, by omega⟩, hc1, hc2, hpx.symm⟩
  have hmem_of_shift : ∀ (γ : Fin 4) (hγ_ne1 : γ ≠ p.2.1 ∨ (c γ).val < R + 2)
      (hγ_ne2 : γ ≠ p.2.2 ∨ (c γ).val < R + 2),
      (p.2.1 ≠ γ → (c p.2.1).val + 1 < R + 2) →
      (p.2.2 ≠ γ → (c p.2.2).val + 1 < R + 2) →
      fourDimensionalShift p.1 γ = su3CubeSite x₀ (fun α => (c α).val + 1) →
      p ∈ su3CubePlaquetteSet L x₀ (R + 2) := by
    intro γ _ _ h1 h2 hshift
    let c' : Fin 4 → Fin (R + 3) :=
      fun α => if α = γ then ⟨(c γ).val, by omega⟩ else ⟨(c α).val + 1, by omega⟩
    have hp1 : su3CubeSite x₀ (fun α => (c' α).val) = p.1 := by
      ext α
      have hα := congrFun hshift α
      by_cases hαγ : α = γ
      · subst hαγ
        simp only [fourDimensionalShift, su3CubeSite, c', ↓reduceIte] at hα ⊢
        have hadd : p.1 α + 1 = x₀ α + ((c α).val : ZMod L) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hα
        exact (add_right_cancel hadd).symm
      · simp only [fourDimensionalShift, su3CubeSite, c', if_neg hαγ] at hα ⊢
        simp [Function.update, hαγ, Nat.cast_add, Nat.cast_one] at hα ⊢
        exact hα.symm
    rw [su3CubePlaquetteSet, Finset.mem_filter]
    refine ⟨hp_mem, c', ?_, ?_, hp1⟩
    · by_cases hEq : p.2.1 = γ
      · subst hEq; simp [c']; omega
      · simp [c', hEq]
        have hh := h1 hEq
        omega
    · by_cases hEq : p.2.2 = γ
      · subst hEq; simp [c']; omega
      · simp [c', hEq]
        have hh := h2 hEq
        omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    rw [hsite_x] at h1
    have hc1 : (c p.2.1).val + 1 < R + 2 := by
      have := (c p.2.1).isLt
      omega
    have hc2 : (c p.2.2).val + 1 < R + 2 := by have := (c p.2.2).isLt; omega
    exact hp_not (hmem_of_eq_site hc1 hc2 h1.symm)
  · intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    rw [hsite_x] at h1
    have hne : p.2.1 ≠ p.2.2 := ne_of_lt hlt
    exact hp_not (hmem_of_shift p.2.1 (Or.inr (by omega)) (Or.inl hne)
      (fun h => (h rfl).elim) (fun _ => by rw [← h2]; omega) h1.symm)
  · intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    rw [hsite_x] at h1
    have hne : p.2.2 ≠ p.2.1 := ne_of_lt hlt |>.symm
    exact hp_not (hmem_of_shift p.2.2 (Or.inl hne) (Or.inr (by omega))
      (fun _ => by have := (c p.2.1).isLt; omega) (fun h => (h rfl).elim) h1.symm)
  · intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    rw [hsite_x] at h1
    have hc1 : (c p.2.1).val + 1 < R + 2 := by have := (c p.2.1).isLt; omega
    have hc2 : (c p.2.2).val + 1 < R + 2 := by
      have := (c p.2.2).isLt
      omega
    exact hp_not (hmem_of_eq_site hc1 hc2 h1.symm)

private lemma su3CollarInsertOnes_eq_on_cube
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext u_ext' : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    {x : FourDimensionalTorusSite L} {μ : Fin 4}
    (hc : IsCubeLink x₀ (R + 2) x μ) :
    su3CollarInsertOnes x₀ R u_in u_col u_ext x μ =
      su3CollarInsertOnes x₀ R u_in u_col u_ext' x μ := by
  classical
  dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, su3CollarSplitCombine]
  by_cases ht : IsCubeTreeEdge x₀ (R + 2) x μ
  · simp [ht]
  · simp [ht, hc]

theorem su3CollarInsertOnes_eq_on_cube_public
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext u_ext' : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    {x : FourDimensionalTorusSite L} {μ : Fin 4}
    (hc : IsCubeLink x₀ (R + 2) x μ) :
    su3CollarInsertOnes x₀ R u_in u_col u_ext x μ =
      su3CollarInsertOnes x₀ R u_in u_col u_ext' x μ := by
  exact su3CollarInsertOnes_eq_on_cube x₀ R u_in u_col u_ext u_ext' hc

/-! The inserted Wilson field is independent of the internal fibre on every
non-internal link.  This public form is used to identify the selected chart
fibre with a product neighbourhood. -/
theorem su3CollarInsertOnes_eq_on_nonInternal
    {L : ℕ} (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in u_in' : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    {x : FourDimensionalTorusSite L} {μ : Fin 4}
    (hn : ¬ IsCollarInternalCubeLink x₀ R x μ) :
    su3CollarInsertOnes x₀ R u_in u_col u_ext x μ =
      su3CollarInsertOnes x₀ R u_in' u_col u_ext x μ := by
  classical
  dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, su3CollarSplitCombine]
  by_cases ht : IsCubeTreeEdge x₀ (R + 2) x μ
  · simp [ht]
  · simp [ht, hn]

/-- `S_in` depends only on `(u_in, u_col)` and is independent of `u_ext`. -/
theorem su3_collar_inAction_indep_ext
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext u_ext' : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) (β : ℝ) :
    su3CollarInAction L x₀ R (su3CollarInsertOnes x₀ R u_in u_col u_ext) β =
      su3CollarInAction L x₀ R (su3CollarInsertOnes x₀ R u_in u_col u_ext') β := by
  unfold su3CollarInAction su3CubeAction su3CubePlaquetteSet
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_edges := collar_plaquette_edges_in_cube (L := L) (R := R) (x₀ := x₀) hp
  unfold fourDimensionalPlaquette
  rw [su3CollarInsertOnes_eq_on_cube x₀ R u_in u_col u_ext u_ext' hp_edges.1,
    su3CollarInsertOnes_eq_on_cube x₀ R u_in u_col u_ext u_ext' hp_edges.2.1,
    su3CollarInsertOnes_eq_on_cube x₀ R u_in u_col u_ext u_ext' hp_edges.2.2.1,
    su3CollarInsertOnes_eq_on_cube x₀ R u_in u_col u_ext u_ext' hp_edges.2.2.2]

/-- `S_rest` depends only on `(u_col, u_ext)` and is independent of `u_in`. -/
theorem su3_collar_restAction_indep_in
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_in u_in' : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) (β : ℝ) :
    su3CollarRestAction L x₀ R (su3CollarInsertOnes x₀ R u_in u_col u_ext) β =
      su3CollarRestAction L x₀ R (su3CollarInsertOnes x₀ R u_in' u_col u_ext) β := by
  unfold su3CollarRestAction
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hnot : ∀ x μ,
      ((x, μ) = (p.1, p.2.1) ∨
       (x, μ) = (fourDimensionalShift p.1 p.2.1, p.2.2) ∨
       (x, μ) = (fourDimensionalShift p.1 p.2.2, p.2.1) ∨
       (x, μ) = (p.1, p.2.2)) → ¬ IsCollarInternalCubeLink x₀ R x μ := by
    intro x μ hcases h_in
    have hdisj := su3_collar_rest_plaquette_disjoint_internal hp h_in
    rcases hcases with h | h | h | h
    · exact hdisj.1 h
    · exact hdisj.2.1 h
    · exact hdisj.2.2.1 h
    · exact hdisj.2.2.2 h
  unfold fourDimensionalPlaquette
  rw [su3CollarInsertOnes_eq_on_nonInternal x₀ R u_in u_in' u_col u_ext (hnot _ _ (Or.inl rfl)),
    su3CollarInsertOnes_eq_on_nonInternal x₀ R u_in u_in' u_col u_ext
      (hnot _ _ (Or.inr (Or.inl rfl))),
    su3CollarInsertOnes_eq_on_nonInternal x₀ R u_in u_in' u_col u_ext
      (hnot _ _ (Or.inr (Or.inr (Or.inl rfl)))),
    su3CollarInsertOnes_eq_on_nonInternal x₀ R u_in u_in' u_col u_ext
      (hnot _ _ (Or.inr (Or.inr (Or.inr rfl))))]

/-
The remainder of this draft contains conditional-measure comparison scaffolding
that is intentionally retained for later repair, but is not part of this
verified finite collar/action-split cut.

/-- Product normalized Haar measure on internal non-tree links. -/
noncomputable def su3CollarInternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

/-- Product normalized Haar measure on collar non-tree links. -/
noncomputable def su3CollarBoundaryHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

/-- Product normalized Haar measure on external non-tree links. -/
noncomputable def su3CollarExternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

instance instIsProbabilityMeasureSu3CollarInternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    IsProbabilityMeasure (su3CollarInternalHaar L x₀ R) := by
  dsimp [su3CollarInternalHaar]; infer_instance

instance instIsProbabilityMeasureSu3CollarBoundaryHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    IsProbabilityMeasure (su3CollarBoundaryHaar L x₀ R) := by
  dsimp [su3CollarBoundaryHaar]; infer_instance

instance instIsProbabilityMeasureSu3CollarExternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    IsProbabilityMeasure (su3CollarExternalHaar L x₀ R) := by
  dsimp [su3CollarExternalHaar]; infer_instance

private lemma su3_collar_insertOnes_measurable
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measurable (fun p : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) ×
        (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
        (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) =>
      su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2) := by
  classical
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, su3CollarSplitCombine]
  by_cases ht : IsCubeTreeEdge x₀ (R + 2) x μ
  · simp [ht]
  · simp only [dif_neg ht]
    by_cases h_in : IsCollarInternalCubeLink x₀ R x μ
    · simp only [dif_pos h_in]
      exact (measurable_pi_apply ⟨⟨(x, μ), ht⟩, h_in⟩).comp measurable_fst
    · simp only [dif_neg h_in]
      by_cases h_cube : IsCubeLink x₀ (R + 2) x μ
      · simp only [dif_pos h_cube]
        exact (measurable_pi_apply ⟨⟨(x, μ), ht⟩, h_cube, h_in⟩).comp
          (measurable_fst.comp measurable_snd)
      · simp only [dif_neg h_cube]
        exact (measurable_pi_apply ⟨⟨(x, μ), ht⟩, h_cube⟩).comp
          (measurable_snd.comp measurable_snd)

/-! The collar insertion is already in the enlarged-cube tree gauge.  This is
the public same-object lemma used by the chart-restricted source.  It is
important that this is an identity of the actual Wilson carrier, rather than
an assumed coordinatewise translation of an arbitrary gauge-fixed fibre. -/
theorem su3_collar_insertOnes_eq_tree_gauge_fixed
    {L R : ℕ} [NeZero L] (hRL : R + 3 ≤ L) (x₀ : FourDimensionalTorusSite L)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    su3CubeTreeGaugeLinks x₀ (R + 2) (su3CollarInsertOnes x₀ R u_in u_col u_ext) =
      su3CollarInsertOnes x₀ R u_in u_col u_ext := by
  let links := su3CollarInsertOnes x₀ R u_in u_col u_ext
  let g := su3CubeTreeGauge x₀ (R + 2) links
  have hRL' : (R + 2) + 1 ≤ L := by omega
  have htree_one : ∀ x μ, IsCubeTreeEdge x₀ (R + 2) x μ → links x μ = 1 := by
    intro x μ hm
    dsimp [links, su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes]
    simp [hm]
  have hroot : g x₀ = 1 := su3_cube_tree_gauge_at_root hRL' x₀ links
  have hstep : ∀ (x : FourDimensionalTorusSite L) (μ : Fin 4),
      IsCubeTreeEdge x₀ (R + 2) x μ → g x = 1 → g (fourDimensionalShift x μ) = 1 := by
    intro x μ hm hgx
    have hf := su3_cube_tree_gauge_fixes_tree hRL' x₀ links hm
    have h1 : g x * links x μ * (g (fourDimensionalShift x μ))⁻¹ = 1 := hf
    rw [hgx, htree_one x μ hm, one_mul, one_mul] at h1
    calc g (fourDimensionalShift x μ)
        = ((g (fourDimensionalShift x μ))⁻¹)⁻¹ := (inv_inv _).symm
      _ = 1 := by rw [h1, inv_one]
  have hshift4 : ∀ (i₀ i₁ i₂ i₃ : ℕ) (μ : Fin 4),
      fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) μ =
        su3CubeSite x₀ (Function.update (cube4 i₀ i₁ i₂ i₃) μ (cube4 i₀ i₁ i₂ i₃ μ + 1)) := by
    intro i₀ i₁ i₂ i₃ μ
    ext α
    by_cases hα : α = μ
    · subst hα; simp [fourDimensionalShift, su3CubeSite, Nat.cast_add, add_assoc]
    · simp [fourDimensionalShift, su3CubeSite, hα]
  have hcube4 : ∀ i₀ i₁ i₂ i₃ : ℕ,
      i₀ ≤ R + 2 → i₁ ≤ R + 2 → i₂ ≤ R + 2 → i₃ ≤ R + 2 →
      g (su3CubeSite x₀ (cube4 i₀ i₁ i₂ i₃)) = 1 := by
    intro i₀ i₁ i₂ i₃ h0 h1 h2 h3
    have hi0 : g (su3CubeSite x₀ (cube4 i₀ 0 0 0)) = 1 := by
      induction i₀ with
      | zero =>
        have hz : su3CubeSite x₀ (cube4 0 0 0 0) = x₀ := by
          ext α; fin_cases α <;> simp [su3CubeSite, cube4]
        rw [hz]
        exact hroot
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 k 0 0 0)) 0 =
            su3CubeSite x₀ (cube4 (k + 1) 0 0 0) := by
          rw [hshift4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 0 ⟨k, 0, 0, 0, by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          Or.inl ⟨rfl, by omega, rfl, rfl, rfl⟩, rfl⟩ (ih (by omega))
    have hi1 : g (su3CubeSite x₀ (cube4 i₀ i₁ 0 0)) = 1 := by
      induction i₁ with
      | zero => exact hi0
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ k 0 0)) 1 =
            su3CubeSite x₀ (cube4 i₀ (k + 1) 0 0) := by
          rw [hshift4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 1 ⟨i₀, k, 0, 0, h0, by omega, Nat.zero_le _, Nat.zero_le _,
          Or.inr (Or.inl ⟨rfl, by omega, rfl, rfl⟩), rfl⟩ (ih (by omega))
    have hi2 : g (su3CubeSite x₀ (cube4 i₀ i₁ i₂ 0)) = 1 := by
      induction i₂ with
      | zero => exact hi1
      | succ k ih =>
        have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ k 0)) 2 =
            su3CubeSite x₀ (cube4 i₀ i₁ (k + 1) 0) := by
          rw [hshift4]; congr 1; ext α; fin_cases α <;> rfl
        rw [← hsh]
        exact hstep _ 2 ⟨i₀, i₁, k, 0, h0, h1, by omega, Nat.zero_le _,
          Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)), rfl⟩ (ih (by omega))
    induction i₃ with
    | zero => exact hi2
    | succ k ih =>
      have hsh : fourDimensionalShift (su3CubeSite x₀ (cube4 i₀ i₁ i₂ k)) 3 =
          su3CubeSite x₀ (cube4 i₀ i₁ i₂ (k + 1)) := by
        rw [hshift4]; congr 1; ext α; fin_cases α <;> rfl
      rw [← hsh]
      exact hstep _ 3 ⟨i₀, i₁, i₂, k, h0, h1, h2, by omega,
        Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)), rfl⟩ (ih (by omega))
  have hg_one : ∀ y : FourDimensionalTorusSite L, g y = 1 := by
    intro y
    by_cases hy : ∃ c : Fin 4 → Fin (R + 3), su3CubeSite x₀ (fun α => (c α).val) = y
    · rcases hy with ⟨c, rfl⟩
      have hsite : su3CubeSite x₀ (fun α => (c α).val) =
          su3CubeSite x₀ (cube4 (c 0).val (c 1).val (c 2).val (c 3).val) := by
        ext α; fin_cases α <;> rfl
      rw [hsite]
      exact hcube4 (c 0).val (c 1).val (c 2).val (c 3).val
        (Nat.lt_succ_iff.mp (c 0).isLt) (Nat.lt_succ_iff.mp (c 1).isLt)
        (Nat.lt_succ_iff.mp (c 2).isLt) (Nat.lt_succ_iff.mp (c 3).isLt)
    · dsimp [g, su3CubeTreeGauge]
      rw [dif_neg hy]
  funext x μ
  unfold su3CubeTreeGaugeLinks fourDimensionalGaugeTransform
  change g x * links x μ * (g (fourDimensionalShift x μ))⁻¹ = links x μ
  rw [hg_one x, hg_one (fourDimensionalShift x μ)]
  group

private lemma su3_collar_nonTree_haar_eq_map_split
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    su3CubeNonTreeHaar L x₀ (R + 2) =
      Measure.map
        (fun p : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) ×
            (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
            (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) =>
          su3CollarSplitCombine x₀ R p.1 p.2.1 p.2.2)
        ((su3CollarInternalHaar L x₀ R).prod
          ((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R))) := by
  classical
  let h1 : Measure SU3Matrix := (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)
  haveI : IsProbabilityMeasure h1 := by dsimp [h1]; infer_instance
  let P_in : SU3CubeNonTreeIndex L x₀ (R + 2) → Prop :=
    fun e => IsCollarInternalCubeLink x₀ R e.1.1 e.1.2
  let eqv1 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : SU3CubeNonTreeIndex L x₀ (R + 2) => SU3Matrix) P_in
  have h1_mp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : SU3CubeNonTreeIndex L x₀ (R + 2) => h1) P_in
  let RestIdx := {e : SU3CubeNonTreeIndex L x₀ (R + 2) // ¬ P_in e}
  let P_col : RestIdx → Prop := fun e => IsCubeLink x₀ (R + 2) e.1.1.1 e.1.1.2
  let eqv2 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RestIdx => SU3Matrix) P_col
  have h2_mp := measurePreserving_piEquivPiSubtypeProd (fun _ : RestIdx => h1) P_col
  let e_col : {e : RestIdx // P_col e} ≃ SU3CollarBoundaryNonTreeIndex L x₀ R :=
    { toFun := fun e => ⟨e.1.1, e.2, e.1.2⟩
      invFun := fun e => ⟨⟨e.1, e.2.2⟩, e.2.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let e_ext : {e : RestIdx // ¬ P_col e} ≃ SU3CollarExternalNonTreeIndex L x₀ R :=
    { toFun := fun e => ⟨e.1.1, e.2⟩
      invFun := fun e => ⟨⟨e.1, fun h_in => e.2 (isCollarInternalCubeLink_imp_isCubeLink h_in)⟩, e.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let m_col := MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix) e_col
  let m_ext := MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix) e_ext
  have hm_col :
      Measure.map m_col (Measure.pi fun _ : {e : RestIdx // P_col e} => h1) =
        su3CollarBoundaryHaar L x₀ R :=
    Measure.pi_map_piCongrLeft e_col _
  have hm_ext :
      Measure.map m_ext (Measure.pi fun _ : {e : RestIdx // ¬ P_col e} => h1) =
        su3CollarExternalHaar L x₀ R :=
    Measure.pi_map_piCongrLeft e_ext _
  have hRest_map :
      Measure.map (fun q => eqv2.symm (m_col.symm q.1, m_ext.symm q.2))
          ((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R)) =
        Measure.pi (fun _ : RestIdx => h1) := by
    rw [← hm_col, ← hm_ext, ← Measure.prod_map_map_eq m_col.measurable m_ext.measurable]
    have hprod_meas : Measurable (Prod.map m_col.symm m_ext.symm) :=
      m_col.symm.measurable.prodMap m_ext.symm.measurable
    rw [← Measure.map_map eqv2.symm.measurable hprod_meas]
    have hcomp :
        (fun q : ((SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
            (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)) =>
          eqv2.symm (m_col.symm q.1, m_ext.symm q.2)) ∘ Prod.map m_col m_ext =
          eqv2.symm := by
      funext q
      ext i
      simp
    have hmap_prod :
        Measure.map (fun q => eqv2.symm (m_col.symm q.1, m_ext.symm q.2))
            (Measure.map (Prod.map m_col m_ext)
              ((Measure.pi fun _ : {e : RestIdx // P_col e} => h1).prod
                (Measure.pi fun _ : {e : RestIdx // ¬ P_col e} => h1))) =
          Measure.map eqv2.symm
            ((Measure.pi fun _ : {e : RestIdx // P_col e} => h1).prod
              (Measure.pi fun _ : {e : RestIdx // ¬ P_col e} => h1)) := by
      rw [Measure.map_map (eqv2.symm.measurable.comp hprod_meas)
        (m_col.measurable.prodMap m_ext.measurable)]
      congr 1
    rw [Measure.map_map eqv2.symm.measurable hprod_meas]
    rw [← Measure.map_map (eqv2.symm.measurable.comp hprod_meas)
      (m_col.measurable.prodMap m_ext.measurable)] at *
    have h12 :
        Measure.map (Prod.map m_col.symm m_ext.symm)
            (Measure.map (Prod.map m_col m_ext)
              ((Measure.pi fun _ : {e : RestIdx // P_col e} => h1).prod
                (Measure.pi fun _ : {e : RestIdx // ¬ P_col e} => h1))) =
          (Measure.pi fun _ : {e : RestIdx // P_col e} => h1).prod
            (Measure.pi fun _ : {e : RestIdx // ¬ P_col e} => h1) := by
      rw [Measure.map_map hprod_meas (m_col.measurable.prodMap m_ext.measurable)]
      have hid : Prod.map m_col.symm m_ext.symm ∘ Prod.map m_col m_ext = id := by
        funext ⟨a, b⟩; simp
      rw [hid, Measure.map_id]
    calc Measure.map eqv2.symm
          (Measure.map (Prod.map m_col.symm m_ext.symm)
            (Measure.map (Prod.map m_col m_ext)
              ((Measure.pi fun _ : {e : RestIdx // P_col e} => h1).prod
                (Measure.pi fun _ : {e : RestIdx // ¬ P_col e} => h1))))
        = Measure.map eqv2.symm
            ((Measure.pi fun _ : {e : RestIdx // P_col e} => h1).prod
              (Measure.pi fun _ : {e : RestIdx // ¬ P_col e} => h1)) := by rw [h12]
      _ = Measure.pi (fun _ : RestIdx => h1) := h2_mp.symm.map_eq
  let g_rest : (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
      (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) → (RestIdx → SU3Matrix) :=
    fun q => eqv2.symm (m_col.symm q.1, m_ext.symm q.2)
  have hg_rest_meas : Measurable g_rest :=
    eqv2.symm.measurable.comp (m_col.symm.measurable.prodMap m_ext.symm.measurable)
  have hFull_map :
      Measure.map (Prod.map (id : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → _) g_rest)
          ((su3CollarInternalHaar L x₀ R).prod
            ((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R))) =
        (su3CollarInternalHaar L x₀ R).prod (Measure.pi fun _ : RestIdx => h1) := by
    rw [← hRest_map, ← Measure.prod_map_map_eq measurable_id hg_rest_meas, Measure.map_id]
  have heq1 :
      su3CubeNonTreeHaar L x₀ (R + 2) =
        Measure.map eqv1.symm
          ((su3CollarInternalHaar L x₀ R).prod (Measure.pi fun _ : RestIdx => h1)) :=
    h1_mp.symm.map_eq.symm
  rw [heq1, ← hFull_map,
    Measure.map_map eqv1.symm.measurable (measurable_id.prodMap hg_rest_meas)]
  congr 1
  funext ⟨u_in, u_col, u_ext⟩
  ext e
  dsimp [Function.comp, su3CollarSplitCombine, eqv1, eqv2, g_rest, m_col, m_ext, e_col, e_ext]
  by_cases h_in : P_in e
  · simp [h_in]
  · simp only [dif_neg h_in, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h_in, ↓reduceDIte]
    by_cases h_cube : P_col ⟨e, h_in⟩
    · simp [P_col] at h_cube
      simp [h_cube]
    · simp [P_col] at h_cube
      simp [h_cube]

/-- Normalized conditional expectation under the full maximal-tree-gauge Wilson weight given
`(u_col, u_ext)`. -/
noncomputable def su3CollarFullCondExp
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) : ℝ :=
  (∫ u_in, F u_in *
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R)) /
    (∫ u_in,
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R))

/-- Internal-only conditional partition function `Z_in(u_col)` integrating `exp (-S_in(u_in, u_col))`
over `su3CollarInternalHaar L x₀ R`. -/
noncomputable def su3CollarInPartition
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) : ℝ :=
  ∫ u_in,
    Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
    ∂(su3CollarInternalHaar L x₀ R)

/-- Normalized conditional expectation with `u_ext` cancelled (`S_in` only, preserving exact
interacting collar terms `u_col` and normalized Haar measure `su3CollarInternalHaar`). -/
noncomputable def su3CollarInCondExp
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) : ℝ :=
  (∫ u_in, F u_in *
      Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
      ∂(su3CollarInternalHaar L x₀ R)) /
    su3CollarInPartition L x₀ R β u_col

/-- **Exponential cancellation in normalized conditional expectations:**
for every `u_col`, every `u_ext`, and every `F`, the exterior Boltzmann factor `exp (- S_rest)`
cancels identically between numerator and denominator, yielding `su3CollarFullCondExp = su3CollarInCondExp`. -/
theorem su3_collar_conditional_exp_cancellation
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) :
    su3CollarFullCondExp L x₀ R β u_col u_ext F =
      su3CollarInCondExp L x₀ R β u_col F := by
  unfold su3CollarFullCondExp su3CollarInCondExp su3CollarInPartition
  let c : ℝ := Real.exp (-(su3CollarRestAction L x₀ R
    (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hnum :
      (fun u_in => F u_in * Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) =
      (fun u_in => (F u_in * Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))) * c) := by
    funext u_in
    rw [su3_collar_action_split L x₀ R, neg_add, Real.exp_add,
      su3_collar_inAction_indep_ext L x₀ R u_in u_col u_ext (fun _ => 1) β,
      su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
    ring
  have hden :
      (fun u_in => Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) =
      (fun u_in => Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)) * c) := by
    funext u_in
    rw [su3_collar_action_split L x₀ R, neg_add, Real.exp_add,
      su3_collar_inAction_indep_ext L x₀ R u_in u_col u_ext (fun _ => 1) β,
      su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
  rw [hnum, hden, integral_mul_const, integral_mul_const, mul_div_mul_right _ _ hc_ne]

/-- **Unconditional Gibbs tower factorization under `su3FiniteWilsonProbability`:**
for any bounded measurable observable `F` of internal maximal-tree-gauge coordinates, its literal
`su3FiniteWilsonProbability` expectation equals the marginal expectation of `su3CollarInCondExp`. -/
theorem su3_collar_wilson_expectation_eq_marginal_condExp
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {β : ℝ} (hβ : 0 ≤ β)
    {F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ}
    (hF_meas : Measurable F) {M : ℝ} (hF_bnd : ∀ u_in, |F u_in| ≤ M) :
    (∫ links, F (fun e => su3CubeTreeGaugeLinks x₀ (R + 2) links e.1.1.1 e.1.1.2)
        ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L))) =
      (1 / su3WilsonPartition L β) *
        ∫ q : (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
            (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix),
          su3CollarInCondExp L x₀ R β q.1 F *
            (∫ u_in, Real.exp (-(fourDimensionalClassAction L su3ClassCost
              (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))
              ∂(su3CollarInternalHaar L x₀ R))
          ∂((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R)) := by
  let haarL : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    ((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
  let F_links : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => F (fun e => links e.1.1.1 e.1.1.2)
  have hF_links_meas : Measurable F_links := by
    refine hF_meas.comp (measurable_pi_lambda _ fun e => ?_)
    exact (measurable_pi_apply e.1.1.2).comp (measurable_pi_apply e.1.1.1)
  have hg_meas : Measurable (su3CubeTreeGaugeLinks (L := L) x₀ (R + 2)) :=
    su3_cube_tree_gauge_transform_measurable L x₀ (R + 2)
  change (∫ links, F_links (su3CubeTreeGaugeLinks x₀ (R + 2) links)
      ∂(haarL.tilted (fun links => -(fourDimensionalClassAction L su3ClassCost links β)))) = _
  rw [MeasureTheory.integral_tilted]
  have hZ : (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) ∂haarL) =
      su3WilsonPartition L β := rfl
  simp_rw [smul_eq_mul, hZ]
  have hpt :
      (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        (Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) / su3WilsonPartition L β) *
          F_links (su3CubeTreeGaugeLinks x₀ (R + 2) links)) =
      (fun links => (1 / su3WilsonPartition L β) *
        (F_links (su3CubeTreeGaugeLinks x₀ (R + 2) links) *
          Real.exp (-(fourDimensionalClassAction L su3ClassCost
            (su3CubeTreeGaugeLinks x₀ (R + 2) links) β)))) := by
    funext links
    have hinv := four_dimensional_class_action_gauge_invariant L su3ClassCost
      su3_class_cost_conj_invariant (su3CubeTreeGauge x₀ (R + 2) links) links β
    change _ = (1 / su3WilsonPartition L β) * (F_links (su3CubeTreeGaugeLinks x₀ (R + 2) links) *
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ (R + 2) links) links) β)))
    rw [hinv]
    ring
  rw [hpt, integral_const_mul]
  congr 1
  let G_links : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => F_links links * Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
  have hG_meas : Measurable G_links :=
    hF_links_meas.mul (su3_four_dimensional_class_action_measurable L β)
  have hRL' : (R + 2) + 1 ≤ L := by omega
  rw [← integral_map hg_meas.aemeasurable hG_meas.aestronglyMeasurable,
    su3_cube_tree_gauge_links_haar_factorization L hRL' x₀,
    integral_map (su3_cube_tree_gauge_insertOnes_measurable L x₀ (R + 2)).aemeasurable
      hG_meas.aestronglyMeasurable,
    su3_collar_nonTree_haar_eq_map_split L x₀ R]
  let split_fn :
      (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) ×
      (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
      (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) →
      (SU3CubeNonTreeIndex L x₀ (R + 2) → SU3Matrix) :=
    fun p => su3CollarSplitCombine x₀ R p.1 p.2.1 p.2.2
  have hsplit_meas : Measurable split_fn := by
    classical
    refine measurable_pi_lambda _ fun e => ?_
    dsimp [split_fn, su3CollarSplitCombine]
    by_cases h_in : IsCollarInternalCubeLink x₀ R e.1.1 e.1.2
    · simp only [dif_pos h_in]; exact (measurable_pi_apply ⟨e, h_in⟩).comp measurable_fst
    · simp only [dif_neg h_in]
      by_cases h_cube : IsCubeLink x₀ (R + 2) e.1.1 e.1.2
      · simp only [dif_pos h_cube]
        exact (measurable_pi_apply ⟨e, h_cube, h_in⟩).comp (measurable_fst.comp measurable_snd)
      · simp only [dif_neg h_cube]
        exact (measurable_pi_apply ⟨e, h_cube⟩).comp (measurable_snd.comp measurable_snd)
  rw [integral_map hsplit_meas.aemeasurable
    (hG_meas.comp (su3_cube_tree_gauge_insertOnes_measurable L x₀ (R + 2))).aestronglyMeasurable]
  have hG_prod_int :
      Integrable (fun p : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) ×
          (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
          (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) =>
        G_links (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2))
        ((su3CollarInternalHaar L x₀ R).prod
          ((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R))) := by
    refine Integrable.of_bound
      ((hG_meas.comp (su3_collar_insertOnes_measurable L x₀ R)).aestronglyMeasurable) (max M 0) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp [G_links, F_links]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (su3_wilson_weight_bounded L β hβ _).1]
    have hF1 : |F (fun e => su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2 e.1.1.1 e.1.1.2)| ≤ max M 0 :=
      (hF_bnd _).trans (le_max_left M 0)
    have hW1 := (su3_wilson_weight_bounded L β hβ (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2)).2
    nlinarith [abs_nonneg (F (fun e => su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2 e.1.1.1 e.1.1.2)),
      (su3_wilson_weight_bounded L β hβ (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2)).1]
  change (∫ p, G_links (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2)
      ∂((su3CollarInternalHaar L x₀ R).prod
        ((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R)))) = _
  rw [MeasureTheory.integral_prod_symm _ hG_prod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hF_in_eq :
      ∀ u_in, F_links (su3CollarInsertOnes x₀ R u_in q.1 q.2) = F u_in := by
    intro u_in
    dsimp [F_links]
    congr 1
    funext e
    dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, su3CollarSplitCombine]
    simp [e.1.2, e.2]
  have hnum_eq :
      (∫ u_in, G_links (su3CollarInsertOnes x₀ R u_in q.1 q.2)
          ∂(su3CollarInternalHaar L x₀ R)) =
        ∫ u_in, F u_in * Real.exp (-(fourDimensionalClassAction L su3ClassCost
          (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))
          ∂(su3CollarInternalHaar L x₀ R) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_in => ?_)
    dsimp [G_links]
    rw [hF_in_eq u_in]
  rw [hnum_eq, ← su3_collar_conditional_exp_cancellation L x₀ R β q.1 q.2 F]
  unfold su3CollarFullCondExp
  have hZ_pos :
      0 < ∫ u_in, Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))
        ∂(su3CollarInternalHaar L x₀ R) := by
    have hact_le : ∀ u_in,
        Real.exp (-(12 * β * (L ^ 4 : ℝ))) ≤
          Real.exp (-(fourDimensionalClassAction L su3ClassCost
            (su3CollarInsertOnes x₀ R u_in q.1 q.2) β)) := by
      intro u_in
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have hb := (four_dimensional_class_action_bounds L su3ClassCost su3_class_cost_bounds
        (su3CollarInsertOnes x₀ R u_in q.1 q.2) β hβ).2
      simpa [su3_four_dimensional_plaquette_set_card, mul_assoc, mul_comm, mul_left_comm] using
        hb.trans_eq (by ring)
    have hlow :
        Real.exp (-(12 * β * (L ^ 4 : ℝ))) ≤
          ∫ u_in, Real.exp (-(fourDimensionalClassAction L su3ClassCost
            (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))
            ∂(su3CollarInternalHaar L x₀ R) := by
      have hint_w :
          Integrable (fun u_in => Real.exp (-(fourDimensionalClassAction L su3ClassCost
            (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))) (su3CollarInternalHaar L x₀ R) := by
        refine Integrable.of_bound
          ((su3_four_dimensional_class_action_measurable L β).comp
            ((su3_collar_insertOnes_measurable L x₀ R).comp
              (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun u_in => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (su3_wilson_weight_bounded L β hβ _).1]
        exact (su3_wilson_weight_bounded L β hβ _).2
      calc Real.exp (-(12 * β * (L ^ 4 : ℝ)))
          = ∫ _u_in, Real.exp (-(12 * β * (L ^ 4 : ℝ))) ∂(su3CollarInternalHaar L x₀ R) := by
              rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ u_in, Real.exp (-(fourDimensionalClassAction L su3ClassCost
              (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))
              ∂(su3CollarInternalHaar L x₀ R) :=
            integral_mono (integrable_const _) hint_w hact_le
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  rw [div_mul_cancel₀ _ hZ_pos.ne']

end CollarLinkAndPlaquettePartition

section CollarSmallFieldEvent

/-- Pointwise link predicate defining the Gaussian-scale collar small-field neighborhood at
radius `R + 2` (reusing `su3ExpChartHaarChangeOfVariables (1/6)` and `su3GaussianScaleRadius`). -/
def su3CollarSmallFieldLinkPred (R : ℕ) (β : ℝ) (U : SU3Matrix) : Prop :=
  let cov := su3ExpChartHaarChangeOfVariables (by norm_num : (0 : ℝ) < 1 / 6) le_rfl
  let r_G := su3GaussianScaleRadius (R + 2) β
  let v := su3LogCoords U
  U ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
  ‖su3ToOp (su3HermMatrix v)‖ ≤ r_G ∧
  |cov.density v / cov.density 0 - 1| ≤ su3JacobianQuadConst * r_G ^ 2 ∧
  |cov.density v / cov.density 0 - 1| ≤
    36960 * su3JacobianQuadConst * (R + 3 : ℝ) ^ 2 * (Real.log β / β) ∧
  |cov.density v - su3ExpChartHaarConst| ≤
    su3ExpChartHaarConst * su3JacobianQuadConst * r_G ^ 2

/-- Collar small-field event on `FourDimensionalGroupLinks SU3Matrix L` defined via the maximal-tree
gauge transform `su3CubeTreeGaugeLinks x₀ (R + 2)`. -/
def su3CollarSmallFieldEvent
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ∀ e : SU3CollarBoundaryNonTreeIndex L x₀ R,
    su3CollarSmallFieldLinkPred R β (su3CubeTreeGaugeLinks x₀ (R + 2) links e.1.1.1 e.1.1.2)}

/-- Collar small-field product event directly on the collar non-tree link space
`SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix`. -/
def su3CollarSmallFieldColSet
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ) :
    Set (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) :=
  Set.univ.pi fun _ => {U : SU3Matrix | su3CollarSmallFieldLinkPred R β U}

lemma su3CollarSmallFieldEvent_eq_preimage
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L) (x₀ : FourDimensionalTorusSite L) (β : ℝ)
    (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    su3CollarInsertOnes x₀ R u_in u_col u_ext ∈ su3CollarSmallFieldEvent L x₀ R β ↔
      u_col ∈ su3CollarSmallFieldColSet L x₀ R β := by
  simp only [su3CollarSmallFieldEvent, su3CollarSmallFieldColSet, Set.mem_setOf_eq,
    Set.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun e => ?_
  rw [su3_collar_insertOnes_eq_tree_gauge_fixed hRL x₀ u_in u_col u_ext]
  have he : su3CollarInsertOnes x₀ R u_in u_col u_ext e.1.1.1 e.1.1.2 = u_col e := by
    dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, su3CollarSplitCombine]
    simp [e.1.2, e.2.1, e.2.2]
  rw [he]

/-- **Unconditional marginal mass of the collar small-field event (`≥ 1 - δ`):**
for every even `L` with `R + 3 ≤ L`, `δ > 0`, and `su3GaussianCubeBeta (R + 2) δ ≤ β`, the literal
`su3FiniteWilsonProbability` assigns probability at least `1 - δ` to `su3CollarSmallFieldEvent`. -/
theorem su3_even_L_collar_small_field_prob
    (L : ℕ) [NeZero L] (hEven : Even L) {R : ℕ} (hRL : R + 3 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : su3GaussianCubeBeta (R + 2) δ ≤ β) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_gaussian_cube_beta_ge_one (R + 2) δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          (su3CollarSmallFieldEvent L x₀ R β))) := by
  have hprob := su3_even_L_cube_gaussian_scale_haar_and_activity_prob L hEven
    (by omega : (R + 2) + 1 ≤ L) x₀ hδ hβ
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β (by linarith [su3_gaussian_cube_beta_ge_one (R + 2) δ]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      {links |
        (∀ x μ, IsCubeLink x₀ (R + 2) x μ →
          let U := su3CubeTreeGaugeLinks x₀ (R + 2) links x μ
          let v := su3LogCoords U
          let cov := su3ExpChartHaarChangeOfVariables (by norm_num : (0 : ℝ) < 1 / 6) le_rfl
          let r_G := su3GaussianScaleRadius (R + 2) β
          U ∈ su3ClassCostBall ((1 : ℝ) / 6) ∧
          ‖su3ToOp (su3HermMatrix v)‖ ≤ r_G ∧
          |cov.density v / cov.density 0 - 1| ≤ su3JacobianQuadConst * r_G ^ 2 ∧
          |cov.density v / cov.density 0 - 1| ≤
            36960 * su3JacobianQuadConst * (R + 2 + 1 : ℝ) ^ 2 * (Real.log β / β) ∧
          |cov.density v - su3ExpChartHaarConst| ≤
            su3ExpChartHaarConst * su3JacobianQuadConst * r_G ^ 2) ∧
        |(∏ p ∈ su3CubePlaquetteSet L x₀ (R + 2), su3WilsonModel.plaquetteActivity L β p links) -
            Real.exp (-(su3CubeQuadAction L x₀ (R + 2) links β))| ≤
          6 * (R + 2 + 1 : ℝ) ^ 4 * β *
            (su3FourFactorProdConst (su3GaussianScaleRadius (R + 2) β) *
              su3GaussianScaleRadius (R + 2) β ^ 3)} ⊆
      su3CollarSmallFieldEvent L x₀ R β := by
    intro links hlinks e
    have hlink := hlinks.1 e.1.1.1 e.1.1.2 e.2.1
    simpa [su3CollarSmallFieldLinkPred, show (R + 2 + 1 : ℝ) = (R + 3 : ℝ) by ring] using hlink
  exact hprob.trans (measureReal_mono hsub (measure_ne_top μ _))

-/

end CollarLinkAndPlaquettePartition

end RequestProject.YangMills
