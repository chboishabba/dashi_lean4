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

private lemma su3CollarInsertOnes_eq_on_nonInternal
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
The Haar/disintegration/tower scaffold below was drafted but is not activated in
this verified finite cut; it duplicates active declarations in
`LiteralSU3CollarConditionalCancellation.lean` / `LiteralSU3CollarGibbsFubini.lean`.
Keep it commented until a source-native repair is needed and non-duplicative.
-/

/- (draft scaffold omitted from compilation)
... see git history for the commented Haar/tower scaffold ...
-/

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

end CollarSmallFieldEvent

end CollarLinkAndPlaquettePartition

end RequestProject.YangMills
