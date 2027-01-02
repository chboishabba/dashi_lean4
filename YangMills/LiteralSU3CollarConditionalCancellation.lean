import YangMills.LiteralSU3CollarGaussianConditional

/-!
# Literal SU(3) collar conditional normalization

## Source Attribution

The finite Wilson factorization follows the literal Wilson action and
maximal-tree decomposition used by Wilson (DOI `10.1103/PhysRevD.10.2445`)
and Osterwalder--Seiler (DOI `10.1016/0003-4916(78)90039-8`).  The declarations
below are a DASHI formal reconstruction on the already verified finite
`SU3Matrix` carrier; they do not assert a continuum or renormalization-group
estimate.

The shared object is the normalized conditional expectation of a bounded
internal tree-gauge observable at fixed collar and exterior non-tree fields.
The exact action split makes the exterior factor cancel from numerator and
denominator.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

noncomputable def su3CollarInternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

noncomputable def su3CollarBoundaryHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

noncomputable def su3CollarExternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

theorem su3_cube_tree_gauge_insertOnes_measurable
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measurable (su3CubeTreeGaugeInsertOnes (L := L) x₀ R) := by
  classical
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  by_cases h : IsCubeTreeEdge x₀ R x μ
  · simp [su3CubeTreeGaugeInsertOnes, h]
  · simp only [su3CubeTreeGaugeInsertOnes, dif_neg h]
    exact measurable_pi_apply (⟨(x, μ), h⟩ : SU3CubeNonTreeIndex L x₀ R)

theorem su3_collar_insertOnes_measurable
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
      exact (measurable_pi_apply
        (⟨⟨(x, μ), ht⟩, h_in⟩ : SU3CollarInternalNonTreeIndex L x₀ R)).comp
        measurable_fst
    · simp only [dif_neg h_in]
      by_cases h_cube : IsCubeLink x₀ (R + 2) x μ
      · simp only [dif_pos h_cube]
        exact (measurable_pi_apply
          (⟨⟨(x, μ), ht⟩, h_cube, h_in⟩ : SU3CollarBoundaryNonTreeIndex L x₀ R)).comp
          (measurable_fst.comp measurable_snd)
      · simp only [dif_neg h_cube]
        exact (measurable_pi_apply
          (⟨⟨(x, μ), ht⟩, h_cube⟩ : SU3CollarExternalNonTreeIndex L x₀ R)).comp
          (measurable_snd.comp measurable_snd)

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

theorem su3_collar_nonTree_haar_eq_map_split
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
    Measure.pi_map_piCongrLeft e_col (fun _ => h1)
  have hm_ext :
      Measure.map m_ext (Measure.pi fun _ : {e : RestIdx // ¬ P_col e} => h1) =
        su3CollarExternalHaar L x₀ R :=
    Measure.pi_map_piCongrLeft e_ext (fun _ => h1)
  have hRest_map :
      Measure.map (eqv2.symm ∘ Prod.map m_col.symm m_ext.symm)
          ((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R)) =
        Measure.pi (fun _ : RestIdx => h1) := by
    rw [← hm_col, ← hm_ext, Measure.map_prod_map _ _ m_col.measurable m_ext.measurable]
    have hprod_meas : Measurable (Prod.map m_col.symm m_ext.symm) :=
      m_col.symm.measurable.prodMap m_ext.symm.measurable
    rw [← Measure.map_map eqv2.symm.measurable hprod_meas]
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
    eqv2.symm ∘ Prod.map m_col.symm m_ext.symm
  have hg_rest_meas : Measurable g_rest :=
    eqv2.symm.measurable.comp (m_col.symm.measurable.prodMap m_ext.symm.measurable)
  haveI : IsProbabilityMeasure (su3CollarInternalHaar L x₀ R) := by
    dsimp [su3CollarInternalHaar]; infer_instance
  haveI : IsProbabilityMeasure (su3CollarBoundaryHaar L x₀ R) := by
    dsimp [su3CollarBoundaryHaar]; infer_instance
  haveI : IsProbabilityMeasure (su3CollarExternalHaar L x₀ R) := by
    dsimp [su3CollarExternalHaar]; infer_instance
  have hFull_map :
      Measure.map (Prod.map (id : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → _) g_rest)
          ((su3CollarInternalHaar L x₀ R).prod
            ((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R))) =
        (su3CollarInternalHaar L x₀ R).prod (Measure.pi fun _ : RestIdx => h1) := by
    rw [← hRest_map, ← Measure.map_prod_map _ _ measurable_id hg_rest_meas, Measure.map_id]
  have heq1 :
      su3CubeNonTreeHaar L x₀ (R + 2) =
        Measure.map eqv1.symm
          ((su3CollarInternalHaar L x₀ R).prod (Measure.pi fun _ : RestIdx => h1)) :=
    h1_mp.symm.map_eq.symm
  rw [heq1, ← hFull_map,
    Measure.map_map eqv1.symm.measurable (measurable_id.prodMap hg_rest_meas)]
  congr 1

def su3CollarFullConditionalExpectation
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

def su3CollarInternalPartition
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) : ℝ :=
  ∫ u_in,
    Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
    ∂(su3CollarInternalHaar L x₀ R)

def su3CollarInternalConditionalExpectation
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) : ℝ :=
  (∫ u_in, F u_in *
      Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
      ∂(su3CollarInternalHaar L x₀ R)) /
    su3CollarInternalPartition L x₀ R β u_col

private theorem measurable_su3CollarInsertOnes_internal
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      su3CollarInsertOnes x₀ R u_in u_col u_ext) := by
  classical
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  dsimp [su3CollarInsertOnes, su3CubeTreeGaugeInsertOnes, su3CollarSplitCombine]
  by_cases ht : IsCubeTreeEdge x₀ (R + 2) x μ
  · simp [ht]
  · simp only [dif_neg ht]
    by_cases h_in : IsCollarInternalCubeLink x₀ R x μ
    · simp only [dif_pos h_in]
      let i : SU3CollarInternalNonTreeIndex L x₀ R := ⟨⟨(x, μ), ht⟩, h_in⟩
      exact measurable_pi_apply i
    · simp only [dif_neg h_in]
      by_cases h_cube : IsCubeLink x₀ (R + 2) x μ
      · simp only [dif_pos h_cube]
        exact measurable_const
      · simp only [dif_neg h_cube]
        exact measurable_const

/-! Public export for chart-restricted downstream consumers.  The internal
assembly is measurable because every link coordinate is either a constant or
one coordinate projection from the relevant product Haar fibre. -/
theorem measurable_su3CollarInsertOnes_internal_public
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      su3CollarInsertOnes x₀ R u_in u_col u_ext) := by
  exact measurable_su3CollarInsertOnes_internal L x₀ R u_col u_ext

private theorem measurable_su3CollarPlaquette_internal
    (L : ℕ) (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      fourDimensionalPlaquette (su3CollarInsertOnes x₀ R u_in u_col u_ext)
        p.1 p.2.1 p.2.2) := by
  have hlink : Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      su3CollarInsertOnes x₀ R u_in u_col u_ext) :=
    measurable_su3CollarInsertOnes_internal L x₀ R u_col u_ext
  have heval : ∀ (x : FourDimensionalTorusSite L) (μ : Fin 4),
      Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) x μ) := by
    intro x μ
    exact (measurable_pi_apply μ).comp ((measurable_pi_apply x).comp hlink)
  unfold fourDimensionalPlaquette
  exact (((heval p.1 p.2.1).mul
    (heval (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
    (heval (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul
    (heval p.1 p.2.2).inv

private theorem measurable_su3CollarInAction_internal
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    Measurable (fun u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix =>
      su3CollarInAction L x₀ R (su3CollarInsertOnes x₀ R u_in u_col u_ext) β) := by
  unfold su3CollarInAction su3CubeAction
  refine (Finset.measurable_sum (su3CubePlaquetteSet L x₀ (R + 2))
    (fun p _ => ?_)).const_mul β
  exact su3_class_cost_measurable.comp
    (measurable_su3CollarPlaquette_internal L x₀ R u_col u_ext p)

theorem su3_collar_internal_partition_pos
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) :
    0 < su3CollarInternalPartition L x₀ R β u_col := by
  let μ : Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
    su3CollarInternalHaar L x₀ R
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u_in => Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ, su3CollarInternalHaar]
    infer_instance
  have hw_meas : Measurable w := by
    dsimp [w]
    exact Real.measurable_exp.comp
      (measurable_su3CollarInAction_internal L x₀ R β u_col (fun _ => 1)).neg
  have hw_nonneg : ∀ u_in, 0 ≤ w u_in := fun u_in => (Real.exp_pos _).le
  have hw_le_one : ∀ u_in, w u_in ≤ 1 := by
    intro u_in
    dsimp [w]
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (su3CollarInAction_nonneg L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) hβ)
  have hw_int : Integrable w μ := by
    refine Integrable.of_bound hw_meas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall (fun u_in => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg u_in)]
      exact hw_le_one u_in)
  have hsupport : Function.support w = Set.univ := by
    ext u_in
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.exp_ne_zero _)
  unfold su3CollarInternalPartition
  change 0 < ∫ u_in, w u_in ∂μ
  rw [integral_pos_iff_support_of_nonneg hw_nonneg hw_int, hsupport]
  simp

theorem su3_collar_full_conditional_denominator_pos
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    0 < ∫ u_in,
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R) := by
  let c : ℝ := Real.exp (-(su3CollarRestAction L x₀ R
    (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
  have hc_pos : 0 < c := Real.exp_pos _
  have hden :
      (fun u_in => Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) =
      (fun u_in => Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)) * c) := by
    funext u_in
    rw [su3_collar_action_split L x₀ R, neg_add, Real.exp_add,
      su3_collar_inAction_indep_ext L x₀ R u_in u_col u_ext (fun _ => 1) β,
      su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
  rw [hden, integral_mul_const]
  have hpart := su3_collar_internal_partition_pos L x₀ R β hβ u_col
  dsimp [su3CollarInternalPartition] at hpart
  exact mul_pos hpart hc_pos

theorem su3_collar_full_conditional_denominator_ne
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :
    (∫ u_in,
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R)) ≠ 0 :=
  ne_of_gt (su3_collar_full_conditional_denominator_pos L x₀ R β hβ u_col u_ext)

theorem su3_collar_conditional_expectation_cancel_exterior
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) :
    su3CollarFullConditionalExpectation L x₀ R β u_col u_ext F =
      su3CollarInternalConditionalExpectation L x₀ R β u_col F := by
  unfold su3CollarFullConditionalExpectation
    su3CollarInternalConditionalExpectation su3CollarInternalPartition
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
  rw [hnum, hden, integral_mul_const, integral_mul_const,
    mul_div_mul_right _ _ hc_ne]

end RequestProject.YangMills
