import Mathlib
import YangMills.CompactGroupWilsonClusteringCore
import YangMills.NativeSU2WilsonMarkedComponentFactorization

/-!
# Marked-Component Factorization and Geometric Polymer Charge Bound for Compact-Group Wilson Models

This module proves the two-replica marked-component integral factorization,
safe-complement resummation, local-allocation majorant, and geometric shell-charge
bound for any `M : CompactGroupWilsonModel`, reusing the pure finite-plaquette
combinatorics (`nativeReplicaComponentFiber`, `nativeReplicaFiberDomain`,
`nativeReplicaLocalAllocations`, `nativePlaquetteComponentBoundary`, etc.) from
`NativeSU2WilsonMarkedComponentFactorization`.

## Source attribution

- Wilson lattice gauge action and plaquette observable:
  K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974), 2445–2459,
  DOI: `10.1103/PhysRevD.10.2445`.
- Cluster/polymer expansion and boundary estimates for small-coupling lattice gauge theory:
  T. Bałaban, *Renormalization Group Approach to Lattice Gauge Field Theories.
  II. Cluster Expansions*, Commun. Math. Phys. 116 (1988), 1–22,
  DOI: `10.1007/BF01239022`.
- The generic `CompactGroupWilsonModel` proofs below are DASHI formalizations.
-/

namespace RequestProject.YangMills

open MeasureTheory
open ProbabilityTheory
open Classical

noncomputable section

namespace CompactGroupWilsonModel

variable (M : CompactGroupWilsonModel)

/-! ### Safe-complement restricted partition bounds -/

theorem mayer_subset_sum_eq_plaquette_activity_product {L : ℕ} [NeZero L]
    (β : ℝ) (F : Finset (NativePlaquetteIndex L)) (links : M.Links L) :
    (∑ E ∈ F.powerset, ∏ r ∈ E, M.mayerActivity L β r links) =
      ∏ r ∈ F, M.plaquetteActivity L β r links := by
  have hfac : ∀ r ∈ F, M.plaquetteActivity L β r links = M.mayerActivity L β r links + 1 :=
    fun r _ => by unfold mayerActivity; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.prod_const_one, mul_one]

theorem mayerActivity_measurable {L : ℕ} [NeZero L] (β : ℝ) (r : NativePlaquetteIndex L) :
    Measurable (fun links : M.Links L => M.mayerActivity L β r links) := by
  unfold mayerActivity plaquetteActivity
  exact ((Real.continuous_exp.comp
    (continuous_const.mul (M.plaquetteObservable_continuous r)).neg).sub
      continuous_const).measurable

theorem mayerProductOnLinks_measurable {L : ℕ} [NeZero L] (β : ℝ)
    (S : Finset (NativePlaquetteIndex L)) :
    Measurable (fun links : M.Links L => ∏ r ∈ S, M.mayerActivity L β r links) :=
  Finset.measurable_fun_prod S fun r _ => M.mayerActivity_measurable β r

theorem mayerProductOnLinks_integrable {L : ℕ} [NeZero L] (β : ℝ)
    (S : Finset (NativePlaquetteIndex L)) :
    Integrable (fun links : M.Links L => ∏ r ∈ S, M.mayerActivity L β r links)
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)) := by
  have harg : 0 ≤ |β| * 2 := mul_nonneg (abs_nonneg β) (by norm_num)
  refine Integrable.of_bound (M.mayerProductOnLinks_measurable β S).aestronglyMeasurable
    ((Real.exp (|β| * 2) - 1) ^ S.card) (Filter.Eventually.of_forall fun links => ?_)
  rw [Real.norm_eq_abs]
  exact M.mayer_product_abs_le L β S links

theorem mayer_subset_integral_sum_eq_restricted_activity_integral {L : ℕ} [NeZero L]
    (β : ℝ) (F : Finset (NativePlaquetteIndex L)) :
    (∑ E ∈ F.powerset, ∫ links : M.Links L, ∏ r ∈ E, M.mayerActivity L β r links ∂
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) =
      ∫ links : M.Links L, ∏ r ∈ F, M.plaquetteActivity L β r links ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)) := by
  rw [← MeasureTheory.integral_finset_sum F.powerset
    (fun E _ => M.mayerProductOnLinks_integrable β E)]
  apply integral_congr_ae
  filter_upwards with links
  exact M.mayer_subset_sum_eq_plaquette_activity_product β F links

theorem restricted_activity_integral_le_boundary_mul_partition {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (F : Finset (NativePlaquetteIndex L)) (hF : F ⊆ nativePlaquetteSet L) :
    (∫ links : M.Links L, (∏ r ∈ F, M.plaquetteActivity L β r links) ∂
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ≤
      Real.exp (2 * β * ((nativePlaquetteSet L \ F).card : ℝ)) * M.partition L β := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  let B := nativePlaquetteSet L \ F
  let c : ℝ := Real.exp (-(2 * β * (B.card : ℝ)))
  have hcover : B ∪ F = nativePlaquetteSet L := Finset.sdiff_union_of_subset hF
  have hdis : Disjoint B F := Finset.sdiff_disjoint
  have hMeasF : Measurable (fun links : M.Links L => ∏ p ∈ F, M.plaquetteActivity L β p links) := by
    refine Finset.measurable_fun_prod F fun p _ => ?_
    unfold plaquetteActivity
    exact (Real.continuous_exp.comp
      (continuous_const.mul (M.plaquetteObservable_continuous p)).neg).measurable
  have hIntF : Integrable (fun links : M.Links L => ∏ p ∈ F, M.plaquetteActivity L β p links) μ := by
    refine Integrable.of_bound hMeasF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun links => ?_)
    have hprod_pos : 0 < ∏ p ∈ F, M.plaquetteActivity L β p links :=
      Finset.prod_pos fun p _ => Real.exp_pos _
    have hprod_le : (∏ p ∈ F, M.plaquetteActivity L β p links) ≤ 1 := by
      calc
        ∏ p ∈ F, M.plaquetteActivity L β p links ≤ ∏ _p ∈ F, (1 : ℝ) := by
          refine Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) fun p _ => ?_
          unfold plaquetteActivity
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hβ (M.plaquetteObservable_bounds p links).1))
        _ = 1 := Finset.prod_const_one
    rw [Real.norm_eq_abs, abs_of_pos hprod_pos]
    exact hprod_le
  have hpoint : ∀ links : M.Links L,
      c * (∏ p ∈ F, M.plaquetteActivity L β p links) ≤ M.weight L β links := fun links => by
    have hprodB : c ≤ ∏ p ∈ B, M.plaquetteActivity L β p links := by
      calc
        c = ∏ _p ∈ B, Real.exp (-(2 * β)) := by
          dsimp [c]
          rw [Finset.prod_const, ← Real.exp_nsmul]
          congr 1; simp only [nsmul_eq_mul]; ring
        _ ≤ ∏ p ∈ B, M.plaquetteActivity L β p links := by
          refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => ?_
          unfold plaquetteActivity
          exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (M.plaquetteObservable_bounds p links).2 hβ])
    have hprodF : 0 ≤ ∏ p ∈ F, M.plaquetteActivity L β p links :=
      Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hprodB hprodF
    rw [mul_comm (∏ p ∈ F, M.plaquetteActivity L β p links) c,
      mul_comm (∏ p ∈ F, M.plaquetteActivity L β p links)
        (∏ p ∈ B, M.plaquetteActivity L β p links),
      ← Finset.prod_union hdis, hcover, ← M.weight_eq_plaquette_activity_product] at hmul
    exact hmul
  have hmulInt : (∫ links : M.Links L, c * (∏ p ∈ F, M.plaquetteActivity L β p links) ∂μ) ≤
      M.partition L β :=
    integral_mono_ae (hIntF.const_mul c) (M.weight_integrable L β hβ) (Filter.Eventually.of_forall hpoint)
  have hcpos : 0 < c := Real.exp_pos _
  have hmulInt' : c * (∫ links : M.Links L, (∏ p ∈ F, M.plaquetteActivity L β p links) ∂μ) ≤
      M.partition L β := by
    simpa [integral_const_mul] using hmulInt
  have hinv : c⁻¹ = Real.exp (2 * β * (B.card : ℝ)) := by
    dsimp [c]; rw [Real.exp_neg, inv_inv]
  calc
    (∫ links : M.Links L, (∏ p ∈ F, M.plaquetteActivity L β p links) ∂μ) =
        c⁻¹ * (c * (∫ links : M.Links L, (∏ p ∈ F, M.plaquetteActivity L β p links) ∂μ)) := by
      field_simp
    _ ≤ c⁻¹ * M.partition L β := mul_le_mul_of_nonneg_left hmulInt' (inv_pos.mpr hcpos).le
    _ = Real.exp (2 * β * (B.card : ℝ)) * M.partition L β := by rw [hinv]

/-! ### Uniform marked-term factorization on a connected replica pair -/

def markedLocalFactor {L : ℕ} (β : ℝ) (m : M.Links L → ℝ)
    (C S : Finset (NativePlaquetteIndex L)) (links : M.Links L) : ℝ :=
  m links * ∏ r ∈ S ∩ C, M.mayerActivity L β r links

def markedOutsideFactor {L : ℕ} (β : ℝ)
    (C S : Finset (NativePlaquetteIndex L)) (links : M.Links L) : ℝ :=
  ∏ r ∈ S \ C, M.mayerActivity L β r links

private theorem mayerProductOnLinks_agree {L : ℕ} (β : ℝ)
    (S : Finset (NativePlaquetteIndex L))
    (A : Finset (NativeTorusSite L × Fin 4))
    (hSA : S.biUnion nativePlaquetteSupport ⊆ A)
    (u v : M.Links L) (huv : ∀ z ∈ A, u z.1 z.2 = v z.1 z.2) :
    (∏ r ∈ S, M.mayerActivity L β r u) = ∏ r ∈ S, M.mayerActivity L β r v :=
  M.mayer_product_congr_of_agree_on_support β S u v fun x μ hxm => huv (x, μ) (hSA hxm)

theorem markedTerm_integrable {L : ℕ} [NeZero L] (β : ℝ)
    (m1 m2 : M.Links L → ℝ)
    (hm1Meas : Measurable m1) (hm2Meas : Measurable m2)
    {K1 K2 : ℝ} (hm1B : ∀ u, |m1 u| ≤ K1) (hm2B : ∀ u, |m2 u| ≤ K2)
    (Su Sv : Finset (NativePlaquetteIndex L)) :
    Integrable
      (fun uv : M.Links L × M.Links L =>
        m1 uv.1 * m2 uv.2 *
          (∏ r ∈ Su, M.mayerActivity L β r uv.1) *
          (∏ r ∈ Sv, M.mayerActivity L β r uv.2))
      M.replicaHaarPairMeasure := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have h1 : Integrable (fun u => m1 u * ∏ r ∈ Su, M.mayerActivity L β r u) μ := by
    refine Integrable.of_bound (hm1Meas.mul (M.mayerProductOnLinks_measurable β Su)).aestronglyMeasurable
      (K1 * (Real.exp (|β| * 2) - 1) ^ Su.card) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm1B u) (M.mayer_product_abs_le L β Su u) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hm1B u))
  have h2 : Integrable (fun v => m2 v * ∏ r ∈ Sv, M.mayerActivity L β r v) μ := by
    refine Integrable.of_bound (hm2Meas.mul (M.mayerProductOnLinks_measurable β Sv)).aestronglyMeasurable
      (K2 * (Real.exp (|β| * 2) - 1) ^ Sv.card) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm2B v) (M.mayer_product_abs_le L β Sv v) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hm2B v))
  have hprod := h1.mul_prod h2
  convert hprod using 1
  funext uv
  ring

theorem markedTerm_component_integral_factorizes {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L) (Su Sv : Finset (NativePlaquetteIndex L))
    (m1 m2 : M.Links L → ℝ)
    (hm1Meas : Measurable m1) (hm2Meas : Measurable m2)
    {K1 K2 : ℝ} (hm1B : ∀ u, |m1 u| ≤ K1) (hm2B : ∀ u, |m2 u| ≤ K2)
    (hm1Supp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport (nativeReplicaMarkedComponent Su Sv p q),
      u z.1 z.2 = v z.1 z.2) → m1 u = m1 v)
    (hm2Supp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport (nativeReplicaMarkedComponent Su Sv p q),
      u z.1 z.2 = v z.1 z.2) → m2 u = m2 v) :
    let C := nativeReplicaMarkedComponent Su Sv p q
    let μ : Measure (M.Links L) :=
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
    (∫ uv : M.Links L × M.Links L,
      m1 uv.1 * m2 uv.2 *
        (∏ r ∈ Su, M.mayerActivity L β r uv.1) *
        (∏ r ∈ Sv, M.mayerActivity L β r uv.2) ∂M.replicaHaarPairMeasure) =
      (∫ x, M.markedLocalFactor β m1 C Su x ∂μ) *
      (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β m2 C Sv x ∂μ) *
      (∫ x, M.markedOutsideFactor β C Sv x ∂μ) := by
  dsimp only
  let C := nativeReplicaMarkedComponent Su Sv p q
  let A := nativeReplicaLinkSupport C
  let B := nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hAB : Disjoint A B := native_replica_marked_component_outside_support_disjoint Su Sv p q
  have hPart (S : Finset (NativePlaquetteIndex L)) (links : M.Links L) :
      (∏ r ∈ S ∩ C, M.mayerActivity L β r links) * (∏ r ∈ S \ C, M.mayerActivity L β r links) =
        ∏ r ∈ S, M.mayerActivity L β r links := by
    have hdis : Disjoint (S ∩ C) (S \ C) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [← Finset.prod_union hdis]
    congr 1
    ext r; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hSplit (uv : M.Links L × M.Links L) :
      m1 uv.1 * m2 uv.2 *
          (∏ r ∈ Su, M.mayerActivity L β r uv.1) *
          (∏ r ∈ Sv, M.mayerActivity L β r uv.2) =
        (M.markedLocalFactor β m1 C Su uv.1 * M.markedLocalFactor β m2 C Sv uv.2) *
          (M.markedOutsideFactor β C Su uv.1 * M.markedOutsideFactor β C Sv uv.2) := by
    dsimp [markedLocalFactor, markedOutsideFactor]
    rw [← hPart Su uv.1, ← hPart Sv uv.2]
    ring
  have hSubA : ∀ S : Finset (NativePlaquetteIndex L),
      (S ∩ C).biUnion nativePlaquetteSupport ⊆ A := fun S z hz => by
    obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hr).2, hzr⟩
  have hLoc1 : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) →
      M.markedLocalFactor β m1 C Su u = M.markedLocalFactor β m1 C Su v := fun u v huv => by
    dsimp [markedLocalFactor]
    rw [hm1Supp u v huv, M.mayerProductOnLinks_agree β (Su ∩ C) A (hSubA Su) u v huv]
  have hLoc2 : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) →
      M.markedLocalFactor β m2 C Sv u = M.markedLocalFactor β m2 C Sv v := fun u v huv => by
    dsimp [markedLocalFactor]
    rw [hm2Supp u v huv, M.mayerProductOnLinks_agree β (Sv ∩ C) A (hSubA Sv) u v huv]
  have hOut1 : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) →
      M.markedOutsideFactor β C Su u = M.markedOutsideFactor β C Su v := fun u v huv => by
    apply M.mayerProductOnLinks_agree β (Su \ C) B
    · intro z hz; obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ hr, hzr⟩
    · exact huv
  have hOut2 : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) →
      M.markedOutsideFactor β C Sv u = M.markedOutsideFactor β C Sv v := fun u v huv => by
    apply M.mayerProductOnLinks_agree β (Sv \ C) B
    · intro z hz; obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hzr⟩
    · exact huv
  have hMeasL1 : Measurable (M.markedLocalFactor β m1 C Su) :=
    hm1Meas.mul (M.mayerProductOnLinks_measurable β (Su ∩ C))
  have hMeasL2 : Measurable (M.markedLocalFactor β m2 C Sv) :=
    hm2Meas.mul (M.mayerProductOnLinks_measurable β (Sv ∩ C))
  have hMeasO1 : Measurable (M.markedOutsideFactor β C Su) :=
    M.mayerProductOnLinks_measurable β (Su \ C)
  have hMeasO2 : Measurable (M.markedOutsideFactor β C Sv) :=
    M.mayerProductOnLinks_measurable β (Sv \ C)
  have hIntL1 : Integrable (M.markedLocalFactor β m1 C Su) μ := by
    refine Integrable.of_bound hMeasL1.aestronglyMeasurable
      (K1 * (Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card) (Filter.Eventually.of_forall fun u => ?_)
    rw [markedLocalFactor, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm1B u) (M.mayer_product_abs_le L β (Su ∩ C) u) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hm1B u))
  have hIntL2 : Integrable (M.markedLocalFactor β m2 C Sv) μ := by
    refine Integrable.of_bound hMeasL2.aestronglyMeasurable
      (K2 * (Real.exp (|β| * 2) - 1) ^ (Sv ∩ C).card) (Filter.Eventually.of_forall fun u => ?_)
    rw [markedLocalFactor, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm2B u) (M.mayer_product_abs_le L β (Sv ∩ C) u) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hm2B u))
  have hIntO1 : Integrable (M.markedOutsideFactor β C Su) μ := M.mayerProductOnLinks_integrable β (Su \ C)
  have hIntO2 : Integrable (M.markedOutsideFactor β C Sv) μ := M.mayerProductOnLinks_integrable β (Sv \ C)
  have hFactor := M.replica_pair_local_outside_integral_factorizes A B hAB
    (M.markedLocalFactor β m1 C Su) (M.markedOutsideFactor β C Su)
    (M.markedLocalFactor β m2 C Sv) (M.markedOutsideFactor β C Sv)
    hMeasL1 hMeasO1 hMeasL2 hMeasO2 hLoc1 hOut1 hLoc2 hOut2
    hIntL1 hIntO1 hIntL2 hIntO2
  calc
    (∫ uv : M.Links L × M.Links L,
        m1 uv.1 * m2 uv.2 *
          (∏ r ∈ Su, M.mayerActivity L β r uv.1) *
          (∏ r ∈ Sv, M.mayerActivity L β r uv.2) ∂M.replicaHaarPairMeasure) =
        ∫ uv : M.Links L × M.Links L,
          (M.markedLocalFactor β m1 C Su uv.1 * M.markedLocalFactor β m2 C Sv uv.2) *
            (M.markedOutsideFactor β C Su uv.1 * M.markedOutsideFactor β C Sv uv.2) ∂μ.prod μ := by
      congr 1; funext uv; exact hSplit uv
    _ = _ := hFactor

def replicaFactorizedSignedMarkedNumerator {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) : ℝ :=
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  let op := (M.plaquetteObservableBCF p : M.Links L → ℝ)
  let oq := (M.plaquetteObservableBCF q : M.Links L → ℝ)
  let opq := fun u : M.Links L => op u * oq u
  let one := fun _ : M.Links L => (1 : ℝ)
  ((∫ x, M.markedLocalFactor β opq C Su x ∂μ) * (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β one C Sv x ∂μ) * (∫ x, M.markedOutsideFactor β C Sv x ∂μ) -
    (∫ x, M.markedLocalFactor β op C Su x ∂μ) * (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β oq C Sv x ∂μ) * (∫ x, M.markedOutsideFactor β C Sv x ∂μ)) -
    (∫ x, M.markedLocalFactor β oq C Su x ∂μ) * (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β op C Sv x ∂μ) * (∫ x, M.markedOutsideFactor β C Sv x ∂μ) +
    (∫ x, M.markedLocalFactor β one C Su x ∂μ) * (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β opq C Sv x ∂μ) * (∫ x, M.markedOutsideFactor β C Sv x ∂μ)

theorem replica_connected_integral_eq_factorized_signed_marked_terms {L : ℕ} [NeZero L]
    (β : ℝ) (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    (∫ uv : M.Links L × M.Links L,
      M.replicaMayerIntegrand β p q Su Sv uv ∂M.replicaHaarPairMeasure) =
      M.replicaFactorizedSignedMarkedNumerator β p q Su Sv
        (nativeReplicaMarkedComponent Su Sv p q) := by
  let C := nativeReplicaMarkedComponent Su Sv p q
  have hpC : p ∈ C := nativeReplicaMarkedComponent_mem Su Sv p q
  have hqC : q ∈ C := native_replica_marked_component_q_mem_of_connected Su Sv p q hconn
  have hpSupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C, u z.1 z.2 = v z.1 z.2) →
      (M.plaquetteObservableBCF p : M.Links L → ℝ) u = M.plaquetteObservableBCF p v := by
    intro u v huv
    apply M.plaquetteObservable_congr_of_agree_on_support p
    intro x μ hxp
    exact huv (x, μ) (Finset.mem_biUnion.mpr ⟨p, hpC, hxp⟩)
  have hqSupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C, u z.1 z.2 = v z.1 z.2) →
      (M.plaquetteObservableBCF q : M.Links L → ℝ) u = M.plaquetteObservableBCF q v := by
    intro u v huv
    apply M.plaquetteObservable_congr_of_agree_on_support q
    intro x μ hxq
    exact huv (x, μ) (Finset.mem_biUnion.mpr ⟨q, hqC, hxq⟩)
  have hpqSupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C, u z.1 z.2 = v z.1 z.2) →
      (M.plaquetteObservableBCF p u * M.plaquetteObservableBCF q u) =
        M.plaquetteObservableBCF p v * M.plaquetteObservableBCF q v := by
    intro u v huv
    rw [hpSupp u v huv, hqSupp u v huv]
  have hpMeas : Measurable (M.plaquetteObservableBCF p : M.Links L → ℝ) :=
    (M.plaquetteObservable_continuous p).measurable
  have hqMeas : Measurable (M.plaquetteObservableBCF q : M.Links L → ℝ) :=
    (M.plaquetteObservable_continuous q).measurable
  have hpB : ∀ u, |(M.plaquetteObservableBCF p : M.Links L → ℝ) u| ≤ 2 := fun u => by
    have hb := M.plaquetteObservable_bounds p u
    change |M.plaquetteObservable p u| ≤ 2
    exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  have hqB : ∀ u, |(M.plaquetteObservableBCF q : M.Links L → ℝ) u| ≤ 2 := fun u => by
    have hb := M.plaquetteObservable_bounds q u
    change |M.plaquetteObservable q u| ≤ 2
    exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  have hpqB : ∀ u, |M.plaquetteObservableBCF p u * M.plaquetteObservableBCF q u| ≤ 4 := fun u => by
    rw [abs_mul]
    calc
      |M.plaquetteObservableBCF p u| * |M.plaquetteObservableBCF q u| ≤ 2 * 2 :=
        mul_le_mul (hpB u) (hqB u) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hOneB : ∀ _u : M.Links L, |(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have h1 := M.markedTerm_integrable β (fun u => M.plaquetteObservableBCF p u * M.plaquetteObservableBCF q u)
    (fun _ => 1) (hpMeas.mul hqMeas) measurable_const hpqB hOneB Su Sv
  have h2 := M.markedTerm_integrable β (M.plaquetteObservableBCF p) (M.plaquetteObservableBCF q)
    hpMeas hqMeas hpB hqB Su Sv
  have h3 := M.markedTerm_integrable β (M.plaquetteObservableBCF q) (M.plaquetteObservableBCF p)
    hqMeas hpMeas hqB hpB Su Sv
  have h4 := M.markedTerm_integrable β (fun _ => 1)
    (fun u => M.plaquetteObservableBCF p u * M.plaquetteObservableBCF q u)
    measurable_const (hpMeas.mul hqMeas) hOneB hpqB Su Sv
  have hInt :
      (∫ uv : M.Links L × M.Links L, M.replicaMayerIntegrand β p q Su Sv uv ∂M.replicaHaarPairMeasure) =
        ((∫ uv, (M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.1) * 1 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) -
          (∫ uv, M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.2 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure)) -
          (∫ uv, M.plaquetteObservableBCF q uv.1 * M.plaquetteObservableBCF p uv.2 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) +
          (∫ uv, 1 * (M.plaquetteObservableBCF p uv.2 * M.plaquetteObservableBCF q uv.2) *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) := by
    have hsplit : (fun uv : M.Links L × M.Links L => M.replicaMayerIntegrand β p q Su Sv uv) =
        fun uv =>
          (((M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.1) * 1 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2) -
            M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.2 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)) -
            M.plaquetteObservableBCF q uv.1 * M.plaquetteObservableBCF p uv.2 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)) +
            1 * (M.plaquetteObservableBCF p uv.2 * M.plaquetteObservableBCF q uv.2) *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
      funext uv; dsimp [replicaMayerIntegrand]; ring
    rw [hsplit]
    have hs1 : (∫ uv, ((M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.1) * 1 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2) -
          M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.2 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)) -
          M.plaquetteObservableBCF q uv.1 * M.plaquetteObservableBCF p uv.2 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
          ∂M.replicaHaarPairMeasure) =
        ((∫ uv, (M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.1) * 1 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) -
          (∫ uv, M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.2 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure)) -
          (∫ uv, M.plaquetteObservableBCF q uv.1 * M.plaquetteObservableBCF p uv.2 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) := by
      have hs12 := integral_sub h1 h2
      have hs123 := integral_sub (h1.sub h2) h3
      simp only [Pi.sub_apply] at hs12 hs123
      rw [hs123, hs12]
    calc
      _ = (∫ uv, ((M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.1) * 1 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2) -
            M.plaquetteObservableBCF p uv.1 * M.plaquetteObservableBCF q uv.2 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)) -
            M.plaquetteObservableBCF q uv.1 * M.plaquetteObservableBCF p uv.2 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) +
          (∫ uv, 1 * (M.plaquetteObservableBCF p uv.2 * M.plaquetteObservableBCF q uv.2) *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) := by
        simpa only [Pi.add_apply] using integral_add ((h1.sub h2).sub h3) h4
      _ = _ := by rw [hs1]
  have hf1 := M.markedTerm_component_integral_factorizes β p q Su Sv
    (fun u => M.plaquetteObservableBCF p u * M.plaquetteObservableBCF q u) (fun _ => 1)
    (hpMeas.mul hqMeas) measurable_const hpqB hOneB hpqSupp (fun _ _ _ => rfl)
  have hf2 := M.markedTerm_component_integral_factorizes β p q Su Sv
    (M.plaquetteObservableBCF p) (M.plaquetteObservableBCF q)
    hpMeas hqMeas hpB hqB hpSupp hqSupp
  have hf3 := M.markedTerm_component_integral_factorizes β p q Su Sv
    (M.plaquetteObservableBCF q) (M.plaquetteObservableBCF p)
    hqMeas hpMeas hqB hpB hqSupp hpSupp
  have hf4 := M.markedTerm_component_integral_factorizes β p q Su Sv
    (fun _ => 1) (fun u => M.plaquetteObservableBCF p u * M.plaquetteObservableBCF q u)
    measurable_const (hpMeas.mul hqMeas) hOneB hpqB (fun _ _ _ => rfl) hpqSupp
  rw [hInt, hf1, hf2, hf3, hf4]
  rfl

/-! ### Safe-complement double sum and local allocation reduction -/

theorem replica_outside_subset_sum_eq_safe_activity_integral {L : ℕ} [NeZero L]
    (β : ℝ) (C : Finset (NativePlaquetteIndex L)) :
    (∑ E ∈ (nativeReplicaSafeComplement C).powerset,
      ∫ links : M.Links L, M.markedOutsideFactor β C E links ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) =
      ∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)) := by
  have hbase := M.mayer_subset_integral_sum_eq_restricted_activity_integral β
    (nativeReplicaSafeComplement C)
  rw [← hbase]
  apply Finset.sum_congr rfl
  intro E hE
  apply integral_congr_ae
  filter_upwards with links
  have hEsub : E ⊆ nativeReplicaSafeComplement C := Finset.mem_powerset.mp hE
  have hdis : Disjoint E C := by
    rw [Finset.disjoint_left]; intro r hrE hrC
    exact (Finset.mem_sdiff.mp (hEsub hrE)).2 (Finset.mem_union_left _ hrC)
  have houtside : E \ C = E := Finset.sdiff_eq_self_iff_disjoint.mpr hdis
  simp [markedOutsideFactor, houtside]

theorem replica_factorized_signed_marked_safe_double_sum {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L) (A B C : Finset (NativePlaquetteIndex L))
    (hA : A ⊆ C) (hB : B ⊆ C) :
    (∑ E ∈ (nativeReplicaSafeComplement C).powerset,
      ∑ F ∈ (nativeReplicaSafeComplement C).powerset,
        M.replicaFactorizedSignedMarkedNumerator β p q (A ∪ E) (B ∪ F) C) =
      (∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
          ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 *
        M.replicaFactorizedSignedMarkedNumerator β p q A B C := by
  let P := (nativeReplicaSafeComplement C).powerset
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hAinter : ∀ E ∈ P, (A ∪ E) ∩ C = A := fun E hE => by
    have hdis : Disjoint E C := by
      rw [Finset.disjoint_left]; intro r hrE hrC
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hE hrE)).2 (Finset.mem_union_left _ hrC)
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
      Finset.disjoint_iff_inter_eq_empty.mp hdis, Finset.union_empty]
  have hBinter : ∀ F ∈ P, (B ∪ F) ∩ C = B := fun F hF => by
    have hdis : Disjoint F C := by
      rw [Finset.disjoint_left]; intro r hrF hrC
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hF hrF)).2 (Finset.mem_union_left _ hrC)
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB,
      Finset.disjoint_iff_inter_eq_empty.mp hdis, Finset.union_empty]
  have hAoutside : ∀ E ∈ P, (A ∪ E) \ C = E := fun E hE => by
    have hdis : Disjoint E C := by
      rw [Finset.disjoint_left]; intro r hrE hrC
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hE hrE)).2 (Finset.mem_union_left _ hrC)
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hA,
      Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint.mpr hdis]
  have hBoutside : ∀ F ∈ P, (B ∪ F) \ C = F := fun F hF => by
    have hdis : Disjoint F C := by
      rw [Finset.disjoint_left]; intro r hrF hrC
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hF hrF)).2 (Finset.mem_union_left _ hrC)
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hB,
      Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint.mpr hdis]
  have hAsdiff : A \ C = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hA
  have hBsdiff : B \ C = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hB
  have hAself : A ∩ C = A := Finset.inter_eq_left.mpr hA
  have hBself : B ∩ C = B := Finset.inter_eq_left.mpr hB
  let R : ℝ := ∫ links : M.Links L,
    (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂μ
  let o (S : Finset (NativePlaquetteIndex L)) : ℝ := ∫ x, M.markedOutsideFactor β C S x ∂μ
  have ho : (∑ E ∈ P, o E) = R := M.replica_outside_subset_sum_eq_safe_activity_integral β C
  have hoEmpty : o ∅ = 1 := by
    dsimp [o, markedOutsideFactor]
    simp only [Finset.empty_sdiff, Finset.prod_empty, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul]
  have hpoint (E F : Finset (NativePlaquetteIndex L)) (hE : E ∈ P) (hF : F ∈ P) :
      M.replicaFactorizedSignedMarkedNumerator β p q (A ∪ E) (B ∪ F) C =
        (o E * o F) * M.replicaFactorizedSignedMarkedNumerator β p q A B C := by
    have hEdis : Disjoint E C := by
      rw [Finset.disjoint_left]; intro r hrE hrC
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hE hrE)).2 (Finset.mem_union_left _ hrC)
    have hFdis : Disjoint F C := by
      rw [Finset.disjoint_left]; intro r hrF hrC
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hF hrF)).2 (Finset.mem_union_left _ hrC)
    have hEself : E \ C = E := Finset.sdiff_eq_self_iff_disjoint.mpr hEdis
    have hFself : F \ C = F := Finset.sdiff_eq_self_iff_disjoint.mpr hFdis
    have hAE : ∀ m, M.markedLocalFactor β m C (A ∪ E) = M.markedLocalFactor β m C A := fun m => by
      funext x; simp [markedLocalFactor, hAinter E hE, hAself]
    have hBF : ∀ m, M.markedLocalFactor β m C (B ∪ F) = M.markedLocalFactor β m C B := fun m => by
      funext x; simp [markedLocalFactor, hBinter F hF, hBself]
    have hOA : M.markedOutsideFactor β C (A ∪ E) = M.markedOutsideFactor β C E := by
      funext x; simp [markedOutsideFactor, hAoutside E hE, hEself]
    have hOB : M.markedOutsideFactor β C (B ∪ F) = M.markedOutsideFactor β C F := by
      funext x; simp [markedOutsideFactor, hBoutside F hF, hFself]
    have hOA0 : M.markedOutsideFactor β C A = M.markedOutsideFactor β C ∅ := by
      funext x; simp [markedOutsideFactor, hAsdiff]
    have hOB0 : M.markedOutsideFactor β C B = M.markedOutsideFactor β C ∅ := by
      funext x; simp [markedOutsideFactor, hBsdiff]
    dsimp only [replicaFactorizedSignedMarkedNumerator]
    simp only [hAE, hBF]
    change _ = (o E * o F) * _
    rw [show (∫ x, M.markedOutsideFactor β C (A ∪ E) x ∂μ) = o E by rw [hOA],
      show (∫ x, M.markedOutsideFactor β C (B ∪ F) x ∂μ) = o F by rw [hOB],
      show (∫ x, M.markedOutsideFactor β C A x ∂μ) = 1 by rw [hOA0]; exact hoEmpty,
      show (∫ x, M.markedOutsideFactor β C B x ∂μ) = 1 by rw [hOB0]; exact hoEmpty]
    ring
  calc
    (∑ E ∈ P, ∑ F ∈ P, M.replicaFactorizedSignedMarkedNumerator β p q (A ∪ E) (B ∪ F) C) =
        ∑ E ∈ P, ∑ F ∈ P, (o E * o F) * M.replicaFactorizedSignedMarkedNumerator β p q A B C := by
      refine Finset.sum_congr rfl fun E hE => Finset.sum_congr rfl fun F hF => hpoint E F hE hF
    _ = (∑ E ∈ P, ∑ F ∈ P, o E * o F) * M.replicaFactorizedSignedMarkedNumerator β p q A B C := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => (Finset.sum_mul _ _ _).symm
    _ = ((∑ E ∈ P, o E) * (∑ F ∈ P, o F)) * M.replicaFactorizedSignedMarkedNumerator β p q A B C := by
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => (Finset.mul_sum _ _ _).symm
    _ = R ^ 2 * M.replicaFactorizedSignedMarkedNumerator β p q A B C := by
      rw [ho, sq]

theorem replicaFiber_sum_eq_local_allocation_signed_marked {L : ℕ} [NeZero L]
    (p0 q0 : NativePlaquetteIndex L) (β : ℝ)
    (hp : p0 ∈ nativePlaquetteSet L) (hq : q0 ∈ nativePlaquetteSet L)
    (C0 : Finset (NativePlaquetteIndex L)) :
    (∑ x ∈ nativeReplicaComponentFiber p0 q0 C0,
        M.normalizedConnectedReplicaClusterWeight β p0 q0 x) =
      ((∫ links : M.Links L,
          (∏ r ∈ nativeReplicaSafeComplement C0, M.plaquetteActivity L β r links) ∂
          ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 /
        (2 * (M.partition L β) ^ 2)) *
        ∑ AB ∈ nativeReplicaLocalAllocations p0 q0 C0,
          M.replicaFactorizedSignedMarkedNumerator β p0 q0 AB.1 AB.2 C0 := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  rw [nativeReplicaFiberDomain_sum_reassemble hp hq]
  dsimp only [nativeReplicaFiberDomain, nativeReplicaFiberReassemble]
  rw [Finset.sum_product, Finset.sum_product]
  have hterm : ∀ AB ∈ nativeReplicaLocalAllocations p0 q0 C0,
      ∀ Eu ∈ (nativeReplicaSafeComplement C0).powerset,
      ∀ Ev ∈ (nativeReplicaSafeComplement C0).powerset,
        M.normalizedConnectedReplicaClusterWeight β p0 q0 (AB.1 ∪ Eu, AB.2 ∪ Ev) =
          M.replicaFactorizedSignedMarkedNumerator β p0 q0 (AB.1 ∪ Eu) (AB.2 ∪ Ev) C0 /
            (2 * (M.partition L β) ^ 2) := by
    intro AB hAB Eu hEu Ev hEv
    have hmem := nativeReplicaFiberReassemble_mem hp hq hAB hEu hEv
    have hclu := (Finset.mem_filter.mp hmem).1
    have hx : nativeReplicaPairConnected (AB.1 ∪ Eu) (AB.2 ∪ Ev) p0 q0 :=
      (Finset.mem_filter.mp hclu).2
    have hCeq : nativeReplicaMarkedComponent (AB.1 ∪ Eu) (AB.2 ∪ Ev) p0 q0 = C0 :=
      (Finset.mem_filter.mp hmem).2
    unfold normalizedConnectedReplicaClusterWeight
    rw [M.replica_connected_integral_eq_factorized_signed_marked_terms β p0 q0
      (AB.1 ∪ Eu) (AB.2 ∪ Ev) hx, hCeq]
  have hsum :
      (∑ x ∈ nativeReplicaLocalAllocations p0 q0 C0,
        ∑ x_1 ∈ (nativeReplicaSafeComplement C0).powerset,
          ∑ x_2 ∈ (nativeReplicaSafeComplement C0).powerset,
            M.normalizedConnectedReplicaClusterWeight β p0 q0 (x.1 ∪ x_1, x.2 ∪ x_2)) =
      ∑ AB ∈ nativeReplicaLocalAllocations p0 q0 C0,
        ((∫ links : M.Links L,
            (∏ r ∈ nativeReplicaSafeComplement C0, M.plaquetteActivity L β r links) ∂μ) ^ 2 *
          M.replicaFactorizedSignedMarkedNumerator β p0 q0 AB.1 AB.2 C0) /
            (2 * (M.partition L β) ^ 2) := by
    refine Finset.sum_congr rfl fun AB hAB => ?_
    have hsub : AB.1 ⊆ C0 ∧ AB.2 ⊆ C0 :=
      ⟨Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hAB).1).1,
       Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hAB).1).2⟩
    have hsum1 :
        (∑ Eu ∈ (nativeReplicaSafeComplement C0).powerset,
          ∑ Ev ∈ (nativeReplicaSafeComplement C0).powerset,
            M.normalizedConnectedReplicaClusterWeight β p0 q0 (AB.1 ∪ Eu, AB.2 ∪ Ev)) =
          (∑ Eu ∈ (nativeReplicaSafeComplement C0).powerset,
            ∑ Ev ∈ (nativeReplicaSafeComplement C0).powerset,
              M.replicaFactorizedSignedMarkedNumerator β p0 q0 (AB.1 ∪ Eu) (AB.2 ∪ Ev) C0) /
            (2 * (M.partition L β) ^ 2) := by
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun Eu hEu => Finset.sum_congr rfl fun Ev hEv =>
        hterm AB hAB Eu hEu Ev hEv
    rw [hsum1, M.replica_factorized_signed_marked_safe_double_sum β p0 q0 AB.1 AB.2 C0 hsub.1 hsub.2]
  rw [hsum, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-! ### Geometric polymer charge bound -/

theorem replica_safe_activity_sq_div_partition_sq_le {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (C : Finset (NativePlaquetteIndex L)) :
    (∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 /
        (M.partition L β) ^ 2 ≤
      Real.exp (1028 * β * (C.card : ℝ)) := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hZ : 0 < M.partition L β := M.partition_pos L β hβ
  have hFsub : nativeReplicaSafeComplement C ⊆ nativePlaquetteSet L := Finset.sdiff_subset
  have hsafe := M.restricted_activity_integral_le_boundary_mul_partition β hβ
    (nativeReplicaSafeComplement C) hFsub
  have hdiffCard : (nativePlaquetteSet L \ nativeReplicaSafeComplement C).card ≤ 257 * C.card := by
    have hsub : nativePlaquetteSet L \ nativeReplicaSafeComplement C ⊆
        C ∪ nativePlaquetteComponentBoundary C := by
      intro r hr
      have hr' := Finset.mem_sdiff.mp hr
      by_contra hnot
      exact hr'.2 (Finset.mem_sdiff.mpr ⟨hr'.1, hnot⟩)
    calc
      (nativePlaquetteSet L \ nativeReplicaSafeComplement C).card ≤
          (C ∪ nativePlaquetteComponentBoundary C).card := Finset.card_le_card hsub
      _ ≤ C.card + (nativePlaquetteComponentBoundary C).card := Finset.card_union_le _ _
      _ ≤ C.card + 256 * C.card := Nat.add_le_add_left (nativePlaquetteComponentBoundary_card_le C) C.card
      _ = 257 * C.card := by ring
  have hdiv : (∫ links : M.Links L,
      (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂μ) /
        M.partition L β ≤
      Real.exp (2 * β * ((257 * C.card : ℕ) : ℝ)) := by
    rw [div_le_iff₀ hZ]
    calc
      (∫ links : M.Links L, (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂μ) ≤
          Real.exp (2 * β * ((nativePlaquetteSet L \ nativeReplicaSafeComplement C).card : ℝ)) *
            M.partition L β := hsafe
      _ ≤ Real.exp (2 * β * ((257 * C.card : ℕ) : ℝ)) * M.partition L β := by
          apply mul_le_mul_of_nonneg_right _ hZ.le
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hdiffCard) (by positivity))
  have hdivNonneg : 0 ≤ (∫ links : M.Links L,
      (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂μ) /
        M.partition L β := by
    refine div_nonneg (integral_nonneg fun links => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hZ.le
  rw [← div_pow]
  calc
    ((∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂μ) /
        M.partition L β) ^ 2 ≤
        (Real.exp (2 * β * ((257 * C.card : ℕ) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hdivNonneg hdiv 2
    _ = Real.exp (1028 * β * (C.card : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring

theorem replicaFactorizedSignedMarked_abs_le_mayer_power {L : ℕ} [NeZero L]
    (β : ℝ) {p q : NativePlaquetteIndex L}
    {C A B : Finset (NativePlaquetteIndex L)}
    (hAB : (A, B) ∈ nativeReplicaLocalAllocations p q C) :
    |M.replicaFactorizedSignedMarkedNumerator β p q A B C| ≤
      4 * (Real.exp (|β| * 2) - 1) ^ (A.card + B.card) := by
  have hlocal := Finset.mem_filter.mp hAB
  have hA : A ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp hlocal.1).1
  have hB : B ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp hlocal.1).2
  have hconn : nativeReplicaPairConnected A B p q := hlocal.2.2.1
  have hC : nativeReplicaMarkedComponent A B p q = C := hlocal.2.2.2
  have hEq :
      (∫ uv : M.Links L × M.Links L, M.replicaMayerIntegrand β p q A B uv ∂M.replicaHaarPairMeasure) =
        M.replicaFactorizedSignedMarkedNumerator β p q A B C := by
    have h := M.replica_connected_integral_eq_factorized_signed_marked_terms β p q A B hconn
    rw [hC] at h
    exact h
  rw [← hEq]
  letI : IsProbabilityMeasure (M.replicaHaarPairMeasure (L := L)) := by
    dsimp [replicaHaarPairMeasure]
    infer_instance
  have hbound : ∀ uv : M.Links L × M.Links L,
      ‖M.replicaMayerIntegrand β p q A B uv‖ ≤
        4 * (Real.exp (|β| * 2) - 1) ^ (A.card + B.card) := fun uv => by
    have hp1 := M.plaquetteObservable_bounds p uv.1
    have hp2 := M.plaquetteObservable_bounds p uv.2
    have hq1 := M.plaquetteObservable_bounds q uv.1
    have hq2 := M.plaquetteObservable_bounds q uv.2
    have hdp : |M.plaquetteObservableBCF p uv.1 - M.plaquetteObservableBCF p uv.2| ≤ 2 := by
      change |M.plaquetteObservable p uv.1 - M.plaquetteObservable p uv.2| ≤ 2
      exact abs_le.mpr ⟨by linarith [hp1.1, hp1.2, hp2.1, hp2.2], by linarith [hp1.1, hp1.2, hp2.1, hp2.2]⟩
    have hdq : |M.plaquetteObservableBCF q uv.1 - M.plaquetteObservableBCF q uv.2| ≤ 2 := by
      change |M.plaquetteObservable q uv.1 - M.plaquetteObservable q uv.2| ≤ 2
      exact abs_le.mpr ⟨by linarith [hq1.1, hq1.2, hq2.1, hq2.2], by linarith [hq1.1, hq1.2, hq2.1, hq2.2]⟩
    have hprodA := M.mayer_product_abs_le L β A uv.1
    have hprodB := M.mayer_product_abs_le L β B uv.2
    have ha0 : 0 ≤ Real.exp (|β| * 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    dsimp [replicaMayerIntegrand]
    rw [abs_mul, abs_mul, abs_mul]
    calc
      |M.plaquetteObservableBCF p uv.1 - M.plaquetteObservableBCF p uv.2| *
          |M.plaquetteObservableBCF q uv.1 - M.plaquetteObservableBCF q uv.2| *
          |∏ r ∈ A, M.mayerActivity L β r uv.1| *
          |∏ r ∈ B, M.mayerActivity L β r uv.2| ≤
          2 * 2 * (Real.exp (|β| * 2) - 1) ^ A.card * (Real.exp (|β| * 2) - 1) ^ B.card := by
        gcongr
      _ = 4 * (Real.exp (|β| * 2) - 1) ^ (A.card + B.card) := by
        rw [pow_add]; ring
  simpa [Real.norm_eq_abs, measure_univ] using
    MeasureTheory.norm_integral_le_of_norm_le_const (μ := M.replicaHaarPairMeasure (L := L))
      (Filter.Eventually.of_forall hbound)

theorem replicaLocalAllocation_abs_sum_le_component_cover_majorant {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L} {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (ha1 : Real.exp (|β| * 2) - 1 ≤ 1) :
    (∑ AB ∈ nativeReplicaLocalAllocations p q C,
      |M.replicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C|) ≤
      4 * (4 : ℝ) ^ C.card * (Real.exp (|β| * 2) - 1) ^ (C.card - 2) := by
  let a : ℝ := Real.exp (|β| * 2) - 1
  have ha0 : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hsum :
      (∑ AB ∈ nativeReplicaLocalAllocations p q C,
        |M.replicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C|) ≤
        ∑ _AB ∈ nativeReplicaLocalAllocations p q C, 4 * a ^ (C.card - 2) := by
    refine Finset.sum_le_sum fun AB hAB => ?_
    exact (M.replicaFactorizedSignedMarked_abs_le_mayer_power β hAB).trans
      (mul_le_mul_of_nonneg_left
        (nativeReplicaLocalAllocation_mayer_power_le_component_power ha0 ha1 hAB) (by norm_num))
  have hcard : (nativeReplicaLocalAllocations p q C).card ≤ 4 ^ C.card := by
    calc
      (nativeReplicaLocalAllocations p q C).card ≤ (C.powerset ×ˢ C.powerset).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = 4 ^ C.card := by
        simp [Finset.card_product, Finset.card_powerset]
        rw [← mul_pow]; norm_num
  calc
    _ ≤ (nativeReplicaLocalAllocations p q C).card * (4 * a ^ (C.card - 2)) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum
    _ ≤ (4 : ℝ) ^ C.card * (4 * a ^ (C.card - 2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 4 * (4 : ℝ) ^ C.card * a ^ (C.card - 2) := by ring

theorem replicaComponentFiber_abs_sum_le_geometric_charge {L : ℕ} [NeZero L]
    (β : ℝ) (hβpos : 0 < β)
    {p q : NativePlaquetteIndex L}
    (hp : p ∈ nativePlaquetteSet L) (hq : q ∈ nativePlaquetteSet L)
    (hpq : p ≠ q)
    {C : Finset (NativePlaquetteIndex L)}
    (hCimage : C ∈ (nativeConnectedReplicaClusters p q).image
      (fun x => nativeReplicaMarkedComponent x.1 x.2 p q))
    (ha1 : Real.exp (|β| * 2) - 1 ≤ 1) :
    |∑ x ∈ nativeReplicaComponentFiber p q C,
        M.normalizedConnectedReplicaClusterWeight β p q x| ≤
      (2 / (Real.exp (|β| * 2) - 1) ^ 2) *
        (4 * Real.exp (1028 * β) * (Real.exp (|β| * 2) - 1)) ^ C.card := by
  let a : ℝ := Real.exp (|β| * 2) - 1
  have ha_pos : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hCmem := nativeReplicaComponentImage_subset_connectedMarkedPolymers p q hp hq hCimage
  obtain ⟨x, hx, hxC⟩ := Finset.mem_image.mp hCimage
  have hpC : p ∈ C := by rw [← hxC]; exact nativeReplicaMarkedComponent_mem x.1 x.2 p q
  have hqC : q ∈ C := by
    rw [← hxC]
    exact native_replica_marked_component_q_mem_of_connected x.1 x.2 p q (Finset.mem_filter.mp hx).2
  have hCcard : 2 ≤ C.card := by
    have hsub : ({p, q} : Finset (NativePlaquetteIndex L)) ⊆ C := by
      intro r hr; rcases Finset.mem_insert.mp hr with rfl | hrq
      · exact hpC
      · rw [Finset.mem_singleton.mp hrq]; exact hqC
    simpa [Finset.card_pair hpq] using Finset.card_le_card hsub
  have hZ : 0 < M.partition L β := M.partition_pos L β hβpos.le
  rw [M.replicaFiber_sum_eq_local_allocation_signed_marked (L := L) p q β hp hq C]
  rw [abs_mul]
  set safeRatioSq : ℝ :=
    (∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 /
      (2 * (M.partition L β) ^ 2)
  have hSafeNonneg : 0 ≤ safeRatioSq := by
    dsimp [safeRatioSq]
    positivity
  have hSafeLe : safeRatioSq ≤ Real.exp (1028 * β * (C.card : ℝ)) / 2 := by
    have h := M.replica_safe_activity_sq_div_partition_sq_le β hβpos.le C
    dsimp [safeRatioSq]
    rw [show (∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 /
        (2 * (M.partition L β) ^ 2) =
      ((∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 /
        (M.partition L β) ^ 2) / 2 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hLocal := M.replicaLocalAllocation_abs_sum_le_component_cover_majorant
    (L := L) (p := p) (q := q) (C := C) β ha1
  have hAbsLocal :
      |∑ AB ∈ nativeReplicaLocalAllocations p q C,
          M.replicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| ≤
        4 * (4 : ℝ) ^ C.card * a ^ (C.card - 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans hLocal
  rw [abs_of_nonneg hSafeNonneg]
  calc
    safeRatioSq * |∑ AB ∈ nativeReplicaLocalAllocations p q C,
        M.replicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| ≤
      (Real.exp (1028 * β * (C.card : ℝ)) / 2) *
        (4 * (4 : ℝ) ^ C.card * a ^ (C.card - 2)) :=
      mul_le_mul hSafeLe hAbsLocal (abs_nonneg _) (by positivity)
    _ = (2 / a ^ 2) * (4 * Real.exp (1028 * β) * a) ^ C.card := by
      have hexp : Real.exp (1028 * β * (C.card : ℝ)) = Real.exp (1028 * β) ^ C.card := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have ha_pow : a ^ C.card = a ^ (C.card - 2) * a ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hCcard]
      rw [hexp, mul_pow, mul_pow, ha_pow]
      field_simp [ha_pos.ne']
      norm_num

end CompactGroupWilsonModel

end

end RequestProject.YangMills
