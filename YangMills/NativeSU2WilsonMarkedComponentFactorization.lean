import YangMills.NativeSU2WilsonNormalizedConnectedReplica
import YangMills.NativeSU2WilsonDisjointMayerFactorization

/-!
# Native marked-component factorization

Wilson/Haar calibration follows K. Wilson, *Confinement of quarks*, Phys. Rev.
D 10 (1974), DOI: 10.1103/PhysRevD.10.2445.  This file is a DASHI
reconstruction on the literal native carrier.  It proves the first concrete
marked-term instantiation of the disjoint-support replica factorization; it
does not assert the full normalized cluster regrouping or a decay estimate.
-/

namespace RequestProject.YangMills

open MeasureTheory
open ProbabilityTheory
open scoped Topology
noncomputable section
open Classical

/-! Finite outside-subset resummation on the literal native plaquette
carrier.  This is the algebraic ingredient needed before any attempt to
cancel a restricted Wilson partition against the explicit replica
normalization. -/

theorem native_mayer_subset_sum_eq_plaquette_activity_product
    {L : ℕ} [NeZero L] (β : ℝ)
    (F : Finset (NativePlaquetteIndex L)) (links : NativeLinks L) :
    (∑ S ∈ F.powerset,
      ∏ p ∈ S, nativeWilsonMayerActivity L β p links) =
      ∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links := by
  classical
  symm
  calc
    (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) =
        ∏ p ∈ F, (1 + nativeWilsonMayerActivity L β p links) := by
      apply Finset.prod_congr rfl
      intro p hp
      unfold nativeWilsonMayerActivity
      ring
    _ = ∏ p ∈ F, (nativeWilsonMayerActivity L β p links + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      ring
    _ = ∑ S ∈ F.powerset,
        ∏ p ∈ S, nativeWilsonMayerActivity L β p links := by
      rw [Finset.prod_add]
      exact Finset.sum_congr rfl (fun T hT => by
        rw [Finset.prod_const_one, mul_one])

private noncomputable def nativeMayerProductOnLinks
    {L : ℕ} [NeZero L] (β : ℝ) (S : Finset (NativePlaquetteIndex L)) :
    NativeLinks L → ℝ :=
  fun links => ∏ r ∈ S, nativeWilsonMayerActivity L β r links

private theorem nativeMayerProductOnLinks_measurable
    {L : ℕ} [NeZero L] (β : ℝ) (S : Finset (NativePlaquetteIndex L)) :
    Measurable (nativeMayerProductOnLinks β S) := by
  apply Finset.measurable_fun_prod
  intro r hr
  unfold nativeWilsonMayerActivity nativeWilsonPlaquetteActivity
  have hobs : Measurable (nativeWilsonPlaquetteObservable r) :=
    native_wilson_plaquette_observable_continuous r |>.measurable
  exact (Real.continuous_exp.measurable.comp
    (measurable_neg.comp (measurable_const.mul hobs))).sub measurable_const

private theorem nativeMayerProductOnLinks_integrable
    {L : ℕ} [NeZero L] (β : ℝ) (S : Finset (NativePlaquetteIndex L)) :
    Integrable (nativeMayerProductOnLinks β S)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) := by
  refine Integrable.of_bound
    (nativeMayerProductOnLinks_measurable β S).aestronglyMeasurable
    ((Real.exp (|β| * 2) - 1) ^ S.card) ?_
  filter_upwards with links
  have hbound := native_wilson_mayer_product_abs_le L β S links
  rw [Finset.abs_prod] at hbound
  simpa [nativeMayerProductOnLinks, Real.norm_eq_abs] using hbound

theorem native_mayer_subset_integral_sum_eq_restricted_activity_integral
    {L : ℕ} [NeZero L] (β : ℝ)
    (F : Finset (NativePlaquetteIndex L)) :
    (∑ S ∈ F.powerset,
      ∫ links : NativeLinks L,
        (∏ p ∈ S, nativeWilsonMayerActivity L β p links) ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))) =
      ∫ links : NativeLinks L,
        (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L)) := by
  classical
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  have hTerms : ∀ S ∈ F.powerset,
      Integrable (fun links : NativeLinks L =>
        ∏ p ∈ S, nativeWilsonMayerActivity L β p links) μ := by
    intro S hS
    simpa [nativeMayerProductOnLinks, μ] using
      (nativeMayerProductOnLinks_integrable β S)
  rw [← MeasureTheory.integral_finset_sum _ hTerms]
  apply integral_congr_ae
  filter_upwards with links
  exact native_mayer_subset_sum_eq_plaquette_activity_product β F links

private theorem nativeActivityProductOnLinks_measurable
    {L : ℕ} [NeZero L] (β : ℝ) (F : Finset (NativePlaquetteIndex L)) :
    Measurable (fun links : NativeLinks L =>
      ∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) := by
  apply Finset.measurable_fun_prod
  intro p hp
  unfold nativeWilsonPlaquetteActivity
  have hobs : Measurable (nativeWilsonPlaquetteObservable p) :=
    native_wilson_plaquette_observable_continuous p |>.measurable
  exact Real.continuous_exp.measurable.comp
    (measurable_neg.comp (measurable_const.mul hobs))

private theorem nativeActivityProductOnLinks_integrable
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (F : Finset (NativePlaquetteIndex L)) :
    Integrable (fun links : NativeLinks L =>
      ∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) := by
  refine Integrable.of_bound
    (nativeActivityProductOnLinks_measurable β F).aestronglyMeasurable 1 ?_
  filter_upwards with links
  have hnonneg : 0 ≤ ∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links := by
    apply Finset.prod_nonneg
    intro p hp
    exact (Real.exp_pos _).le
  have hle : ∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links ≤ 1 := by
    calc
      (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) ≤
          ∏ _p ∈ F, (1 : ℝ) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact (Real.exp_pos _).le
        · intro p hp
          unfold nativeWilsonPlaquetteActivity
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by
            have hobs := native_wilson_plaquette_observable_bounds p links
            nlinarith [hβ, hobs.1])
      _ = 1 := by simp
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hle

theorem native_restricted_activity_integral_le_boundary_mul_partition
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (F B : Finset (NativePlaquetteIndex L))
    (hdis : Disjoint F B)
    (hcover : F ∪ B = nativePlaquetteSet L) :
    (∫ links : NativeLinks L,
      (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) ≤
      Real.exp (2 * β * (B.card : ℝ)) * nativeWilsonPartition L β := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let c : ℝ := Real.exp (-(2 * β * (B.card : ℝ)))
  have hIntF : Integrable (fun links : NativeLinks L =>
      ∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) μ := by
    simpa [μ] using nativeActivityProductOnLinks_integrable β hβ F
  have hIntW : Integrable (nativeWilsonWeight L β) μ := by
    simpa [μ] using native_wilson_weight_integrable L β hβ
  have hpoint : ∀ links : NativeLinks L,
      c * (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) ≤
        nativeWilsonWeight L β links := by
    intro links
    have hsum : (∑ p ∈ B, nativeWilsonPlaquetteObservable p links) ≤
        2 * (B.card : ℝ) := by
      calc
        (∑ p ∈ B, nativeWilsonPlaquetteObservable p links) ≤
            ∑ _p ∈ B, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact (native_wilson_plaquette_observable_bounds p links).2
        _ = 2 * (B.card : ℝ) := by simp [mul_comm]
    have hprodB : c ≤ ∏ p ∈ B,
        nativeWilsonPlaquetteActivity L β p links := by
      dsimp [c]
      calc
        Real.exp (-(2 * β * (B.card : ℝ))) ≤
            Real.exp (-(β * ∑ p ∈ B,
              nativeWilsonPlaquetteObservable p links)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        _ = ∏ p ∈ B, nativeWilsonPlaquetteActivity L β p links := by
          unfold nativeWilsonPlaquetteActivity
          have harg : -(β * ∑ p ∈ B,
              nativeWilsonPlaquetteObservable p links) =
              ∑ p ∈ B, -(β * nativeWilsonPlaquetteObservable p links) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          rw [harg, Real.exp_sum]
    have hprodF : 0 ≤ ∏ p ∈ F,
        nativeWilsonPlaquetteActivity L β p links := by
      apply Finset.prod_nonneg
      intro p hp
      exact (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hprodB hprodF
    rw [← Finset.prod_union hdis, hcover,
      ← native_wilson_weight_eq_plaquette_activity_product] at hmul
    simpa [mul_comm] using hmul
  have hIntMul : Integrable (fun links : NativeLinks L =>
      c * (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links)) μ :=
    hIntF.const_mul c
  have hmulInt :
      (∫ links : NativeLinks L,
        c * (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) ∂μ) ≤
        nativeWilsonPartition L β := by
    exact integral_mono_ae hIntMul hIntW (Filter.Eventually.of_forall hpoint)
  have hcpos : 0 < c := by
    dsimp [c]
    exact Real.exp_pos _
  have hmulInt' : c *
      (∫ links : NativeLinks L,
        (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) ∂μ) ≤
        nativeWilsonPartition L β := by
    simpa [integral_const_mul] using hmulInt
  have hinv : c⁻¹ = Real.exp (2 * β * (B.card : ℝ)) := by
    dsimp [c]
    rw [Real.exp_neg, inv_inv]
  calc
    (∫ links : NativeLinks L,
        (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) ∂μ) =
        c⁻¹ * (c * (∫ links : NativeLinks L,
          (∏ p ∈ F, nativeWilsonPlaquetteActivity L β p links) ∂μ)) := by
      field_simp
    _ ≤ c⁻¹ * nativeWilsonPartition L β :=
      mul_le_mul_of_nonneg_left hmulInt' (le_of_lt (inv_pos.mpr hcpos))
    _ = Real.exp (2 * β * (B.card : ℝ)) * nativeWilsonPartition L β := by
      rw [hinv]

noncomputable def nativePlaquetteComponentBoundary
    {L : ℕ} [NeZero L]
    (C : Finset (NativePlaquetteIndex L)) :
    Finset (NativePlaquetteIndex L) :=
  (nativePlaquetteSet L).filter
    (fun r => r ∈ C.biUnion nativeTouchingPlaquettes)

theorem nativePlaquetteComponentBoundary_card_le
    {L : ℕ} [NeZero L]
    (C : Finset (NativePlaquetteIndex L)) :
    (nativePlaquetteComponentBoundary C).card ≤ 256 * C.card := by
  classical
  have hsub : nativePlaquetteComponentBoundary C ⊆
      C.biUnion nativeTouchingPlaquettes := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  calc
    (nativePlaquetteComponentBoundary C).card ≤
        (C.biUnion nativeTouchingPlaquettes).card :=
      Finset.card_le_card hsub
    _ ≤
        ∑ q ∈ C, (nativeTouchingPlaquettes q).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ C, (256 : ℕ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact nativePlaquettes_touching_card_le q
    _ = 256 * C.card := by simp [mul_comm]

theorem native_replica_component_outside_not_in_boundary
    {L : ℕ} [NeZero L]
    (Su Sv : Finset (NativePlaquetteIndex L))
    (p q r : NativePlaquetteIndex L) :
    r ∈ (Su \ nativeReplicaMarkedComponent Su Sv p q) ∪
        (Sv \ nativeReplicaMarkedComponent Su Sv p q) →
      r ∉ nativePlaquetteComponentBoundary
        (nativeReplicaMarkedComponent Su Sv p q) := by
  intro hrOutside hrBoundary
  let C := nativeReplicaMarkedComponent Su Sv p q
  have hrBoundary' : r ∈ C.biUnion nativeTouchingPlaquettes := by
    exact (Finset.mem_filter.mp hrBoundary).2
  obtain ⟨s, hsC, hsr⟩ := Finset.mem_biUnion.mp hrBoundary'
  have hsrTouch : nativePlaquetteIncompatible s r := by
    have hmem : r ∈ nativeTouchingPlaquettes s := hsr
    simpa [nativeTouchingPlaquettes] using (Finset.mem_filter.mp hmem).2
  have hrC : r ∉ C := by
    rcases Finset.mem_union.mp hrOutside with hrSu | hrSv
    · exact (Finset.mem_sdiff.mp hrSu).2
    · exact (Finset.mem_sdiff.mp hrSv).2
  have hrT : r ∈ nativeReplicaPlaquetteUnion Su Sv p q := by
    rcases Finset.mem_union.mp hrOutside with hrSu | hrSv
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mp hrSu).1)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mp hrSv).1)
  have hdis := nativeReplica_marked_component_support_disjoint_of_not_mem
    Su Sv p q r hrT hrC
  obtain ⟨e, he⟩ := hsrTouch
  have heS : e ∈ nativePlaquetteSupport s := Finset.mem_inter.mp he |>.1
  have heR : e ∈ nativePlaquetteSupport r := Finset.mem_inter.mp he |>.2
  have heC : e ∈ nativeReplicaLinkSupport C := by
    exact Finset.mem_biUnion.mpr ⟨s, hsC, heS⟩
  exact Finset.disjoint_left.mp hdis heR heC

theorem native_component_restricted_activity_integral_le_local_boundary_mul_partition
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (C : Finset (NativePlaquetteIndex L)) :
    (∫ links : NativeLinks L,
      (∏ p ∈ nativePlaquetteSet L \
        nativePlaquetteComponentBoundary C,
        nativeWilsonPlaquetteActivity L β p links) ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) ≤
      Real.exp (512 * β * (C.card : ℝ)) * nativeWilsonPartition L β := by
  let B := nativePlaquetteComponentBoundary C
  have hB : B ⊆ nativePlaquetteSet L := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hcardNat : B.card ≤ 256 * C.card := by
    exact nativePlaquetteComponentBoundary_card_le C
  have hcard : (B.card : ℝ) ≤ 256 * (C.card : ℝ) := by
    exact_mod_cast hcardNat
  have hcompare := native_restricted_activity_integral_le_boundary_mul_partition
    β hβ (nativePlaquetteSet L \ B) B Finset.sdiff_disjoint
      (Finset.sdiff_union_of_subset hB)
  have hZnonneg : 0 ≤ nativeWilsonPartition L β :=
    (native_wilson_partition_pos L β hβ).le
  have hexp : Real.exp (2 * β * (B.card : ℝ)) ≤
      Real.exp (512 * β * (C.card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  dsimp [B] at hcompare ⊢
  exact hcompare.trans (mul_le_mul_of_nonneg_right hexp hZnonneg)

private theorem nativeMayerProductOnLinks_agree
    {L : ℕ} [NeZero L] (β : ℝ)
    (S : Finset (NativePlaquetteIndex L))
    (A : Finset (NativeLinkCoordinate L))
    (hS : S.biUnion nativePlaquetteSupport ⊆ A)
    (u v : NativeLinks L)
    (huv : ∀ z ∈ A, u z.1 z.2 = v z.1 z.2) :
    nativeMayerProductOnLinks β S u = nativeMayerProductOnLinks β S v := by
  unfold nativeMayerProductOnLinks
  apply Finset.prod_congr rfl
  intro r hr
  unfold nativeWilsonMayerActivity
  exact congrArg (fun x : ℝ => x - 1)
    (native_wilson_plaquette_activity_congr_of_agree_on_support β r u v (by
      intro x μ hxr
      exact huv (x, μ) (hS (Finset.mem_biUnion.mpr ⟨r, hr, hxr⟩))))

private noncomputable def nativeMarkedP1Q1LocalFirst
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su C : Finset (NativePlaquetteIndex L)) : NativeLinks L → ℝ :=
  fun links =>
    (nativeWilsonCMP116Observable p links) *
      (nativeWilsonCMP116Observable q links) *
      nativeMayerProductOnLinks β (Su ∩ C) links

private noncomputable def nativeMarkedP1Q1LocalSecond
    {L : ℕ} [NeZero L] (β : ℝ)
    (Sv C : Finset (NativePlaquetteIndex L)) : NativeLinks L → ℝ :=
  nativeMayerProductOnLinks β (Sv ∩ C)

private noncomputable def nativeMarkedP1Q1OutsideFirst
    {L : ℕ} [NeZero L] (β : ℝ)
    (Su C : Finset (NativePlaquetteIndex L)) : NativeLinks L → ℝ :=
  nativeMayerProductOnLinks β (Su \ C)

private noncomputable def nativeMarkedP1Q1OutsideSecond
    {L : ℕ} [NeZero L] (β : ℝ)
    (Sv C : Finset (NativePlaquetteIndex L)) : NativeLinks L → ℝ :=
  nativeMayerProductOnLinks β (Sv \ C)

theorem native_replica_p1q1_component_integrand_split
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (hSuC : Su ∩ C ⊆ C) (hSvC : Sv ∩ C ⊆ C) :
    (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p uv.1) *
        (nativeWilsonCMP116Observable q uv.1) *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
    (fun uv =>
      (nativeMarkedP1Q1LocalFirst β p q Su C uv.1 *
        nativeMarkedP1Q1LocalSecond β Sv C uv.2) *
      (nativeMarkedP1Q1OutsideFirst β Su C uv.1 *
        nativeMarkedP1Q1OutsideSecond β Sv C uv.2)) := by
  funext uv
  have hSu : (Su ∩ C) ∪ (Su \ C) = Su := by
    ext r
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hSv : (Sv ∩ C) ∪ (Sv \ C) = Sv := by
    ext r
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hSuDisj : Disjoint (Su ∩ C) (Su \ C) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_sdiff.mp hr2).2 (Finset.mem_inter.mp hr1).2
  have hSvDisj : Disjoint (Sv ∩ C) (Sv \ C) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_sdiff.mp hr2).2 (Finset.mem_inter.mp hr1).2
  dsimp [nativeMarkedP1Q1LocalFirst, nativeMarkedP1Q1LocalSecond,
    nativeMarkedP1Q1OutsideFirst, nativeMarkedP1Q1OutsideSecond,
    nativeMayerProductOnLinks]
  have hSuProd :
      (∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Su \ C, nativeWilsonMayerActivity L β r uv.1) =
      ∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1 := by
    rw [← Finset.prod_union hSuDisj, hSu]
  have hSvProd :
      (∏ r ∈ Sv ∩ C, nativeWilsonMayerActivity L β r uv.2) *
        (∏ r ∈ Sv \ C, nativeWilsonMayerActivity L β r uv.2) =
      ∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2 := by
    rw [← Finset.prod_union hSvDisj, hSv]
  calc
    _ =
        ((nativeWilsonCMP116Observable p uv.1 *
          nativeWilsonCMP116Observable q uv.1) *
          ((∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r uv.1) *
           (∏ r ∈ Su \ C, nativeWilsonMayerActivity L β r uv.1))) *
        ((∏ r ∈ Sv ∩ C, nativeWilsonMayerActivity L β r uv.2) *
         (∏ r ∈ Sv \ C, nativeWilsonMayerActivity L β r uv.2)) := by
      rw [hSuProd, hSvProd]
    _ = _ := by ring

private noncomputable def nativeMarkedPlacementLocalFirst
    {L : ℕ} [NeZero L] (a b : NativeLinks L → ℝ) (β : ℝ)
    (Su C : Finset (NativePlaquetteIndex L)) : NativeLinks L → ℝ :=
  fun links => a links * b links * nativeMayerProductOnLinks β (Su ∩ C) links

private noncomputable def nativeMarkedPlacementLocalSecond
    {L : ℕ} [NeZero L] (c d : NativeLinks L → ℝ) (β : ℝ)
    (Sv C : Finset (NativePlaquetteIndex L)) : NativeLinks L → ℝ :=
  fun links => c links * d links * nativeMayerProductOnLinks β (Sv ∩ C) links

private noncomputable def nativeMarkedPlacementOutsideFirst
    {L : ℕ} [NeZero L] (β : ℝ)
    (Su C : Finset (NativePlaquetteIndex L)) : NativeLinks L → ℝ :=
  nativeMayerProductOnLinks β (Su \ C)

private noncomputable def nativeMarkedPlacementOutsideSecond
    {L : ℕ} [NeZero L] (β : ℝ)
    (Sv C : Finset (NativePlaquetteIndex L)) : NativeLinks L → ℝ :=
  nativeMayerProductOnLinks β (Sv \ C)

theorem native_replica_marked_placement_component_integrand_split
    {L : ℕ} [NeZero L] (β : ℝ)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (a b c d : NativeLinks L → ℝ) :
    (fun uv : NativeLinks L × NativeLinks L =>
      a uv.1 * b uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      c uv.2 * d uv.2 *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
    (fun uv =>
      (nativeMarkedPlacementLocalFirst a b β Su C uv.1 *
        nativeMarkedPlacementLocalSecond c d β Sv C uv.2) *
      (nativeMarkedPlacementOutsideFirst β Su C uv.1 *
        nativeMarkedPlacementOutsideSecond β Sv C uv.2)) := by
  funext uv
  have hSu : (Su ∩ C) ∪ (Su \ C) = Su := by
    ext r
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hSv : (Sv ∩ C) ∪ (Sv \ C) = Sv := by
    ext r
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hSuDisj : Disjoint (Su ∩ C) (Su \ C) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_sdiff.mp hr2).2 (Finset.mem_inter.mp hr1).2
  have hSvDisj : Disjoint (Sv ∩ C) (Sv \ C) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_sdiff.mp hr2).2 (Finset.mem_inter.mp hr1).2
  have hSuProd :
      (∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Su \ C, nativeWilsonMayerActivity L β r uv.1) =
      ∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1 := by
    rw [← Finset.prod_union hSuDisj, hSu]
  have hSvProd :
      (∏ r ∈ Sv ∩ C, nativeWilsonMayerActivity L β r uv.2) *
        (∏ r ∈ Sv \ C, nativeWilsonMayerActivity L β r uv.2) =
      ∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2 := by
    rw [← Finset.prod_union hSvDisj, hSv]
  dsimp [nativeMarkedPlacementLocalFirst, nativeMarkedPlacementLocalSecond,
    nativeMarkedPlacementOutsideFirst, nativeMarkedPlacementOutsideSecond,
    nativeMayerProductOnLinks]
  calc
    _ =
        (a uv.1 * b uv.1 *
          ((∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r uv.1) *
           (∏ r ∈ Su \ C, nativeWilsonMayerActivity L β r uv.1))) *
        (c uv.2 * d uv.2 *
          ((∏ r ∈ Sv ∩ C, nativeWilsonMayerActivity L β r uv.2) *
           (∏ r ∈ Sv \ C, nativeWilsonMayerActivity L β r uv.2))) := by
      rw [hSuProd, hSvProd]
      ring
    _ = _ := by ring

theorem native_replica_marked_placement_component_integral_factorizes
    {L : ℕ} [NeZero L] (β : ℝ)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (hAB : Disjoint (nativeReplicaLinkSupport C)
      (nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))))
    (a b c d : NativeLinks L → ℝ)
    (hf₁ : Measurable (nativeMarkedPlacementLocalFirst a b β Su C))
    (hg₁ : Measurable (nativeMarkedPlacementOutsideFirst β Su C))
    (hf₂ : Measurable (nativeMarkedPlacementLocalSecond c d β Sv C))
    (hg₂ : Measurable (nativeMarkedPlacementOutsideSecond β Sv C))
    (hfa₁ : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C,
      u z.1 z.2 = v z.1 z.2) →
      nativeMarkedPlacementLocalFirst a b β Su C u =
        nativeMarkedPlacementLocalFirst a b β Su C v)
    (hgb₁ : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C)),
      u z.1 z.2 = v z.1 z.2) →
      nativeMarkedPlacementOutsideFirst β Su C u =
        nativeMarkedPlacementOutsideFirst β Su C v)
    (hfa₂ : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C,
      u z.1 z.2 = v z.1 z.2) →
      nativeMarkedPlacementLocalSecond c d β Sv C u =
        nativeMarkedPlacementLocalSecond c d β Sv C v)
    (hgb₂ : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C)),
      u z.1 z.2 = v z.1 z.2) →
      nativeMarkedPlacementOutsideSecond β Sv C u =
        nativeMarkedPlacementOutsideSecond β Sv C v)
    (hfi₁ : Integrable (nativeMarkedPlacementLocalFirst a b β Su C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hgi₁ : Integrable (nativeMarkedPlacementOutsideFirst β Su C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hfi₂ : Integrable (nativeMarkedPlacementLocalSecond c d β Sv C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hgi₂ : Integrable (nativeMarkedPlacementOutsideSecond β Sv C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) :
    (∫ uv : NativeLinks L × NativeLinks L,
      a uv.1 * b uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      c uv.2 * d uv.2 *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) =
      (∫ x, nativeMarkedPlacementLocalFirst a b β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, nativeMarkedPlacementOutsideFirst β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, nativeMarkedPlacementLocalSecond c d β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, nativeMarkedPlacementOutsideSecond β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) := by
  have hFactor := native_replica_pair_local_outside_integral_factorizes
    (nativeReplicaLinkSupport C)
    (nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))) hAB
    (nativeMarkedPlacementLocalFirst a b β Su C)
    (nativeMarkedPlacementOutsideFirst β Su C)
    (nativeMarkedPlacementLocalSecond c d β Sv C)
    (nativeMarkedPlacementOutsideSecond β Sv C)
    hf₁ hg₁ hf₂ hg₂ hfa₁ hgb₁ hfa₂ hgb₂ hfi₁ hgi₁ hfi₂ hgi₂
  rw [native_replica_marked_placement_component_integrand_split]
  exact hFactor

/-! Concrete placements of the two observable marks.  These are exact
pointwise instances of the generic placement split above; the integral
factorization hypotheses are deliberately supplied by the consumer theorem,
so no normalization or Gibbs-law factorization is hidden here. -/

theorem native_replica_p1q2_component_integrand_split
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) :
    (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
    (fun uv =>
      (nativeMarkedPlacementLocalFirst
          (nativeWilsonCMP116Observable p) (fun _ => 1) β Su C uv.1 *
        nativeMarkedPlacementLocalSecond
          (fun _ => 1) (nativeWilsonCMP116Observable q) β Sv C uv.2) *
      (nativeMarkedPlacementOutsideFirst β Su C uv.1 *
        nativeMarkedPlacementOutsideSecond β Sv C uv.2)) := by
  funext uv
  have h := congrFun (native_replica_marked_placement_component_integrand_split
    β Su Sv C (nativeWilsonCMP116Observable p) (fun _ => 1)
      (fun _ => 1) (nativeWilsonCMP116Observable q)) uv
  dsimp [nativeMarkedPlacementLocalFirst, nativeMarkedPlacementLocalSecond,
    nativeMarkedPlacementOutsideFirst, nativeMarkedPlacementOutsideSecond,
    nativeMayerProductOnLinks] at h ⊢
  calc
    _ = _ := by ring
    _ = _ := h
    _ = _ := by ring

theorem native_replica_mayer_integrand_eq_signed_marked_placements
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (uv : NativeLinks L × NativeLinks L) :
    nativeReplicaMayerIntegrand β p q Su Sv uv =
      ((nativeWilsonCMP116Observable p) uv.1 *
          (nativeWilsonCMP116Observable q) uv.1 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) -
      ((nativeWilsonCMP116Observable p) uv.1 *
          (nativeWilsonCMP116Observable q) uv.2 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) -
      ((nativeWilsonCMP116Observable p) uv.2 *
          (nativeWilsonCMP116Observable q) uv.1 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) +
      ((nativeWilsonCMP116Observable p) uv.2 *
          (nativeWilsonCMP116Observable q) uv.2 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) := by
  dsimp [nativeReplicaMayerIntegrand]
  ring

theorem native_replica_marked_component_outside_support_disjoint
    {L : ℕ} [NeZero L]
    (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) :
    Disjoint
      (nativeReplicaLinkSupport (nativeReplicaMarkedComponent Su Sv p q))
      (nativeReplicaLinkSupport
        ((Su \ nativeReplicaMarkedComponent Su Sv p q) ∪
          (Sv \ nativeReplicaMarkedComponent Su Sv p q))) := by
  let C := nativeReplicaMarkedComponent Su Sv p q
  let A : Finset (NativeLinkCoordinate L) := nativeReplicaLinkSupport C
  let B : Finset (NativeLinkCoordinate L) :=
    nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))
  have hSu : Su ⊆ nativeReplicaPlaquetteUnion Su Sv p q := by
    intro r hr
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
  have hSv : Sv ⊆ nativeReplicaPlaquetteUnion Su Sv p q := by
    intro r hr
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨r, hr, her⟩ := Finset.mem_biUnion.mp heB
    have hrC : r ∉ C := by
      intro hrc
      rcases Finset.mem_union.mp hr with hrs | hrsv
      · exact (Finset.mem_sdiff.mp hrs).2 hrc
      · exact (Finset.mem_sdiff.mp hrsv).2 hrc
    have hrT : r ∈ nativeReplicaPlaquetteUnion Su Sv p q := by
      rcases Finset.mem_union.mp hr with hrSu | hrSv
      · exact hSu (Finset.mem_sdiff.mp hrSu).1
      · exact hSv (Finset.mem_sdiff.mp hrSv).1
    have hdis := nativeReplica_marked_component_support_disjoint_of_not_mem
      Su Sv p q r hrT hrC
    have hdisA : Disjoint (nativePlaquetteSupport r) A := by
      simpa [A, C] using hdis
    exact Finset.disjoint_left.mp hdisA her heA
  simpa [A, B, C] using hAB

theorem native_replica_p2q1_component_integrand_split
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) :
    (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
    (fun uv =>
      (nativeMarkedPlacementLocalFirst
          (fun _ => 1) (nativeWilsonCMP116Observable q) β Su C uv.1 *
        nativeMarkedPlacementLocalSecond
          (nativeWilsonCMP116Observable p) (fun _ => 1) β Sv C uv.2) *
      (nativeMarkedPlacementOutsideFirst β Su C uv.1 *
        nativeMarkedPlacementOutsideSecond β Sv C uv.2)) := by
  funext uv
  have h := congrFun (native_replica_marked_placement_component_integrand_split
    β Su Sv C (fun _ => 1) (nativeWilsonCMP116Observable q)
      (nativeWilsonCMP116Observable p) (fun _ => 1)) uv
  dsimp [nativeMarkedPlacementLocalFirst, nativeMarkedPlacementLocalSecond,
    nativeMarkedPlacementOutsideFirst, nativeMarkedPlacementOutsideSecond,
    nativeMayerProductOnLinks] at h ⊢
  calc
    _ = _ := by ring
    _ = _ := h
    _ = _ := by ring

theorem native_replica_p2q2_component_integrand_split
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) :
    (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
    (fun uv =>
      (nativeMarkedPlacementLocalFirst
          (fun _ => 1) (fun _ => 1) β Su C uv.1 *
        nativeMarkedPlacementLocalSecond
          (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
            β Sv C uv.2) *
      (nativeMarkedPlacementOutsideFirst β Su C uv.1 *
        nativeMarkedPlacementOutsideSecond β Sv C uv.2)) := by
  funext uv
  have h := congrFun (native_replica_marked_placement_component_integrand_split
    β Su Sv C (fun _ => 1) (fun _ => 1)
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)) uv
  dsimp [nativeMarkedPlacementLocalFirst, nativeMarkedPlacementLocalSecond,
    nativeMarkedPlacementOutsideFirst, nativeMarkedPlacementOutsideSecond,
    nativeMayerProductOnLinks] at h ⊢
  calc
    _ = _ := by ring
    _ = _ := h
    _ = _ := by ring

private theorem nativeObservableMayerProduct_integrable
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (S : Finset (NativePlaquetteIndex L)) :
    Integrable (fun links =>
      (nativeWilsonCMP116Observable p) links *
        (nativeWilsonCMP116Observable q) links *
        nativeMayerProductOnLinks β S links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) := by
  have hpMeas : Measurable (nativeWilsonCMP116Observable p) :=
    (nativeWilsonCMP116Observable p).measurable
  have hqMeas : Measurable (nativeWilsonCMP116Observable q) :=
    (nativeWilsonCMP116Observable q).measurable
  refine Integrable.of_bound
    ((hpMeas.mul hqMeas).mul
      (nativeMayerProductOnLinks_measurable β S)).aestronglyMeasurable
    (4 * ((Real.exp (|β| * 2) - 1) ^ S.card)) ?_
  filter_upwards with links
  have hp := native_wilson_plaquette_observable_bounds p links
  have hq := native_wilson_plaquette_observable_bounds q links
  have hprod := native_wilson_mayer_product_abs_le L β S links
  rw [Finset.abs_prod] at hprod
  have hp' : 0 ≤ (nativeWilsonCMP116Observable p) links ∧
      (nativeWilsonCMP116Observable p) links ≤ 2 := by
    change 0 ≤ nativeWilsonPlaquetteObservable p links ∧
      nativeWilsonPlaquetteObservable p links ≤ 2
    exact hp
  have hq' : 0 ≤ (nativeWilsonCMP116Observable q) links ∧
      (nativeWilsonCMP116Observable q) links ≤ 2 := by
    change 0 ≤ nativeWilsonPlaquetteObservable q links ∧
      nativeWilsonPlaquetteObservable q links ≤ 2
    exact hq
  dsimp
  change |(nativeWilsonCMP116Observable p) links *
      (nativeWilsonCMP116Observable q) links *
      nativeMayerProductOnLinks β S links| ≤
    4 * ((Real.exp (|β| * 2) - 1) ^ S.card)
  rw [abs_mul, abs_mul, abs_of_nonneg hp'.1, abs_of_nonneg hq'.1]
  calc
    (nativeWilsonCMP116Observable p) links *
        (nativeWilsonCMP116Observable q) links *
        |nativeMayerProductOnLinks β S links| ≤
      2 * 2 * |nativeMayerProductOnLinks β S links| := by
        calc
          (nativeWilsonCMP116Observable p) links *
              (nativeWilsonCMP116Observable q) links *
              |nativeMayerProductOnLinks β S links| ≤
            2 * (nativeWilsonCMP116Observable q) links *
              |nativeMayerProductOnLinks β S links| := by
                gcongr
                · exact hq'.1
                · exact hp'.2
          _ ≤ 2 * 2 * |nativeMayerProductOnLinks β S links| := by
                gcongr
                exact hq'.2
    _ ≤ 2 * 2 * ((Real.exp (|β| * 2) - 1) ^ S.card) := by
      gcongr
      change |∏ r ∈ S, nativeWilsonMayerActivity L β r links| ≤
        (Real.exp (|β| * 2) - 1) ^ S.card
      rw [Finset.abs_prod]
      exact hprod
    _ = 4 * ((Real.exp (|β| * 2) - 1) ^ S.card) := by ring

private theorem nativeObservableMayerProduct_single_integrable
    {L : ℕ} [NeZero L] (β : ℝ)
    (p : NativePlaquetteIndex L)
    (S : Finset (NativePlaquetteIndex L)) :
    Integrable (fun links =>
      (nativeWilsonCMP116Observable p) links *
        nativeMayerProductOnLinks β S links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) := by
  have hpMeas : Measurable (nativeWilsonCMP116Observable p) :=
    (nativeWilsonCMP116Observable p).measurable
  refine Integrable.of_bound
    (hpMeas.mul (nativeMayerProductOnLinks_measurable β S)).aestronglyMeasurable
    (2 * ((Real.exp (|β| * 2) - 1) ^ S.card)) ?_
  filter_upwards with links
  have hp := native_wilson_plaquette_observable_bounds p links
  have hprod := native_wilson_mayer_product_abs_le L β S links
  rw [Finset.abs_prod] at hprod
  have hp' : 0 ≤ (nativeWilsonCMP116Observable p) links ∧
      (nativeWilsonCMP116Observable p) links ≤ 2 := by
    change 0 ≤ nativeWilsonPlaquetteObservable p links ∧
      nativeWilsonPlaquetteObservable p links ≤ 2
    exact hp
  dsimp
  change |(nativeWilsonCMP116Observable p) links *
      nativeMayerProductOnLinks β S links| ≤
    2 * ((Real.exp (|β| * 2) - 1) ^ S.card)
  rw [abs_mul, abs_of_nonneg hp'.1]
  calc
    (nativeWilsonCMP116Observable p) links *
        |nativeMayerProductOnLinks β S links| ≤
      2 * |nativeMayerProductOnLinks β S links| := by
        gcongr
        exact hp'.2
    _ ≤ 2 * ((Real.exp (|β| * 2) - 1) ^ S.card) := by
      gcongr
      change |∏ r ∈ S, nativeWilsonMayerActivity L β r links| ≤
        (Real.exp (|β| * 2) - 1) ^ S.card
      rw [Finset.abs_prod]
      exact hprod

theorem native_replica_marked_monomials_integrable
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L)) :
    (Integrable (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2))
      nativeReplicaHaarPairMeasure) ∧
    (Integrable (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2))
      nativeReplicaHaarPairMeasure) ∧
    (Integrable (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2))
      nativeReplicaHaarPairMeasure) ∧
    (Integrable (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2))
      nativeReplicaHaarPairMeasure) := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  have hPQSu := nativeObservableMayerProduct_integrable β p q Su
  have hPSu := nativeObservableMayerProduct_single_integrable β p Su
  have hQSu := nativeObservableMayerProduct_single_integrable β q Su
  have hPQSv := nativeObservableMayerProduct_integrable β p q Sv
  have hPSv := nativeObservableMayerProduct_single_integrable β p Sv
  have hQSv := nativeObservableMayerProduct_single_integrable β q Sv
  have hSu := nativeMayerProductOnLinks_integrable β Su
  have hSv := nativeMayerProductOnLinks_integrable β Sv
  constructor
  · have hh := hPQSu.mul_prod hSv
    convert hh using 1 <;>
      dsimp [nativeReplicaHaarPairMeasure, μ, nativeMayerProductOnLinks] <;>
      try { funext uv; ring }
  constructor
  · have hh := hPSu.mul_prod hQSv
    convert hh using 1 <;>
      dsimp [nativeReplicaHaarPairMeasure, μ, nativeMayerProductOnLinks] <;>
      try { funext uv; ring }
  constructor
  · have hh := hQSu.mul_prod hPSv
    convert hh using 1 <;>
      dsimp [nativeReplicaHaarPairMeasure, μ, nativeMayerProductOnLinks] <;>
      try { funext uv; ring }
  · have hh := hSu.mul_prod hPQSv
    convert hh using 1 <;>
      dsimp [nativeReplicaHaarPairMeasure, μ, nativeMayerProductOnLinks] <;>
      try { funext uv; ring }


theorem native_replica_p1q1_component_integral_factorizes
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    let C := nativeReplicaMarkedComponent Su Sv p q
    let A := nativeReplicaLinkSupport C
    let B := nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))
    let f₁ := nativeMarkedP1Q1LocalFirst β p q Su C
    let g₁ := nativeMarkedP1Q1OutsideFirst β Su C
    let f₂ := nativeMarkedP1Q1LocalSecond β Sv C
    let g₂ := nativeMarkedP1Q1OutsideSecond β Sv C
    (∫ uv : NativeLinks L × NativeLinks L,
      ((nativeWilsonCMP116Observable p) uv.1) *
        ((nativeWilsonCMP116Observable q) uv.1) *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) =
      (∫ x, f₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, g₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, f₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, g₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) := by
  dsimp
  let C := nativeReplicaMarkedComponent Su Sv p q
  let A : Finset (NativeLinkCoordinate L) := nativeReplicaLinkSupport C
  let B : Finset (NativeLinkCoordinate L) :=
    nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))
  have hpC : p ∈ C := nativeReplicaMarkedComponent_mem Su Sv p q
  have hqC : q ∈ C := by
    exact native_replica_marked_component_q_mem_of_connected Su Sv p q hconn
  have hAB0 := native_replica_marked_component_outside_support_disjoint
    Su Sv p q
  have hAB : Disjoint A B := by
    simpa [A, B, C] using hAB0
  have hSuC : Su ∩ C ⊆ C := by intro r hr; exact (Finset.mem_inter.mp hr).2
  have hSvC : Sv ∩ C ⊆ C := by intro r hr; exact (Finset.mem_inter.mp hr).2
  have hpSupport : nativePlaquetteSupport p ⊆ A := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨p, hpC, he⟩
  have hqSupport : nativePlaquetteSupport q ⊆ A := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨q, hqC, he⟩
  have hLocalFirst : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) →
      nativeMarkedP1Q1LocalFirst β p q Su C u =
        nativeMarkedP1Q1LocalFirst β p q Su C v := by
    intro u v huv
    unfold nativeMarkedP1Q1LocalFirst
    have hpObs : nativeWilsonCMP116Observable p u =
        nativeWilsonCMP116Observable p v := by
      change nativeWilsonPlaquetteObservable p u =
        nativeWilsonPlaquetteObservable p v
      exact native_wilson_plaquette_observable_congr_of_agree_on_support p u v
        (fun x μ hp => huv (x, μ) (hpSupport hp))
    have hqObs : nativeWilsonCMP116Observable q u =
        nativeWilsonCMP116Observable q v := by
      change nativeWilsonPlaquetteObservable q u =
        nativeWilsonPlaquetteObservable q v
      exact native_wilson_plaquette_observable_congr_of_agree_on_support q u v
        (fun x μ hq => huv (x, μ) (hqSupport hq))
    have hProd := nativeMayerProductOnLinks_agree β (Su ∩ C) A
      (by
        intro z hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨r, hSuC hr, hzr⟩)
      u v huv
    rw [hpObs, hqObs, hProd]
  have hLocalSecond : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) →
      nativeMarkedP1Q1LocalSecond β Sv C u =
        nativeMarkedP1Q1LocalSecond β Sv C v := by
    intro u v huv
    exact nativeMayerProductOnLinks_agree β (Sv ∩ C) A
      (by
        intro z hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨r, hSvC hr, hzr⟩)
      u v huv
  have hOutsideFirst : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) →
      nativeMarkedP1Q1OutsideFirst β Su C u =
        nativeMarkedP1Q1OutsideFirst β Su C v := by
    intro u v huv
    exact nativeMayerProductOnLinks_agree β (Su \ C) B
      (by
        intro z hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ hr, hzr⟩)
      u v huv
  have hOutsideSecond : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) →
      nativeMarkedP1Q1OutsideSecond β Sv C u =
        nativeMarkedP1Q1OutsideSecond β Sv C v := by
    intro u v huv
    exact nativeMayerProductOnLinks_agree β (Sv \ C) B
      (by
        intro z hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hzr⟩)
      u v huv
  have hMeasObsP : Measurable (nativeWilsonCMP116Observable p) :=
    (nativeWilsonCMP116Observable p).measurable
  have hMeasObsQ : Measurable (nativeWilsonCMP116Observable q) :=
    (nativeWilsonCMP116Observable q).measurable
  have hMeasLocalFirst : Measurable (nativeMarkedP1Q1LocalFirst β p q Su C) := by
    exact (hMeasObsP.mul hMeasObsQ).mul
      (nativeMayerProductOnLinks_measurable β (Su ∩ C))
  have hMeasLocalSecond : Measurable (nativeMarkedP1Q1LocalSecond β Sv C) :=
    nativeMayerProductOnLinks_measurable β (Sv ∩ C)
  have hMeasOutsideFirst : Measurable (nativeMarkedP1Q1OutsideFirst β Su C) :=
    nativeMayerProductOnLinks_measurable β (Su \ C)
  have hMeasOutsideSecond : Measurable (nativeMarkedP1Q1OutsideSecond β Sv C) :=
    nativeMayerProductOnLinks_measurable β (Sv \ C)
  have hIntLocalSecond : Integrable (nativeMarkedP1Q1LocalSecond β Sv C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) :=
    nativeMayerProductOnLinks_integrable β (Sv ∩ C)
  have hIntOutsideFirst : Integrable (nativeMarkedP1Q1OutsideFirst β Su C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) :=
    nativeMayerProductOnLinks_integrable β (Su \ C)
  have hIntOutsideSecond : Integrable (nativeMarkedP1Q1OutsideSecond β Sv C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) :=
    nativeMayerProductOnLinks_integrable β (Sv \ C)
  have hIntLocalFirst : Integrable (nativeMarkedP1Q1LocalFirst β p q Su C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) := by
    refine Integrable.of_bound hMeasLocalFirst.aestronglyMeasurable
      (4 * ((Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card)) ?_
    filter_upwards with links
    have hp := native_wilson_plaquette_observable_bounds p links
    have hq := native_wilson_plaquette_observable_bounds q links
    have hp' : 0 ≤ (nativeWilsonCMP116Observable p) links ∧
        (nativeWilsonCMP116Observable p) links ≤ 2 := by
      change 0 ≤ nativeWilsonPlaquetteObservable p links ∧
        nativeWilsonPlaquetteObservable p links ≤ 2
      exact hp
    have hq' : 0 ≤ (nativeWilsonCMP116Observable q) links ∧
        (nativeWilsonCMP116Observable q) links ≤ 2 := by
      change 0 ≤ nativeWilsonPlaquetteObservable q links ∧
        nativeWilsonPlaquetteObservable q links ≤ 2
      exact hq
    have hprod := native_wilson_mayer_product_abs_le L β (Su ∩ C) links
    rw [Finset.abs_prod] at hprod
    have hprod' : |∏ r ∈ Su ∩ C,
        nativeWilsonMayerActivity L β r links| ≤
        (Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card := by
      rw [Finset.abs_prod]
      exact hprod
    dsimp [nativeMarkedP1Q1LocalFirst]
    change |nativeWilsonPlaquetteObservable p links *
      nativeWilsonPlaquetteObservable q links *
      nativeMayerProductOnLinks β (Su ∩ C) links| ≤
      4 * ((Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card)
    rw [abs_mul, abs_mul]
    rw [abs_of_nonneg hp.1, abs_of_nonneg hq.1]
    calc
      nativeWilsonPlaquetteObservable p links *
          nativeWilsonPlaquetteObservable q links *
          |∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r links| ≤
          2 * 2 * ((Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card) := by
            calc
              nativeWilsonPlaquetteObservable p links *
                  nativeWilsonPlaquetteObservable q links *
                  |∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r links| ≤
                  2 * nativeWilsonPlaquetteObservable q links *
                    |∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r links| := by
                gcongr
                · exact hq.1
                · exact hp.2
              _ ≤ 2 * 2 *
                    |∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r links| := by
                gcongr
                exact hq.2
              _ ≤ 2 * 2 * ((Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card) := by
                gcongr
      _ = 4 * ((Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card) := by ring
  have hFactor := native_replica_pair_local_outside_integral_factorizes
    A B hAB
    (nativeMarkedP1Q1LocalFirst β p q Su C)
    (nativeMarkedP1Q1OutsideFirst β Su C)
    (nativeMarkedP1Q1LocalSecond β Sv C)
    (nativeMarkedP1Q1OutsideSecond β Sv C)
    hMeasLocalFirst hMeasOutsideFirst hMeasLocalSecond hMeasOutsideSecond
    hLocalFirst hOutsideFirst hLocalSecond hOutsideSecond
    hIntLocalFirst hIntOutsideFirst hIntLocalSecond hIntOutsideSecond
  rw [native_replica_p1q1_component_integrand_split β p q Su Sv C hSuC hSvC]
  exact hFactor

theorem native_replica_p1q2_component_integral_factorizes
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    let C := nativeReplicaMarkedComponent Su Sv p q
    let A := nativeReplicaLinkSupport C
    let B := nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))
    let f₁ := nativeMarkedPlacementLocalFirst
      (nativeWilsonCMP116Observable p) (fun _ => 1) β Su C
    let g₁ := nativeMarkedPlacementOutsideFirst β Su C
    let f₂ := nativeMarkedPlacementLocalSecond
      (fun _ => 1) (nativeWilsonCMP116Observable q) β Sv C
    let g₂ := nativeMarkedPlacementOutsideSecond β Sv C
    (∫ uv : NativeLinks L × NativeLinks L,
      ((nativeWilsonCMP116Observable p) uv.1) *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      ((nativeWilsonCMP116Observable q) uv.2) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) =
      (∫ x, f₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, g₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, f₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, g₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) := by
  dsimp
  let C := nativeReplicaMarkedComponent Su Sv p q
  let A : Finset (NativeLinkCoordinate L) := nativeReplicaLinkSupport C
  let B : Finset (NativeLinkCoordinate L) :=
    nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))
  have hpC : p ∈ C := nativeReplicaMarkedComponent_mem Su Sv p q
  have hqC : q ∈ C :=
    native_replica_marked_component_q_mem_of_connected Su Sv p q hconn
  have hAB0 := native_replica_marked_component_outside_support_disjoint
    Su Sv p q
  have hAB : Disjoint A B := by simpa [A, B, C] using hAB0
  have hLocalFirst : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) →
      nativeMarkedPlacementLocalFirst
          (nativeWilsonCMP116Observable p) (fun _ => 1) β Su C u =
        nativeMarkedPlacementLocalFirst
          (nativeWilsonCMP116Observable p) (fun _ => 1) β Su C v := by
    intro u v huv
    unfold nativeMarkedPlacementLocalFirst
    have hpSupport : nativePlaquetteSupport p ⊆ A := by
      intro e he
      exact Finset.mem_biUnion.mpr ⟨p, hpC, he⟩
    have hpObs : nativeWilsonCMP116Observable p u =
        nativeWilsonCMP116Observable p v := by
      change nativeWilsonPlaquetteObservable p u =
        nativeWilsonPlaquetteObservable p v
      exact native_wilson_plaquette_observable_congr_of_agree_on_support p u v
        (fun x μ hp => huv (x, μ) (hpSupport hp))
    have hProd := nativeMayerProductOnLinks_agree β (Su ∩ C) A
      (by
        intro z hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hr).2, hzr⟩)
      u v huv
    rw [hpObs, hProd]
  have hLocalSecond : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) →
      nativeMarkedPlacementLocalSecond
          (fun _ => 1) (nativeWilsonCMP116Observable q) β Sv C u =
        nativeMarkedPlacementLocalSecond
          (fun _ => 1) (nativeWilsonCMP116Observable q) β Sv C v := by
    intro u v huv
    unfold nativeMarkedPlacementLocalSecond
    have hqSupport : nativePlaquetteSupport q ⊆ A := by
      intro e he
      exact Finset.mem_biUnion.mpr ⟨q, hqC, he⟩
    have hqObs : nativeWilsonCMP116Observable q u =
        nativeWilsonCMP116Observable q v := by
      change nativeWilsonPlaquetteObservable q u =
        nativeWilsonPlaquetteObservable q v
      exact native_wilson_plaquette_observable_congr_of_agree_on_support q u v
        (fun x μ hq => huv (x, μ) (hqSupport hq))
    have hProd := nativeMayerProductOnLinks_agree β (Sv ∩ C) A
      (by
        intro z hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hr).2, hzr⟩)
      u v huv
    rw [hProd, hqObs]
  have hOutsideFirst : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) →
      nativeMarkedPlacementOutsideFirst β Su C u =
        nativeMarkedPlacementOutsideFirst β Su C v := by
    intro u v huv
    exact nativeMayerProductOnLinks_agree β (Su \ C) B
      (by
        intro z hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ hr, hzr⟩)
      u v huv
  have hOutsideSecond : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) →
      nativeMarkedPlacementOutsideSecond β Sv C u =
        nativeMarkedPlacementOutsideSecond β Sv C v := by
    intro u v huv
    exact nativeMayerProductOnLinks_agree β (Sv \ C) B
      (by
        intro z hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hzr⟩)
      u v huv
  have hMeasObsP : Measurable (nativeWilsonCMP116Observable p) :=
    (nativeWilsonCMP116Observable p).measurable
  have hMeasObsQ : Measurable (nativeWilsonCMP116Observable q) :=
    (nativeWilsonCMP116Observable q).measurable
  have hMeasLocalFirst : Measurable (nativeMarkedPlacementLocalFirst
      (nativeWilsonCMP116Observable p) (fun _ => 1) β Su C) := by
    exact (hMeasObsP.mul measurable_const).mul
      (nativeMayerProductOnLinks_measurable β (Su ∩ C))
  have hMeasLocalSecond : Measurable (nativeMarkedPlacementLocalSecond
      (fun _ => 1) (nativeWilsonCMP116Observable q) β Sv C) := by
    exact (measurable_const.mul hMeasObsQ).mul
      (nativeMayerProductOnLinks_measurable β (Sv ∩ C))
  have hMeasOutsideFirst : Measurable (nativeMarkedPlacementOutsideFirst β Su C) :=
    nativeMayerProductOnLinks_measurable β (Su \ C)
  have hMeasOutsideSecond : Measurable (nativeMarkedPlacementOutsideSecond β Sv C) :=
    nativeMayerProductOnLinks_measurable β (Sv \ C)
  have hIntOutsideFirst : Integrable (nativeMarkedPlacementOutsideFirst β Su C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) :=
    nativeMayerProductOnLinks_integrable β (Su \ C)
  have hIntOutsideSecond : Integrable (nativeMarkedPlacementOutsideSecond β Sv C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) :=
    nativeMayerProductOnLinks_integrable β (Sv \ C)
  have hIntLocalFirst : Integrable (nativeMarkedPlacementLocalFirst
      (nativeWilsonCMP116Observable p) (fun _ => 1) β Su C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) := by
    refine Integrable.of_bound hMeasLocalFirst.aestronglyMeasurable
      (2 * ((Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card)) ?_
    filter_upwards with links
    have hp := native_wilson_plaquette_observable_bounds p links
    have hprod := native_wilson_mayer_product_abs_le L β (Su ∩ C) links
    rw [Finset.abs_prod] at hprod
    dsimp [nativeMarkedPlacementLocalFirst]
    simp only [mul_one]
    have hp' : 0 ≤ (nativeWilsonCMP116Observable p) links ∧
        (nativeWilsonCMP116Observable p) links ≤ 2 := by
      change 0 ≤ nativeWilsonPlaquetteObservable p links ∧
        nativeWilsonPlaquetteObservable p links ≤ 2
      exact hp
    change |(nativeWilsonCMP116Observable p) links *
      nativeMayerProductOnLinks β (Su ∩ C) links| ≤
      2 * ((Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card)
    rw [abs_mul, abs_of_nonneg hp'.1]
    calc
      (nativeWilsonCMP116Observable p) links *
          |nativeMayerProductOnLinks β (Su ∩ C) links| ≤
          2 * |nativeMayerProductOnLinks β (Su ∩ C) links| := by
            gcongr
            exact hp'.2
      _ ≤ 2 * ((Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card) := by
            gcongr
            change |∏ r ∈ Su ∩ C,
              nativeWilsonMayerActivity L β r links| ≤
              (Real.exp (|β| * 2) - 1) ^ (Su ∩ C).card
            rw [Finset.abs_prod]
            exact hprod
  have hIntLocalSecond : Integrable (nativeMarkedPlacementLocalSecond
      (fun _ => 1) (nativeWilsonCMP116Observable q) β Sv C)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) := by
    refine Integrable.of_bound hMeasLocalSecond.aestronglyMeasurable
      (2 * ((Real.exp (|β| * 2) - 1) ^ (Sv ∩ C).card)) ?_
    filter_upwards with links
    have hq := native_wilson_plaquette_observable_bounds q links
    have hprod := native_wilson_mayer_product_abs_le L β (Sv ∩ C) links
    rw [Finset.abs_prod] at hprod
    dsimp [nativeMarkedPlacementLocalSecond]
    simp only [one_mul]
    have hq' : 0 ≤ (nativeWilsonCMP116Observable q) links ∧
        (nativeWilsonCMP116Observable q) links ≤ 2 := by
      change 0 ≤ nativeWilsonPlaquetteObservable q links ∧
        nativeWilsonPlaquetteObservable q links ≤ 2
      exact hq
    change |(nativeWilsonCMP116Observable q) links *
      nativeMayerProductOnLinks β (Sv ∩ C) links| ≤
      2 * ((Real.exp (|β| * 2) - 1) ^ (Sv ∩ C).card)
    rw [abs_mul, abs_of_nonneg hq'.1]
    calc
      (nativeWilsonCMP116Observable q) links *
          |nativeMayerProductOnLinks β (Sv ∩ C) links| ≤
          2 * |nativeMayerProductOnLinks β (Sv ∩ C) links| := by
            gcongr
            exact hq'.2
      _ ≤ 2 * ((Real.exp (|β| * 2) - 1) ^ (Sv ∩ C).card) := by
            gcongr
            change |∏ r ∈ Sv ∩ C,
              nativeWilsonMayerActivity L β r links| ≤
              (Real.exp (|β| * 2) - 1) ^ (Sv ∩ C).card
            rw [Finset.abs_prod]
            exact hprod
  have hFactor := native_replica_marked_placement_component_integral_factorizes
    β Su Sv C hAB
    (nativeWilsonCMP116Observable p) (fun _ => 1)
    (fun _ => 1) (nativeWilsonCMP116Observable q)
    hMeasLocalFirst hMeasOutsideFirst hMeasLocalSecond hMeasOutsideSecond
    hLocalFirst hOutsideFirst hLocalSecond hOutsideSecond
    hIntLocalFirst hIntOutsideFirst hIntLocalSecond hIntOutsideSecond
  simpa only [one_mul, mul_one] using hFactor

private theorem native_replica_marked_component_eq_of_connected
    {L : ℕ} [NeZero L]
    (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L)
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    nativeReplicaMarkedComponent Su Sv p q =
      nativeReplicaMarkedComponent Su Sv q p := by
  let Tpq := nativeReplicaPlaquetteUnion Su Sv p q
  let Tqp := nativeReplicaPlaquetteUnion Su Sv q p
  have hT : Tpq = Tqp := by
    ext r
    simp [Tpq, Tqp, nativeReplicaPlaquetteUnion]
    tauto
  have hpTpq : p ∈ Tpq := by simp [Tpq, nativeReplicaPlaquetteUnion]
  have hqTpq : q ∈ Tpq := by simp [Tpq, nativeReplicaPlaquetteUnion]
  have hpTqp : p ∈ Tqp := by simp [Tqp, nativeReplicaPlaquetteUnion]
  have hqTqp : q ∈ Tqp := by simp [Tqp, nativeReplicaPlaquetteUnion]
  have hconnTpq :
      (nativePlaquetteGraph Tpq).Reachable
        ⟨p, hpTpq⟩ ⟨q, hqTpq⟩ := by
    simpa [Tpq, nativeReplicaPlaquetteUnion] using hconn
  have hpq :
      (nativePlaquetteGraph Tpq).connectedComponentMk ⟨p, hpTpq⟩ =
        (nativePlaquetteGraph Tpq).connectedComponentMk ⟨q, hqTpq⟩ := by
    rw [SimpleGraph.ConnectedComponent.eq]
    exact hconnTpq
  have hconnTqp :
      (nativePlaquetteGraph Tqp).Reachable
        ⟨q, hqTqp⟩ ⟨p, hpTqp⟩ := by
    have hiff := nativePlaquetteGraph_reachable_eq_of_finset_eq
      hT.symm q p hqTqp hpTqp hqTpq hpTpq
    exact hiff.mpr hconnTpq.symm
  have hqp :
      (nativePlaquetteGraph Tqp).connectedComponentMk ⟨q, hqTqp⟩ =
        (nativePlaquetteGraph Tqp).connectedComponentMk ⟨p, hpTqp⟩ := by
    rw [SimpleGraph.ConnectedComponent.eq]
    exact hconnTqp
  have hP :
      nativeComponentFinset Tpq
          ((nativePlaquetteGraph Tpq).connectedComponentMk ⟨p, hpTpq⟩) =
        nativeComponentFinset Tqp
          ((nativePlaquetteGraph Tqp).connectedComponentMk ⟨p, hpTqp⟩) :=
    nativeComponentFinset_eq_of_finset_eq hT p hpTpq hpTqp
  have hQ :
      nativeComponentFinset Tqp
          ((nativePlaquetteGraph Tqp).connectedComponentMk ⟨p, hpTqp⟩) =
        nativeComponentFinset Tqp
          ((nativePlaquetteGraph Tqp).connectedComponentMk ⟨q, hqTqp⟩) :=
    congrArg (nativeComponentFinset Tqp) hqp.symm
  have hbase := hP.trans hQ
  simpa [nativeReplicaMarkedComponent, Tpq, Tqp] using hbase

theorem native_replica_p2q1_component_integral_factorizes
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    let C := nativeReplicaMarkedComponent Su Sv p q
    let f₁ := nativeMarkedPlacementLocalFirst
      (fun _ => 1) (nativeWilsonCMP116Observable q) β Su C
    let g₁ := nativeMarkedPlacementOutsideFirst β Su C
    let f₂ := nativeMarkedPlacementLocalSecond
      (nativeWilsonCMP116Observable p) (fun _ => 1) β Sv C
    let g₂ := nativeMarkedPlacementOutsideSecond β Sv C
    (∫ uv : NativeLinks L × NativeLinks L,
      ((nativeWilsonCMP116Observable p) uv.2) *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      ((nativeWilsonCMP116Observable q) uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) =
      (∫ x, f₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, g₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, f₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, g₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) := by
  dsimp
  have hconn' : nativeReplicaPairConnected Su Sv q p := by
    change (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv q p)).Reachable
      ⟨q, by simp [nativeReplicaPlaquetteUnion]⟩
      ⟨p, by simp [nativeReplicaPlaquetteUnion]⟩
    have hU : nativeReplicaPlaquetteUnion Su Sv p q =
        nativeReplicaPlaquetteUnion Su Sv q p := by
      ext r
      simp [nativeReplicaPlaquetteUnion]
      tauto
    have hiff := nativePlaquetteGraph_reachable_eq_of_finset_eq
      hU.symm q p
      (by simp [nativeReplicaPlaquetteUnion])
      (by simp [nativeReplicaPlaquetteUnion])
      (by simp [nativeReplicaPlaquetteUnion])
      (by simp [nativeReplicaPlaquetteUnion])
    exact hiff.mpr hconn.symm
  have hC := native_replica_marked_component_eq_of_connected Su Sv p q hconn
  have h := native_replica_p1q2_component_integral_factorizes
    β hβ q p Su Sv hconn'
  calc
    (∫ uv : NativeLinks L × NativeLinks L,
      ((nativeWilsonCMP116Observable p) uv.2) *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      ((nativeWilsonCMP116Observable q) uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) =
      (∫ uv : NativeLinks L × NativeLinks L,
        ((nativeWilsonCMP116Observable q) uv.1) *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        ((nativeWilsonCMP116Observable p) uv.2) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
            nativeReplicaHaarPairMeasure) := by
      congr 1
      funext uv
      ring
    _ = _ := by
      simpa [hC.symm, nativeMarkedPlacementLocalFirst,
        nativeMarkedPlacementLocalSecond] using h

theorem native_replica_p2q2_component_integral_factorizes
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    let C := nativeReplicaMarkedComponent Su Sv p q
    let f₁ := nativeMarkedPlacementLocalFirst
      (fun _ => 1) (fun _ => 1) β Su C
    let g₁ := nativeMarkedPlacementOutsideFirst β Su C
    let f₂ := nativeMarkedPlacementLocalSecond
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q) β Sv C
    let g₂ := nativeMarkedPlacementOutsideSecond β Sv C
    (∫ uv : NativeLinks L × NativeLinks L,
      ((nativeWilsonCMP116Observable p) uv.2) *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      ((nativeWilsonCMP116Observable q) uv.2) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) =
      (∫ x, f₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, g₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, f₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x, g₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) := by
  dsimp
  have hconn' : nativeReplicaPairConnected Sv Su p q := by
    change (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Sv Su p q)).Reachable
      ⟨p, by simp [nativeReplicaPlaquetteUnion]⟩
      ⟨q, by simp [nativeReplicaPlaquetteUnion]⟩
    have hU : nativeReplicaPlaquetteUnion Sv Su p q =
        nativeReplicaPlaquetteUnion Su Sv p q := by
      ext r
      simp [nativeReplicaPlaquetteUnion]
      tauto
    have hiff := nativePlaquetteGraph_reachable_eq_of_finset_eq
      hU p q
      (by simp [nativeReplicaPlaquetteUnion])
      (by simp [nativeReplicaPlaquetteUnion])
      (by simp [nativeReplicaPlaquetteUnion])
      (by simp [nativeReplicaPlaquetteUnion])
    exact hiff.mpr hconn
  have hC : nativeReplicaMarkedComponent Sv Su p q =
      nativeReplicaMarkedComponent Su Sv p q := by
    unfold nativeReplicaMarkedComponent
    apply nativeComponentFinset_eq_of_finset_eq
    · ext r
      simp [nativeReplicaPlaquetteUnion]
      tauto
  have h := native_replica_p1q1_component_integral_factorizes
    β hβ p q Sv Su hconn'
  let F : NativeLinks L × NativeLinks L → ℝ := fun uv =>
    ((nativeWilsonCMP116Observable p) uv.1) *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.2)
  have hMP := nativeLinksSwap_measurePreserving (L := L)
    (Finset.univ : Finset (NativeTorusSite L × Fin 4))
  have hMP' : MeasurePreserving
      (nativeLinksSwapEquiv
        (Finset.univ : Finset (NativeTorusSite L × Fin 4)))
      nativeReplicaHaarPairMeasure nativeReplicaHaarPairMeasure := hMP
  have hSwap := hMP'.integral_comp' F
  have hTarget :
      (fun uv : NativeLinks L × NativeLinks L =>
        ((nativeWilsonCMP116Observable p) uv.2) *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        ((nativeWilsonCMP116Observable q) uv.2) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
      (fun uv => F (nativeLinksSwap
        (Finset.univ : Finset (NativeTorusSite L × Fin 4)) uv)) := by
    funext uv
    dsimp [F, nativeLinksSwap]
    simp
    ring
  calc
    (∫ uv : NativeLinks L × NativeLinks L,
        ((nativeWilsonCMP116Observable p) uv.2) *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        ((nativeWilsonCMP116Observable q) uv.2) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
            nativeReplicaHaarPairMeasure) =
      ∫ uv, F (nativeLinksSwap
        (Finset.univ : Finset (NativeTorusSite L × Fin 4)) uv) ∂
          nativeReplicaHaarPairMeasure := by
      rw [← hTarget]
    _ = ∫ uv, F uv ∂nativeReplicaHaarPairMeasure := hSwap
    _ = _ := by
      convert h using 1 <;>
        simp [F, hC, nativeMarkedP1Q1LocalFirst,
        nativeMarkedP1Q1LocalSecond, nativeMarkedP1Q1OutsideFirst,
        nativeMarkedP1Q1OutsideSecond, nativeMarkedPlacementLocalFirst,
        nativeMarkedPlacementLocalSecond, nativeMarkedPlacementOutsideFirst,
        nativeMarkedPlacementOutsideSecond] <;>
        ring

theorem native_replica_mayer_integral_eq_signed_marked_integrals
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (h11 : Integrable (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2))
      nativeReplicaHaarPairMeasure)
    (h12 : Integrable (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2))
      nativeReplicaHaarPairMeasure)
    (h21 : Integrable (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2))
      nativeReplicaHaarPairMeasure)
    (h22 : Integrable (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2))
      nativeReplicaHaarPairMeasure) :
    (∫ uv : NativeLinks L × NativeLinks L,
      nativeReplicaMayerIntegrand β p q Su Sv uv ∂nativeReplicaHaarPairMeasure) =
      (∫ uv, (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) -
      (∫ uv, (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) -
      (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) +
      (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) := by
  calc
    (∫ uv : NativeLinks L × NativeLinks L,
        nativeReplicaMayerIntegrand β p q Su Sv uv ∂nativeReplicaHaarPairMeasure) =
      ∫ uv, ((nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) -
        ((nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) -
        ((nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) +
        ((nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) ∂
          nativeReplicaHaarPairMeasure := by
      apply integral_congr_ae
      filter_upwards with uv
      simpa using
        (native_replica_mayer_integrand_eq_signed_marked_placements
          β p q Su Sv uv)
    _ = ((∫ uv, (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) -
      (∫ uv, (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure)) -
      (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) +
      (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) := by
      calc
        _ = (∫ uv, ((nativeWilsonCMP116Observable p) uv.1 *
          (nativeWilsonCMP116Observable q) uv.1 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) -
          ((nativeWilsonCMP116Observable p) uv.1 *
          (nativeWilsonCMP116Observable q) uv.2 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) -
          ((nativeWilsonCMP116Observable p) uv.2 *
          (nativeWilsonCMP116Observable q) uv.1 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) ∂
            nativeReplicaHaarPairMeasure) +
          (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
            (nativeWilsonCMP116Observable q) uv.2 *
            (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
            (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
              nativeReplicaHaarPairMeasure) := by
          simpa only [Pi.add_apply, Pi.sub_apply] using
            (integral_add ((h11.sub h12).sub h21) h22)
        _ = _ := by
          have hs2 := integral_sub (h11.sub h12) h21
          have hs1 := integral_sub h11 h12
          calc
            _ =
                ((∫ uv, ((nativeWilsonCMP116Observable p) uv.1 *
                  (nativeWilsonCMP116Observable q) uv.1 *
                  (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
                  (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) -
                  ((nativeWilsonCMP116Observable p) uv.1 *
                  (nativeWilsonCMP116Observable q) uv.2 *
                  (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
                  (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) ∂
                    nativeReplicaHaarPairMeasure) -
                (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
                  (nativeWilsonCMP116Observable q) uv.1 *
                  (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
                  (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
                    nativeReplicaHaarPairMeasure) +
                (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
                  (nativeWilsonCMP116Observable q) uv.2 *
                  (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
                  (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
                    nativeReplicaHaarPairMeasure)) := by
              simpa only [Pi.sub_apply] using
                congrArg
                  (fun z =>
                    z + (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
                      (nativeWilsonCMP116Observable q) uv.2 *
                      (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
                      (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
                        nativeReplicaHaarPairMeasure)) hs2
            _ = _ := by
              simpa only [Pi.sub_apply] using
                congrArg
                  (fun z =>
                    z - (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
                      (nativeWilsonCMP116Observable q) uv.1 *
                      (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
                      (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
                        nativeReplicaHaarPairMeasure) +
                    (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
                      (nativeWilsonCMP116Observable q) uv.2 *
                      (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
                      (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
                        nativeReplicaHaarPairMeasure)) hs1

theorem native_replica_mayer_integral_eq_signed_marked_integrals_concrete
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L)) :
    (∫ uv : NativeLinks L × NativeLinks L,
      nativeReplicaMayerIntegrand β p q Su Sv uv ∂nativeReplicaHaarPairMeasure) =
      (∫ uv, (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) -
      (∫ uv, (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) -
      (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) +
      (∫ uv, (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) ∂
          nativeReplicaHaarPairMeasure) := by
  rcases native_replica_marked_monomials_integrable β p q Su Sv with
    ⟨h11, h12, h21, h22⟩
  exact native_replica_mayer_integral_eq_signed_marked_integrals
    β p q Su Sv h11 h12 h21 h22

theorem native_replica_connected_integral_eq_factorized_signed_marked_terms
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    let C := nativeReplicaMarkedComponent Su Sv p q
    (∫ uv : NativeLinks L × NativeLinks L,
      nativeReplicaMayerIntegrand β p q Su Sv uv ∂nativeReplicaHaarPairMeasure) =
      ((∫ x, nativeMarkedP1Q1LocalFirst β p q Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedP1Q1OutsideFirst β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedP1Q1LocalSecond β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedP1Q1OutsideSecond β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) -
      ((∫ x, nativeMarkedPlacementLocalFirst
          (nativeWilsonCMP116Observable p) (fun _ => 1) β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementOutsideFirst β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementLocalSecond
          (fun _ => 1) (nativeWilsonCMP116Observable q) β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementOutsideSecond β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)))) -
      ((∫ x, nativeMarkedPlacementLocalFirst
          (fun _ => 1) (nativeWilsonCMP116Observable q) β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementOutsideFirst β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementLocalSecond
          (nativeWilsonCMP116Observable p) (fun _ => 1) β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementOutsideSecond β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)))) +
      ((∫ x, nativeMarkedPlacementLocalFirst
          (fun _ => 1) (fun _ => 1) β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementOutsideFirst β Su C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementLocalSecond
          (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
            β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
       (∫ x, nativeMarkedPlacementOutsideSecond β Sv C x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))))) := by
  dsimp
  have h11 := native_replica_p1q1_component_integral_factorizes
    β hβ p q Su Sv hconn
  have h12 := native_replica_p1q2_component_integral_factorizes
    β hβ p q Su Sv hconn
  have h21 := native_replica_p2q1_component_integral_factorizes
    β hβ p q Su Sv hconn
  have h22 := native_replica_p2q2_component_integral_factorizes
    β hβ p q Su Sv hconn
  dsimp at h11 h12 h21 h22
  have hs := native_replica_mayer_integral_eq_signed_marked_integrals_concrete
    β p q Su Sv
  have e12 : (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.1 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
      (fun uv =>
        (nativeWilsonCMP116Observable p) uv.1 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (nativeWilsonCMP116Observable q) uv.2 *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) := by
    funext uv
    ring
  have e21 : (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.1 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
      (fun uv =>
        (nativeWilsonCMP116Observable p) uv.2 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (nativeWilsonCMP116Observable q) uv.1 *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) := by
    funext uv
    ring
  have e22 : (fun uv : NativeLinks L × NativeLinks L =>
      (nativeWilsonCMP116Observable p) uv.2 *
        (nativeWilsonCMP116Observable q) uv.2 *
        (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) =
      (fun uv =>
        (nativeWilsonCMP116Observable p) uv.2 *
          (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        (nativeWilsonCMP116Observable q) uv.2 *
          (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)) := by
    funext uv
    ring
  rw [e12, e21, e22, h11, h12, h21, h22] at hs
  exact hs

noncomputable def nativeReplicaFactorizedSignedMarkedNumerator
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) : ℝ :=
  ((∫ x, nativeMarkedP1Q1LocalFirst β p q Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedP1Q1OutsideFirst β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedP1Q1LocalSecond β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedP1Q1OutsideSecond β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) -
  ((∫ x, nativeMarkedPlacementLocalFirst
      (nativeWilsonCMP116Observable p) (fun _ => 1) β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementOutsideFirst β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementLocalSecond
      (fun _ => 1) (nativeWilsonCMP116Observable q) β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementOutsideSecond β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))) -
  ((∫ x, nativeMarkedPlacementLocalFirst
      (fun _ => 1) (nativeWilsonCMP116Observable q) β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementOutsideFirst β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementLocalSecond
      (nativeWilsonCMP116Observable p) (fun _ => 1) β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementOutsideSecond β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))) +
  ((∫ x, nativeMarkedPlacementLocalFirst
      (fun _ => 1) (fun _ => 1) β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementOutsideFirst β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementLocalSecond
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
        β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
   (∫ x, nativeMarkedPlacementOutsideSecond β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))))

theorem native_normalized_connected_replica_cluster_weight_eq_factorized_signed_marked_numerator
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    nativeNormalizedConnectedReplicaClusterWeight β p q (Su, Sv) =
      nativeReplicaFactorizedSignedMarkedNumerator β p q Su Sv
        (nativeReplicaMarkedComponent Su Sv p q) /
        (2 * (nativeWilsonPartition L β)^2) := by
  unfold nativeNormalizedConnectedReplicaClusterWeight
  rw [native_replica_connected_integral_eq_factorized_signed_marked_terms
    β hβ p q Su Sv hconn]
  rfl

/-! The component used by the normalized two-replica weight is a member of the
existing marked-polymer carrier.  This is only a carrier transport: it does
not identify the factorized normalized weight with the unmarked
`nativeConnectedPolymerActivity`. -/

theorem native_replica_marked_component_mem_connected_marked_polymers
    {L : ℕ} [NeZero L]
    (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L)
    (hSu : Su ∈ (nativePlaquetteSet L).powerset)
    (hSv : Sv ∈ (nativePlaquetteSet L).powerset)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    nativeReplicaMarkedComponent Su Sv p q ∈
      nativeConnectedMarkedPolymers L p q := by
  let T := nativeReplicaPlaquetteUnion Su Sv p q
  let C := nativeReplicaMarkedComponent Su Sv p q
  have hCT : C ∈ nativeComponents T := by
    refine Finset.mem_image.mpr ?_
    refine ⟨(nativePlaquetteGraph T).connectedComponentMk
        ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩, ?_⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    change nativeComponentFinset T
        ((nativePlaquetteGraph T).connectedComponentMk
          ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩) = C
    rfl
  have hCconn : nativePlaquetteConnected C := by
    exact nativeComponents_connected T C hCT
  have hTsub : T ⊆ nativePlaquetteSet L := by
    intro r hr
    simp only [T, nativeReplicaPlaquetteUnion, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr
    · rcases hr with hr | hr
      · exact (Finset.mem_powerset.mp hSu) hr
      · exact (Finset.mem_powerset.mp hSv) hr
    · subst r
      exact hp
    · subst r
      exact hq
  have hCsub : C ⊆ nativePlaquetteSet L :=
    (nativeReplicaMarkedComponent_subset_union Su Sv p q).trans hTsub
  have hpC : p ∈ C := by
    exact nativeReplicaMarkedComponent_mem Su Sv p q
  have hqC : q ∈ C := by
    apply mem_nativeComponentFinset_iff.mpr
    refine ⟨by simp [T, nativeReplicaPlaquetteUnion], ?_⟩
    have hreach : (nativePlaquetteGraph T).Reachable
        ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩
        ⟨q, by simp [T, nativeReplicaPlaquetteUnion]⟩ := by
      simpa [T, nativeReplicaPlaquetteUnion] using hconn
    exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
  rw [nativeConnectedMarkedPolymers, Finset.mem_filter]
  refine ⟨?_, hqC⟩
  rw [nativeConnectedRootedPolymers, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, hpC⟩
  rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hCsub, hCconn⟩

/-! Consume the carrier transport in the existing native time-localization
geometry.  The conclusion concerns the actual replica component; it does not
bound its normalized signed weight. -/

theorem native_replica_marked_component_time_dist_lt_card
    {L : ℕ} [NeZero L]
    (p : NativePlaquetteIndex L) (time : ℕ)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hSu : Su ∈ (nativePlaquetteSet L).powerset)
    (hSv : Sv ∈ (nativePlaquetteSet L).powerset)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : nativeTimeTranslateIndex p time ∈ nativePlaquetteSet L)
    (hconn : nativeReplicaPairConnected Su Sv p
      (nativeTimeTranslateIndex p time)) :
    nativePeriodicTimeDistance L time <
      (nativeReplicaMarkedComponent Su Sv p
        (nativeTimeTranslateIndex p time)).card := by
  apply native_marked_polymer_time_dist_lt_card L p time
  exact native_replica_marked_component_mem_connected_marked_polymers
    Su Sv p (nativeTimeTranslateIndex p time) hSu hSv hp hq hconn

/-! A graph-level transport lemma for adding plaquettes which do not touch the
marked component.  This is the structural converse needed before any Mayer
subset resummation over a safe complement can be used. -/

theorem nativeComponentFinset_eq_of_no_crossing
    {L : ℕ}
    (S T C : Finset (NativePlaquetteIndex L))
    (p : NativePlaquetteIndex L)
    (hpS : p ∈ S) (hpT : p ∈ T)
    (hST : S ⊆ T)
    (hC : C = nativeComponentFinset S
      ((nativePlaquetteGraph S).connectedComponentMk ⟨p, hpS⟩))
    (hno : ∀ r ∈ T, r ∉ C →
      Disjoint (nativePlaquetteSupport r) (nativeReplicaLinkSupport C)) :
    nativeComponentFinset T
        ((nativePlaquetteGraph T).connectedComponentMk ⟨p, hpT⟩) = C := by
  classical
  have hCS : C ⊆ S := by
    rw [hC]
    exact nativeComponentFinset_subset _
  have hpC : p ∈ C := by
    rw [hC]
    exact mem_nativeComponentFinset_iff.mpr ⟨hpS, rfl⟩
  have hreach_mono : ∀ {a b : NativePlaquetteIndex L}
      (ha : a ∈ S) (hb : b ∈ S),
      (nativePlaquetteGraph S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
      (nativePlaquetteGraph T).Reachable ⟨a, hST ha⟩ ⟨b, hST hb⟩ := by
    intro a b ha hb hab
    obtain ⟨w⟩ := hab
    let f : nativePlaquetteGraph S →g nativePlaquetteGraph T :=
      { toFun := fun x => ⟨x.1, hST x.2⟩
        map_rel' := by
          intro x y hxy
          exact ⟨fun h => hxy.1 (Subtype.ext (congrArg
            (fun z : ↥T => z.1) h)), hxy.2⟩ }
    exact ⟨w.map f⟩
  apply Finset.Subset.antisymm
  · intro r hr
    have hrT : r ∈ T := nativeComponentFinset_subset _ hr
    by_contra hrC
    have hrootReach : (nativePlaquetteGraph T).Reachable
        ⟨p, hpT⟩ ⟨r, hrT⟩ := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact (mem_nativeComponentFinset_iff.mp hr).2.symm
    obtain ⟨w⟩ := hrootReach
    have hwalk : ∀ {a b : ↥T},
        a.1 ∈ C → (w : (nativePlaquetteGraph T).Walk a b) → b.1 ∈ C := by
      intro a b ha wab
      induction wab with
      | nil => exact ha
      | @cons x y z hxy wyz ih =>
          have hy : y.1 ∈ C := by
            by_contra hyC
            obtain ⟨e, he⟩ := hxy.2
            have hexy := Finset.mem_inter.mp he
            have heC : e ∈ nativeReplicaLinkSupport C :=
              Finset.mem_biUnion.mpr ⟨x.1, ha, hexy.1⟩
            exact Finset.disjoint_left.mp (hno y.1 y.2 hyC)
              hexy.2 heC
          exact ih hy
    exact hrC (hwalk hpC w)
  · intro r hrC
    have hrS : r ∈ S := hCS hrC
    have hrmem : r ∈ nativeComponentFinset S
        ((nativePlaquetteGraph S).connectedComponentMk ⟨p, hpS⟩) := by
      rw [← hC]
      exact hrC
    have hcompS := (mem_nativeComponentFinset_iff.mp hrmem).2
    have hreachS : (nativePlaquetteGraph S).Reachable
        ⟨p, hpS⟩ ⟨r, hrS⟩ := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact hcompS.symm
    have hreachT := hreach_mono hpS hrS hreachS
    apply mem_nativeComponentFinset_iff.mpr
    refine ⟨hST hrS, ?_⟩
    exact (SimpleGraph.ConnectedComponent.eq.mpr hreachT).symm

noncomputable def nativeReplicaSafeComplement
    {L : ℕ} [NeZero L]
    (C : Finset (NativePlaquetteIndex L)) :
    Finset (NativePlaquetteIndex L) :=
  nativePlaquetteSet L \ (C ∪ nativePlaquetteComponentBoundary C)

theorem nativeReplicaSafeComplement_disjoint
    {L : ℕ} [NeZero L]
    (C : Finset (NativePlaquetteIndex L))
    {r : NativePlaquetteIndex L}
    (hr : r ∈ nativeReplicaSafeComplement C) :
    Disjoint (nativePlaquetteSupport r) (nativeReplicaLinkSupport C) := by
  classical
  have hrParts := Finset.mem_sdiff.mp hr
  have hrSet : r ∈ nativePlaquetteSet L := hrParts.1
  have hrNotBoundary : r ∉ nativePlaquetteComponentBoundary C := by
    intro h
    exact hrParts.2 (Finset.mem_union_right C h)
  rw [Finset.disjoint_left]
  intro e her heC
  obtain ⟨s, hsC, hse⟩ := Finset.mem_biUnion.mp heC
  have htouch : nativePlaquetteIncompatible s r := by
    exact ⟨e, Finset.mem_inter.mpr ⟨hse, her⟩⟩
  apply hrNotBoundary
  rw [nativePlaquetteComponentBoundary, Finset.mem_filter]
  exact ⟨hrSet, Finset.mem_biUnion.mpr ⟨s, hsC, by
    simpa [nativeTouchingPlaquettes] using htouch⟩⟩

/-! The safe-complement sum is the exact outside resummation used by the
fiber decomposition below.  This is an identity on the literal native Haar
carrier; it does not estimate the resulting restricted activity integral. -/

theorem native_replica_outside_first_subset_sum_eq_safe_activity_integral
    {L : ℕ} [NeZero L] (β : ℝ)
    (A C : Finset (NativePlaquetteIndex L))
    (hA : A ⊆ C) :
    (∑ E ∈ (nativeReplicaSafeComplement C).powerset,
      ∫ links : NativeLinks L,
        nativeMarkedP1Q1OutsideFirst β (A ∪ E) C links ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))) =
      ∫ links : NativeLinks L,
        (∏ r ∈ nativeReplicaSafeComplement C,
          nativeWilsonPlaquetteActivity L β r links) ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L)) := by
  have hbase :=
    native_mayer_subset_integral_sum_eq_restricted_activity_integral β
      (nativeReplicaSafeComplement C)
  rw [← hbase]
  apply Finset.sum_congr rfl
  intro E hE
  apply integral_congr_ae
  filter_upwards with links
  have hEsub : E ⊆ nativeReplicaSafeComplement C :=
    Finset.mem_powerset.mp hE
  have hdis : Disjoint E C := by
    rw [Finset.disjoint_left]
    intro r hrE hrC
    exact (Finset.mem_sdiff.mp (hEsub hrE)).2
      (Finset.mem_union_left _ hrC)
  have houtside : (A ∪ E) \ C = E := by
    ext r
    constructor
    · intro hr
      have hr' := Finset.mem_sdiff.mp hr
      rcases Finset.mem_union.mp hr'.1 with hrA | hrE
      · exact False.elim (hr'.2 (hA hrA))
      · exact hrE
    · intro hrE
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_union_right _ hrE, ?_⟩
      exact fun hrC => Finset.disjoint_left.mp hdis hrE hrC
  simp [nativeMarkedP1Q1OutsideFirst, nativeMayerProductOnLinks,
    houtside]

theorem native_replica_outside_second_subset_sum_eq_safe_activity_integral
    {L : ℕ} [NeZero L] (β : ℝ)
    (B C : Finset (NativePlaquetteIndex L))
    (hB : B ⊆ C) :
    (∑ E ∈ (nativeReplicaSafeComplement C).powerset,
      ∫ links : NativeLinks L,
        nativeMarkedP1Q1OutsideSecond β (B ∪ E) C links ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))) =
      ∫ links : NativeLinks L,
        (∏ r ∈ nativeReplicaSafeComplement C,
          nativeWilsonPlaquetteActivity L β r links) ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L)) := by
  have hbase :=
    native_mayer_subset_integral_sum_eq_restricted_activity_integral β
      (nativeReplicaSafeComplement C)
  rw [← hbase]
  apply Finset.sum_congr rfl
  intro E hE
  apply integral_congr_ae
  filter_upwards with links
  have hEsub : E ⊆ nativeReplicaSafeComplement C :=
    Finset.mem_powerset.mp hE
  have hdis : Disjoint E C := by
    rw [Finset.disjoint_left]
    intro r hrE hrC
    exact (Finset.mem_sdiff.mp (hEsub hrE)).2
      (Finset.mem_union_left _ hrC)
  have houtside : (B ∪ E) \ C = E := by
    ext r
    constructor
    · intro hr
      have hr' := Finset.mem_sdiff.mp hr
      rcases Finset.mem_union.mp hr'.1 with hrB | hrE
      · exact False.elim (hr'.2 (hB hrB))
      · exact hrE
    · intro hrE
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_union_right _ hrE, ?_⟩
      exact fun hrC => Finset.disjoint_left.mp hdis hrE hrC
  simp [nativeMarkedP1Q1OutsideSecond, nativeMayerProductOnLinks,
    houtside]

theorem native_replica_factorized_signed_marked_safe_double_sum
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (A B C : Finset (NativePlaquetteIndex L))
    (hA : A ⊆ C) (hB : B ⊆ C) :
    (∑ E ∈ (nativeReplicaSafeComplement C).powerset,
      ∑ F ∈ (nativeReplicaSafeComplement C).powerset,
        nativeReplicaFactorizedSignedMarkedNumerator β p q
          (A ∪ E) (B ∪ F) C) =
      (∫ links : NativeLinks L,
        (∏ r ∈ nativeReplicaSafeComplement C,
          nativeWilsonPlaquetteActivity L β r links) ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))) ^ 2 *
        nativeReplicaFactorizedSignedMarkedNumerator β p q A B C := by
  have hAinter : ∀ E ∈ (nativeReplicaSafeComplement C).powerset,
      (A ∪ E) ∩ C = A := by
    intro E hE
    ext r
    constructor
    · intro hr
      have hr' := Finset.mem_inter.mp hr
      rcases Finset.mem_union.mp hr'.1 with hrA | hrE
      · exact hrA
      · exact False.elim ((Finset.mem_sdiff.mp
          (Finset.mem_powerset.mp hE hrE)).2
          (Finset.mem_union_left _ hr'.2))
    · intro hrA
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hrA, hA hrA⟩
  have hBinter : ∀ F ∈ (nativeReplicaSafeComplement C).powerset,
      (B ∪ F) ∩ C = B := by
    intro F hF
    ext r
    constructor
    · intro hr
      have hr' := Finset.mem_inter.mp hr
      rcases Finset.mem_union.mp hr'.1 with hrB | hrF
      · exact hrB
      · exact False.elim ((Finset.mem_sdiff.mp
          (Finset.mem_powerset.mp hF hrF)).2
          (Finset.mem_union_left _ hr'.2))
    · intro hrB
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hrB, hB hrB⟩
  have hAoutside : ∀ E ∈ (nativeReplicaSafeComplement C).powerset,
      (A ∪ E) \ C = E := by
    intro E hE
    have hEsub : E ⊆ nativeReplicaSafeComplement C :=
      Finset.mem_powerset.mp hE
    have hdis : Disjoint E C := by
      rw [Finset.disjoint_left]
      intro r hrE hrC
      exact (Finset.mem_sdiff.mp (hEsub hrE)).2
        (Finset.mem_union_left _ hrC)
    ext r
    constructor
    · intro hr
      have hr' := Finset.mem_sdiff.mp hr
      rcases Finset.mem_union.mp hr'.1 with hrA | hrE
      · exact False.elim (hr'.2 (hA hrA))
      · exact hrE
    · intro hrE
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_union_right _ hrE, ?_⟩
      exact fun hrC => Finset.disjoint_left.mp hdis hrE hrC
  have hBoutside : ∀ F ∈ (nativeReplicaSafeComplement C).powerset,
      (B ∪ F) \ C = F := by
    intro F hF
    have hFsub : F ⊆ nativeReplicaSafeComplement C :=
      Finset.mem_powerset.mp hF
    have hdis : Disjoint F C := by
      rw [Finset.disjoint_left]
      intro r hrF hrC
      exact (Finset.mem_sdiff.mp (hFsub hrF)).2
        (Finset.mem_union_left _ hrC)
    ext r
    constructor
    · intro hr
      have hr' := Finset.mem_sdiff.mp hr
      rcases Finset.mem_union.mp hr'.1 with hrB | hrF
      · exact False.elim (hr'.2 (hB hrB))
      · exact hrF
    · intro hrF
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_union_right _ hrF, ?_⟩
      exact fun hrC => Finset.disjoint_left.mp hdis hrF hrC
  classical
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let P := (nativeReplicaSafeComplement C).powerset
  let l₁ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedP1Q1LocalFirst β p q S C x ∂μ
  let l₂ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedP1Q1LocalSecond β S C x ∂μ
  let m₁ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedPlacementLocalFirst
      (nativeWilsonCMP116Observable p) (fun _ => 1) β S C x ∂μ
  let m₂ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedPlacementLocalSecond
      (fun _ => 1) (nativeWilsonCMP116Observable q) β S C x ∂μ
  let n₁ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedPlacementLocalFirst
      (fun _ => 1) (nativeWilsonCMP116Observable q) β S C x ∂μ
  let n₂ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedPlacementLocalSecond
      (nativeWilsonCMP116Observable p) (fun _ => 1) β S C x ∂μ
  let k₁ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedPlacementLocalFirst
      (fun _ => 1) (fun _ => 1) β S C x ∂μ
  let k₂ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedPlacementLocalSecond
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
        β S C x ∂μ
  let o₁ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedP1Q1OutsideFirst β S C x ∂μ
  let o₂ (S : Finset (NativePlaquetteIndex L)) : ℝ :=
    ∫ x, nativeMarkedP1Q1OutsideSecond β S C x ∂μ
  let R : ℝ :=
    ∫ links : NativeLinks L,
      (∏ r ∈ nativeReplicaSafeComplement C,
        nativeWilsonPlaquetteActivity L β r links) ∂μ
  let Q (E F : Finset (NativePlaquetteIndex L)) : ℝ :=
    ((l₁ A * o₁ E) * (l₂ B * o₂ F) -
      (m₁ A * o₁ E) * (m₂ B * o₂ F)) -
      (n₁ A * o₁ E) * (n₂ B * o₂ F) +
      (k₁ A * o₁ E) * (k₂ B * o₂ F)
  have hAinter_self : A ∩ C = A := Finset.inter_eq_left.mpr hA
  have hBinter_self : B ∩ C = B := Finset.inter_eq_left.mpr hB
  have hAsdiff : A \ C = ∅ := by
    exact Finset.sdiff_eq_empty_iff_subset.mpr hA
  have hBsdiff : B \ C = ∅ := by
    exact Finset.sdiff_eq_empty_iff_subset.mpr hB
  have hpoint (E F : Finset (NativePlaquetteIndex L))
      (hE : E ∈ P) (hF : F ∈ P) :
      nativeReplicaFactorizedSignedMarkedNumerator β p q (A ∪ E) (B ∪ F) C =
        Q E F := by
    have hEsub : E ⊆ nativeReplicaSafeComplement C := by
      exact Finset.mem_powerset.mp (by simpa [P] using hE)
    have hFsub : F ⊆ nativeReplicaSafeComplement C := by
      exact Finset.mem_powerset.mp (by simpa [P] using hF)
    have hEdis : Disjoint E C := by
      rw [Finset.disjoint_left]
      intro r hrE hrC
      exact (Finset.mem_sdiff.mp (hEsub hrE)).2
        (Finset.mem_union_left _ hrC)
    have hFdis : Disjoint F C := by
      rw [Finset.disjoint_left]
      intro r hrF hrC
      exact (Finset.mem_sdiff.mp (hFsub hrF)).2
        (Finset.mem_union_left _ hrC)
    have hEoutside : E \ C = E := by
      ext r
      constructor
      · intro hr
        exact (Finset.mem_sdiff.mp hr).1
      · intro hrE
        exact Finset.mem_sdiff.mpr ⟨hrE,
          fun hrC => Finset.disjoint_left.mp hEdis hrE hrC⟩
    have hFoutside : F \ C = F := by
      ext r
      constructor
      · intro hr
        exact (Finset.mem_sdiff.mp hr).1
      · intro hrF
        exact Finset.mem_sdiff.mpr ⟨hrF,
          fun hrC => Finset.disjoint_left.mp hFdis hrF hrC⟩
    simp [Q, l₁, l₂, m₁, m₂, n₁, n₂, k₁, k₂, o₁, o₂,
      nativeReplicaFactorizedSignedMarkedNumerator,
      nativeMarkedP1Q1LocalFirst, nativeMarkedP1Q1LocalSecond,
      nativeMarkedP1Q1OutsideFirst, nativeMarkedP1Q1OutsideSecond,
      nativeMarkedPlacementLocalFirst, nativeMarkedPlacementLocalSecond,
      nativeMarkedPlacementOutsideFirst, nativeMarkedPlacementOutsideSecond,
      nativeMayerProductOnLinks, hAinter E hE, hBinter F hF,
      hAoutside E hE, hBoutside F hF, hAinter_self, hBinter_self,
      hEoutside, hFoutside, μ]
    ring
  have hsep4 (a b c d e f g h : Finset (NativePlaquetteIndex L) → ℝ) :
      (Finset.sum P (fun E => Finset.sum P (fun F =>
        (a E * b F - c E * d F) - e E * f F + g E * h F))) =
        Finset.sum P (fun E => Finset.sum P (fun F => a E * b F)) -
        Finset.sum P (fun E => Finset.sum P (fun F => c E * d F)) -
        Finset.sum P (fun E => Finset.sum P (fun F => e E * f F)) +
        Finset.sum P (fun E => Finset.sum P (fun F => g E * h F)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsep (f g : Finset (NativePlaquetteIndex L) → ℝ) :
      Finset.sum P (fun E => Finset.sum P (fun F => f E * g F)) =
        (Finset.sum P f) * (Finset.sum P g) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have ho₁ : (∑ E ∈ P, o₁ E) = R := by
    simpa [P, o₁, R, μ] using
      (native_replica_outside_first_subset_sum_eq_safe_activity_integral
        β (∅ : Finset (NativePlaquetteIndex L)) C (by simp))
  have ho₂ : (∑ F ∈ P, o₂ F) = R := by
    simpa [P, o₂, R, μ] using
      (native_replica_outside_second_subset_sum_eq_safe_activity_integral
        β (∅ : Finset (NativePlaquetteIndex L)) C (by simp))
  calc
    (∑ E ∈ (nativeReplicaSafeComplement C).powerset,
      ∑ F ∈ (nativeReplicaSafeComplement C).powerset,
        nativeReplicaFactorizedSignedMarkedNumerator β p q (A ∪ E) (B ∪ F) C) =
        ∑ E ∈ P, ∑ F ∈ P, Q E F := by
          apply Finset.sum_congr rfl
          intro E hE
          apply Finset.sum_congr rfl
          intro F hF
          exact hpoint E F (by simpa [P] using hE) (by simpa [P] using hF)
    _ = R ^ 2 * nativeReplicaFactorizedSignedMarkedNumerator β p q A B C := by
      dsimp [Q]
      rw [hsep4, hsep, hsep, hsep, hsep]
      simp only [← Finset.mul_sum]
      rw [ho₁, ho₂]
      simp [nativeReplicaFactorizedSignedMarkedNumerator,
        l₁, l₂, m₁, m₂, n₁, n₂, k₁, k₂,
        nativeMarkedP1Q1LocalFirst, nativeMarkedP1Q1LocalSecond,
        nativeMarkedP1Q1OutsideFirst, nativeMarkedP1Q1OutsideSecond,
        nativeMarkedPlacementLocalFirst, nativeMarkedPlacementLocalSecond,
        nativeMarkedPlacementOutsideFirst, nativeMarkedPlacementOutsideSecond,
        nativeMayerProductOnLinks, hAinter_self, hBinter_self, hAsdiff,
        hBsdiff, μ]
      ring

theorem nativeComponentFinset_self_of_preconnected
    {L : ℕ}
    (C : Finset (NativePlaquetteIndex L))
    (p : NativePlaquetteIndex L) (hp : p ∈ C)
    (hconn : (nativePlaquetteGraph C).Preconnected) :
    nativeComponentFinset C
        ((nativePlaquetteGraph C).connectedComponentMk ⟨p, hp⟩) = C := by
  apply Finset.Subset.antisymm (nativeComponentFinset_subset _)
  intro r hr
  apply mem_nativeComponentFinset_iff.mpr
  refine ⟨hr, ?_⟩
  exact (SimpleGraph.ConnectedComponent.eq.mpr
    (hconn ⟨p, hp⟩ ⟨r, hr⟩)).symm

theorem nativeReplicaMarkedComponent_inter_eq
    {L : ℕ}
    (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L)
    (C : Finset (NativePlaquetteIndex L))
    (hC : nativeReplicaMarkedComponent Su Sv p q = C) :
    nativeReplicaMarkedComponent (Su ∩ C) (Sv ∩ C) p q = C := by
  classical
  let T := nativeReplicaPlaquetteUnion Su Sv p q
  let Tlocal := nativeReplicaPlaquetteUnion (Su ∩ C) (Sv ∩ C) p q
  have hpC : p ∈ C := by
    rw [← hC]
    exact nativeReplicaMarkedComponent_mem Su Sv p q
  have hCconn : nativePlaquetteConnected C := by
    rw [← hC]
    exact nativeComponents_connected T _ (by
      refine Finset.mem_image.mpr ?_
      refine ⟨(nativePlaquetteGraph T).connectedComponentMk
        ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩, Finset.mem_univ _, ?_⟩
      rfl)
  have hself := nativeComponentFinset_self_of_preconnected C p hpC hCconn.2
  have hCT : C ⊆ T := by
    rw [← hC]
    exact nativeComponentFinset_subset _
  have hClocal : C ⊆ Tlocal := by
    intro r hr
    have hrT : r ∈ T := hCT hr
    have hrT' : r = p ∨ r = q ∨ r ∈ Su ∨ r ∈ Sv := by
      simpa [T, nativeReplicaPlaquetteUnion] using hrT
    rcases hrT' with hrp | hrq | hrSu | hrSv
    · simp [Tlocal, nativeReplicaPlaquetteUnion, hrp]
    · simp [Tlocal, nativeReplicaPlaquetteUnion, hrq]
    · simp [Tlocal, nativeReplicaPlaquetteUnion, hrSu, hr]
    · simp [Tlocal, nativeReplicaPlaquetteUnion, hrSv, hr]
  have hlocalT : Tlocal ⊆ T := by
    intro r hr
    have hr' : r = p ∨ r = q ∨ r ∈ Su ∩ C ∨ r ∈ Sv ∩ C := by
      simpa [Tlocal, nativeReplicaPlaquetteUnion] using hr
    rcases hr' with hrp | hrq | hrSu | hrSv
    · simp [T, nativeReplicaPlaquetteUnion, hrp]
    · simp [T, nativeReplicaPlaquetteUnion, hrq]
    · simp [T, nativeReplicaPlaquetteUnion, (Finset.mem_inter.mp hrSu).1]
    · simp [T, nativeReplicaPlaquetteUnion, (Finset.mem_inter.mp hrSv).1]
  have hno : ∀ r ∈ Tlocal, r ∉ C →
      Disjoint (nativePlaquetteSupport r) (nativeReplicaLinkSupport C) := by
    intro r hrTlocal hrC
    have hdis := nativeReplica_marked_component_support_disjoint_of_not_mem
      Su Sv p q r (hlocalT hrTlocal) (by
        intro hrMarked
        apply hrC
        exact hC ▸ hrMarked)
    simpa [hC] using hdis
  have hEq := nativeComponentFinset_eq_of_no_crossing
    C Tlocal C p hpC (by
      simp [Tlocal, nativeReplicaPlaquetteUnion]) hClocal hself.symm hno
  simpa [nativeReplicaMarkedComponent, Tlocal] using hEq

/-! Exact finite regrouping surface for the normalized replica clusters.

The fiber is deliberately indexed by the literal marked component.  It is
not an activity and carries no estimate: the signed numerator, both marks,
and the Gibbs denominator remain in the summand. -/

noncomputable def nativeReplicaComponentFiber
    {L : ℕ} [NeZero L]
    (p q : NativePlaquetteIndex L)
    (C : Finset (NativePlaquetteIndex L)) :
    Finset (NativeConnectedReplicaCluster L) :=
  (nativeConnectedReplicaClusters p q).filter
    (fun x => nativeReplicaMarkedComponent x.1 x.2 p q = C)

noncomputable def nativeReplicaLocalAllocations
    {L : ℕ} [NeZero L]
    (p q : NativePlaquetteIndex L)
    (C : Finset (NativePlaquetteIndex L)) :
    Finset (Finset (NativePlaquetteIndex L) ×
      Finset (NativePlaquetteIndex L)) :=
  (C.powerset ×ˢ C.powerset).filter
    (fun x => C ⊆ nativePlaquetteSet L ∧
      nativeReplicaPairConnected x.1 x.2 p q ∧
      nativeReplicaMarkedComponent x.1 x.2 p q = C)

theorem nativeReplicaComponentFiber_mem
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    {x : NativeConnectedReplicaCluster L}
    (hx : x ∈ nativeReplicaComponentFiber p q C) :
    x ∈ nativeConnectedReplicaClusters p q ∧
      nativeReplicaMarkedComponent x.1 x.2 p q = C := by
  exact Finset.mem_filter.mp hx

theorem nativeReplicaComponentFiber_decompose
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    {x : NativeConnectedReplicaCluster L}
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (hx : x ∈ nativeReplicaComponentFiber p q C) :
    ∃ A B Eu Ev,
      (A, B) ∈ nativeReplicaLocalAllocations p q C ∧
      Eu ∈ (nativeReplicaSafeComplement C).powerset ∧
      Ev ∈ (nativeReplicaSafeComplement C).powerset ∧
      x.1 = A ∪ Eu ∧ x.2 = B ∪ Ev := by
  classical
  have hxmem := nativeReplicaComponentFiber_mem hx
  have hsets : x.1 ∈ (nativePlaquetteSet L).powerset ∧
      x.2 ∈ (nativePlaquetteSet L).powerset := by
    have hprod := (Finset.mem_filter.mp hxmem.1).1
    exact Finset.mem_product.mp hprod
  let A := x.1 ∩ C
  let B := x.2 ∩ C
  let Eu := x.1 \ C
  let Ev := x.2 \ C
  have hA : A ⊆ C := by
    intro r hr
    exact (Finset.mem_inter.mp (by simpa [A] using hr)).2
  have hB : B ⊆ C := by
    intro r hr
    exact (Finset.mem_inter.mp (by simpa [B] using hr)).2
  have hlocal : (A, B) ∈ nativeReplicaLocalAllocations p q C := by
    rw [nativeReplicaLocalAllocations, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA,
      Finset.mem_powerset.mpr hB⟩, ?_⟩
    have hlocalEq := nativeReplicaMarkedComponent_inter_eq
      x.1 x.2 p q C hxmem.2
    have hqC := native_replica_marked_component_q_mem_of_connected
      x.1 x.2 p q (Finset.mem_filter.mp hxmem.1).2
    have hqLocal : q ∈ nativeReplicaMarkedComponent A B p q := by
      rw [hlocalEq]
      exact hxmem.2 ▸ hqC
    have hqInfo := mem_nativeComponentFinset_iff.mp hqLocal
    have hconnLocal : nativeReplicaPairConnected A B p q := by
      change (nativePlaquetteGraph (nativeReplicaPlaquetteUnion A B p q)).Reachable
        ⟨p, by simp [nativeReplicaPlaquetteUnion]⟩ ⟨q, hqInfo.1⟩
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact hqInfo.2.symm
    have hCsub : C ⊆ nativePlaquetteSet L := by
      rw [← hxmem.2]
      apply (nativeReplicaMarkedComponent_subset_union x.1 x.2 p q).trans
      intro r hr
      simp only [nativeReplicaPlaquetteUnion, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hrAB | hrPQ
      · rcases hrAB with hrA | hrB
        · exact (Finset.mem_powerset.mp hsets.1) hrA
        · exact (Finset.mem_powerset.mp hsets.2) hrB
      · rcases hrPQ with rfl | rfl
        · exact hp
        · exact hq
    exact ⟨hCsub, hconnLocal, hlocalEq⟩
  have hEu : Eu ∈ (nativeReplicaSafeComplement C).powerset := by
    apply Finset.mem_powerset.mpr
    intro r hr
    have hr' := Finset.mem_sdiff.mp (by simpa [Eu] using hr)
    have hrOut : r ∈ x.1 \ nativeReplicaMarkedComponent x.1 x.2 p q := by
      rw [hxmem.2]
      exact Finset.mem_sdiff.mpr hr'
    have hrB0 := native_replica_component_outside_not_in_boundary
      x.1 x.2 p q r (Finset.mem_union_left _ hrOut)
    have hrB : r ∉ nativePlaquetteComponentBoundary C := by
      simpa [hxmem.2] using hrB0
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hsets.1) hr'.1,
      by simp [hr'.2, hrB]⟩
  have hEv : Ev ∈ (nativeReplicaSafeComplement C).powerset := by
    apply Finset.mem_powerset.mpr
    intro r hr
    have hr' := Finset.mem_sdiff.mp (by simpa [Ev] using hr)
    have hrOut : r ∈ x.2 \ nativeReplicaMarkedComponent x.1 x.2 p q := by
      rw [hxmem.2]
      exact Finset.mem_sdiff.mpr hr'
    have hrB0 := native_replica_component_outside_not_in_boundary
      x.1 x.2 p q r (Finset.mem_union_right _ hrOut)
    have hrB : r ∉ nativePlaquetteComponentBoundary C := by
      simpa [hxmem.2] using hrB0
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hsets.2) hr'.1,
      by simp [hr'.2, hrB]⟩
  refine ⟨A, B, Eu, Ev, hlocal, hEu, hEv, ?_, ?_⟩
  · dsimp [A, Eu]
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  · dsimp [B, Ev]
    rw [Finset.union_comm, Finset.sdiff_union_inter]

noncomputable def nativeReplicaFiberDomain
    {L : ℕ} [NeZero L]
    (p q : NativePlaquetteIndex L)
    (C : Finset (NativePlaquetteIndex L)) :=
  (nativeReplicaLocalAllocations p q C ×ˢ
      (nativeReplicaSafeComplement C).powerset) ×ˢ
    (nativeReplicaSafeComplement C).powerset

def nativeReplicaFiberReassemble
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (d : ((Finset (NativePlaquetteIndex L) ×
      Finset (NativePlaquetteIndex L)) ×
      Finset (NativePlaquetteIndex L)) ×
      Finset (NativePlaquetteIndex L)) :
    NativeConnectedReplicaCluster L :=
  ((d.1.1.1 ∪ d.1.2), (d.1.1.2 ∪ d.2))

theorem nativeReplicaFiberReassemble_mem
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C A B Eu Ev : Finset (NativePlaquetteIndex L)}
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (hAB : (A, B) ∈ nativeReplicaLocalAllocations p q C)
    (hEu : Eu ∈ (nativeReplicaSafeComplement C).powerset)
    (hEv : Ev ∈ (nativeReplicaSafeComplement C).powerset) :
    nativeReplicaFiberReassemble (p := p) (q := q) (C := C)
      (((A, B), Eu), Ev) ∈
      nativeReplicaComponentFiber p q C := by
  classical
  have hAB' := Finset.mem_filter.mp hAB
  have hABsets := Finset.mem_product.mp hAB'.1
  have hA : A ⊆ C := Finset.mem_powerset.mp hABsets.1
  have hB : B ⊆ C := Finset.mem_powerset.mp hABsets.2
  have hCsub : C ⊆ nativePlaquetteSet L := hAB'.2.1
  have hconn : nativeReplicaPairConnected A B p q := hAB'.2.2.1
  have hCeq : nativeReplicaMarkedComponent A B p q = C := hAB'.2.2.2
  let S := nativeReplicaPlaquetteUnion A B p q
  let T := nativeReplicaPlaquetteUnion (A ∪ Eu) (B ∪ Ev) p q
  have hSsub : S ⊆ nativePlaquetteSet L := by
    intro r hr
    simp only [S, nativeReplicaPlaquetteUnion, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr
    · rcases hr with hr | hr
      · exact hCsub (hA hr)
      · exact hCsub (hB hr)
    · subst r
      exact hp
    · subst r
      exact hq
  have hEuSet : Eu ⊆ nativePlaquetteSet L := by
    intro r hr
    exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hEu) hr)).1
  have hEvSet : Ev ⊆ nativePlaquetteSet L := by
    intro r hr
    exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hEv) hr)).1
  have hAT : A ∪ Eu ⊆ nativePlaquetteSet L :=
    Finset.union_subset (hA.trans hCsub) hEuSet
  have hBT : B ∪ Ev ⊆ nativePlaquetteSet L :=
    Finset.union_subset (hB.trans hCsub) hEvSet
  have hpC : p ∈ C := by
    rw [← hCeq]
    exact nativeReplicaMarkedComponent_mem A B p q
  have hqC : q ∈ C := by
    rw [← hCeq]
    exact native_replica_marked_component_q_mem_of_connected A B p q hconn
  have hpS : p ∈ S := by simp [S, nativeReplicaPlaquetteUnion]
  have hpT : p ∈ T := by simp [T, nativeReplicaPlaquetteUnion]
  have hST : S ⊆ T := by
    intro r hr
    simp only [S, T, nativeReplicaPlaquetteUnion, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hr ⊢
    tauto
  have hno : ∀ r ∈ T, r ∉ C →
      Disjoint (nativePlaquetteSupport r) (nativeReplicaLinkSupport C) := by
    intro r hr hrC
    simp only [T, nativeReplicaPlaquetteUnion, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hrAB | hrPQ
    · rcases hrAB with hrAE | hrBE
      · rcases hrAE with hrA | hrEu
        · exact False.elim (hrC (hA hrA))
        · exact nativeReplicaSafeComplement_disjoint C
            ((Finset.mem_powerset.mp hEu) hrEu)
      · rcases hrBE with hrB | hrEv
        · exact False.elim (hrC (hB hrB))
        · exact nativeReplicaSafeComplement_disjoint C
            ((Finset.mem_powerset.mp hEv) hrEv)
    · rcases hrPQ with hrp | hrq
      · exact False.elim (hrC (by simpa [hrp] using hpC))
      · exact False.elim (hrC (by simpa [hrq] using hqC))
  have hcomponent :
      nativeComponentFinset T
        ((nativePlaquetteGraph T).connectedComponentMk ⟨p, hpT⟩) = C := by
    apply nativeComponentFinset_eq_of_no_crossing S T C p hpS hpT hST
    · simpa [S, nativeReplicaMarkedComponent] using hCeq.symm
    · exact hno
  have hmarked :
      nativeReplicaMarkedComponent (A ∪ Eu) (B ∪ Ev) p q = C := by
    simpa [nativeReplicaMarkedComponent, T] using hcomponent
  have hqComp : q ∈ nativeComponentFinset T
      ((nativePlaquetteGraph T).connectedComponentMk ⟨p, hpT⟩) := by
    rw [hcomponent]
    exact hqC
  have hqT : q ∈ T := nativeComponentFinset_subset _ hqComp
  have hreach : (nativePlaquetteGraph T).Reachable
      ⟨p, hpT⟩ ⟨q, hqT⟩ := by
    rw [← SimpleGraph.ConnectedComponent.eq]
    exact (mem_nativeComponentFinset_iff.mp hqComp).2.symm
  rw [nativeReplicaComponentFiber, Finset.mem_filter]
  refine ⟨?_, hmarked⟩
  rw [nativeConnectedReplicaClusters, Finset.mem_filter]
  refine ⟨Finset.mem_product.mpr ?_, ?_⟩
  · exact ⟨Finset.mem_powerset.mpr hAT, Finset.mem_powerset.mpr hBT⟩
  · simpa [nativeReplicaPairConnected, T] using hreach

theorem nativeReplicaFiberReassemble_image
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L) :
    (nativeReplicaFiberDomain p q C).image
        (nativeReplicaFiberReassemble (p := p) (q := q) (C := C)) =
      nativeReplicaComponentFiber p q C := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    have hd' := Finset.mem_product.mp hd
    have hleft := Finset.mem_product.mp hd'.1
    exact nativeReplicaFiberReassemble_mem hp hq hleft.1 hleft.2 hd'.2
  · intro x hx
    obtain ⟨A, B, Eu, Ev, hAB, hEu, hEv, hxA, hxB⟩ :=
      nativeReplicaComponentFiber_decompose hp hq hx
    refine Finset.mem_image.mpr
      ⟨(((A, B), Eu), Ev), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨
        Finset.mem_product.mpr ⟨hAB, hEu⟩, hEv⟩
    · apply Prod.ext
      · simpa [nativeReplicaFiberReassemble] using hxA.symm
      · simpa [nativeReplicaFiberReassemble] using hxB.symm

theorem nativeReplicaFiberReassemble_injective
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (d₁ d₂ : ((Finset (NativePlaquetteIndex L) ×
      Finset (NativePlaquetteIndex L)) ×
      Finset (NativePlaquetteIndex L)) ×
      Finset (NativePlaquetteIndex L))
    (hd₁ : d₁ ∈ nativeReplicaFiberDomain p q C)
    (hd₂ : d₂ ∈ nativeReplicaFiberDomain p q C)
    (heq : nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d₁ =
      nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d₂) :
    d₁ = d₂ := by
  classical
  rcases d₁ with ⟨⟨⟨A₁, B₁⟩, Eu₁⟩, Ev₁⟩
  rcases d₂ with ⟨⟨⟨A₂, B₂⟩, Eu₂⟩, Ev₂⟩
  change ((A₁ ∪ Eu₁), (B₁ ∪ Ev₁)) =
    ((A₂ ∪ Eu₂), (B₂ ∪ Ev₂)) at heq
  have hd₁' := Finset.mem_product.mp hd₁
  have hd₂' := Finset.mem_product.mp hd₂
  have hleft₁ := Finset.mem_product.mp hd₁'.1
  have hleft₂ := Finset.mem_product.mp hd₂'.1
  have hlocal₁ := Finset.mem_filter.mp hleft₁.1
  have hlocal₂ := Finset.mem_filter.mp hleft₂.1
  have hlocalSets₁ := Finset.mem_product.mp hlocal₁.1
  have hlocalSets₂ := Finset.mem_product.mp hlocal₂.1
  have hA₁ : A₁ ⊆ C :=
    Finset.mem_powerset.mp hlocalSets₁.1
  have hB₁ : B₁ ⊆ C :=
    Finset.mem_powerset.mp hlocalSets₁.2
  have hA₂ : A₂ ⊆ C :=
    Finset.mem_powerset.mp hlocalSets₂.1
  have hB₂ : B₂ ⊆ C :=
    Finset.mem_powerset.mp hlocalSets₂.2
  have hEu₁ : Eu₁ ⊆ nativeReplicaSafeComplement C :=
    Finset.mem_powerset.mp hleft₁.2
  have hEv₁ : Ev₁ ⊆ nativeReplicaSafeComplement C :=
    Finset.mem_powerset.mp hd₁'.2
  have hEu₂ : Eu₂ ⊆ nativeReplicaSafeComplement C :=
    Finset.mem_powerset.mp hleft₂.2
  have hEv₂ : Ev₂ ⊆ nativeReplicaSafeComplement C :=
    Finset.mem_powerset.mp hd₂'.2
  have hEuC₁ : Disjoint Eu₁ C := by
    rw [Finset.disjoint_left]
    intro r hrEu hrC
    exact (Finset.mem_sdiff.mp (hEu₁ hrEu)).2
      (Finset.mem_union_left (nativePlaquetteComponentBoundary C) hrC)
  have hEvC₁ : Disjoint Ev₁ C := by
    rw [Finset.disjoint_left]
    intro r hrEv hrC
    exact (Finset.mem_sdiff.mp (hEv₁ hrEv)).2
      (Finset.mem_union_left (nativePlaquetteComponentBoundary C) hrC)
  have hEuC₂ : Disjoint Eu₂ C := by
    rw [Finset.disjoint_left]
    intro r hrEu hrC
    exact (Finset.mem_sdiff.mp (hEu₂ hrEu)).2
      (Finset.mem_union_left (nativePlaquetteComponentBoundary C) hrC)
  have hEvC₂ : Disjoint Ev₂ C := by
    rw [Finset.disjoint_left]
    intro r hrEv hrC
    exact (Finset.mem_sdiff.mp (hEv₂ hrEv)).2
      (Finset.mem_union_left (nativePlaquetteComponentBoundary C) hrC)
  have hinter₁ : (A₁ ∪ Eu₁) ∩ C = A₁ := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hr).1 with hrA | hrEu
      · exact hrA
      · exact False.elim (Finset.disjoint_left.mp hEuC₁ hrEu
          (Finset.mem_inter.mp hr).2)
    · intro hr
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left Eu₁ hr,
        hA₁ hr⟩
  have hinter₂ : (A₂ ∪ Eu₂) ∩ C = A₂ := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hr).1 with hrA | hrEu
      · exact hrA
      · exact False.elim (Finset.disjoint_left.mp hEuC₂ hrEu
          (Finset.mem_inter.mp hr).2)
    · intro hr
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left Eu₂ hr,
        hA₂ hr⟩
  have hdiff₁ : (A₁ ∪ Eu₁) \ C = Eu₁ := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hr).1 with hrA | hrEu
      · exact False.elim ((Finset.mem_sdiff.mp hr).2 (hA₁ hrA))
      · exact hrEu
    · intro hr
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right A₁ hr, by
        intro hrC
        exact (Finset.mem_sdiff.mp (hEu₁ hr)).2
          (Finset.mem_union_left (nativePlaquetteComponentBoundary C) hrC)⟩
  have hdiff₂ : (A₂ ∪ Eu₂) \ C = Eu₂ := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hr).1 with hrA | hrEu
      · exact False.elim ((Finset.mem_sdiff.mp hr).2 (hA₂ hrA))
      · exact hrEu
    · intro hr
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right A₂ hr, by
        intro hrC
        exact (Finset.mem_sdiff.mp (hEu₂ hr)).2
          (Finset.mem_union_left (nativePlaquetteComponentBoundary C) hrC)⟩
  have hinterB₁ : (B₁ ∪ Ev₁) ∩ C = B₁ := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hr).1 with hrB | hrEv
      · exact hrB
      · exact False.elim (Finset.disjoint_left.mp hEvC₁ hrEv
          (Finset.mem_inter.mp hr).2)
    · intro hr
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left Ev₁ hr,
        hB₁ hr⟩
  have hinterB₂ : (B₂ ∪ Ev₂) ∩ C = B₂ := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hr).1 with hrB | hrEv
      · exact hrB
      · exact False.elim (Finset.disjoint_left.mp hEvC₂ hrEv
          (Finset.mem_inter.mp hr).2)
    · intro hr
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left Ev₂ hr,
        hB₂ hr⟩
  have hAeq : A₁ = A₂ := by
    calc
      A₁ = (A₁ ∪ Eu₁) ∩ C := hinter₁.symm
      _ = (A₂ ∪ Eu₂) ∩ C := by rw [congrArg (fun z => z ∩ C)
        (congrArg Prod.fst heq)]
      _ = A₂ := hinter₂
  have hBeq : B₁ = B₂ := by
    calc
      B₁ = (B₁ ∪ Ev₁) ∩ C := hinterB₁.symm
      _ = (B₂ ∪ Ev₂) ∩ C := by rw [congrArg (fun z => z ∩ C)
        (congrArg Prod.snd heq)]
      _ = B₂ := hinterB₂
  have hEueq : Eu₁ = Eu₂ := by
    calc
      Eu₁ = (A₁ ∪ Eu₁) \ C := hdiff₁.symm
      _ = (A₂ ∪ Eu₂) \ C := by rw [congrArg (fun z => z \ C)
        (congrArg Prod.fst heq)]
      _ = Eu₂ := hdiff₂
  have hEveq : Ev₁ = Ev₂ := by
    calc
      Ev₁ = (B₁ ∪ Ev₁) \ C := by
        ext r
        constructor
        · intro hr
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right B₁ hr, by
            intro hrC
            exact (Finset.mem_sdiff.mp (hEv₁ hr)).2
              (Finset.mem_union_left (nativePlaquetteComponentBoundary C) hrC)⟩
        · intro hr
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hr).1 with hrB | hrEv
          · exact False.elim ((Finset.mem_sdiff.mp hr).2 (hB₁ hrB))
          · exact hrEv
      _ = (B₂ ∪ Ev₂) \ C := by rw [congrArg (fun z => z \ C)
        (congrArg Prod.snd heq)]
      _ = Ev₂ := by
        ext r
        constructor
        · intro hr
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hr).1 with hrB | hrEv
          · exact False.elim ((Finset.mem_sdiff.mp hr).2 (hB₂ hrB))
          · exact hrEv
        · intro hr
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right B₂ hr, by
            intro hrC
            exact (Finset.mem_sdiff.mp (hEv₂ hr)).2
              (Finset.mem_union_left (nativePlaquetteComponentBoundary C) hrC)⟩
  subst A₂
  subst B₂
  subst Eu₂
  subst Ev₂
  rfl

theorem nativeReplicaFiberDomain_sum_reassemble
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (w : NativeConnectedReplicaCluster L → ℝ) :
    (∑ x ∈ nativeReplicaComponentFiber p q C, w x) =
      ∑ d ∈ nativeReplicaFiberDomain p q C,
        w (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d) := by
  classical
  have hinj : Set.InjOn
      (nativeReplicaFiberReassemble (p := p) (q := q) (C := C))
      (nativeReplicaFiberDomain p q C) := by
    intro d hd e he hde
    exact nativeReplicaFiberReassemble_injective d e hd he hde
  rw [← nativeReplicaFiberReassemble_image hp hq]
  exact Finset.sum_image hinj

theorem nativeReplicaFiber_sum_eq_factorized_signed_marked
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (hβ : 0 ≤ β)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L) :
    (∑ x ∈ nativeReplicaComponentFiber p q C,
      nativeNormalizedConnectedReplicaClusterWeight β p q x) =
      ∑ d ∈ nativeReplicaFiberDomain p q C,
        nativeReplicaFactorizedSignedMarkedNumerator β p q
          (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).1
          (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).2 C /
          (2 * (nativeWilsonPartition L β)^2) := by
  rw [nativeReplicaFiberDomain_sum_reassemble hp hq
    (fun x => nativeNormalizedConnectedReplicaClusterWeight β p q x)]
  apply Finset.sum_congr rfl
  intro d hd
  have hmem := by
    have hparts := Finset.mem_product.mp hd
    have hleft := Finset.mem_product.mp hparts.1
    exact nativeReplicaFiberReassemble_mem hp hq hleft.1 hleft.2 hparts.2
  have hcluster := (nativeReplicaComponentFiber_mem hmem).1
  have hconn := (Finset.mem_filter.mp hcluster).2
  have hfactor := native_normalized_connected_replica_cluster_weight_eq_factorized_signed_marked_numerator
    β hβ p q
      (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).1
      (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).2 hconn
  rw [hfactor]
  rw [nativeReplicaComponentFiber_mem hmem |>.2]

theorem nativeReplicaFiber_sum_eq_local_allocation_signed_marked
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) :
    (∑ d ∈ nativeReplicaFiberDomain p q C,
      nativeReplicaFactorizedSignedMarkedNumerator β p q
        (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).1
        (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).2 C) =
      ∑ AB ∈ nativeReplicaLocalAllocations p q C,
        (∫ links : NativeLinks L,
          (∏ r ∈ nativeReplicaSafeComplement C,
            nativeWilsonPlaquetteActivity L β r links) ∂
            ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
              Measure (NativeLinks L))) ^ 2 *
          nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C := by
  classical
  rw [show nativeReplicaFiberDomain p q C =
      ((nativeReplicaLocalAllocations p q C ×ˢ
        (nativeReplicaSafeComplement C).powerset) ×ˢ
        (nativeReplicaSafeComplement C).powerset) by rfl]
  rw [Finset.sum_product, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro AB hAB
  have hABsets := Finset.mem_product.mp (Finset.mem_filter.mp hAB).1
  simpa [nativeReplicaFiberReassemble] using
    (native_replica_factorized_signed_marked_safe_double_sum
      β p q AB.1 AB.2 C
      (Finset.mem_powerset.mp hABsets.1)
      (Finset.mem_powerset.mp hABsets.2))

theorem native_replica_safe_activity_sq_div_partition_sq_le
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (C : Finset (NativePlaquetteIndex L))
    (hC : C ⊆ nativePlaquetteSet L) :
    let R :=
      ∫ links : NativeLinks L,
        (∏ r ∈ nativeReplicaSafeComplement C,
          nativeWilsonPlaquetteActivity L β r links) ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))
    R ^ 2 / (2 * (nativeWilsonPartition L β)^2) ≤
      (Real.exp (514 * β * (C.card : ℝ))) ^ 2 / 2 := by
  dsimp
  let R : ℝ :=
    ∫ links : NativeLinks L,
      (∏ r ∈ nativeReplicaSafeComplement C,
        nativeWilsonPlaquetteActivity L β r links) ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))
  let Z : ℝ := nativeWilsonPartition L β
  let K : ℝ := Real.exp (514 * β * (C.card : ℝ))
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    apply MeasureTheory.integral_nonneg
    intro links
    apply Finset.prod_nonneg
    intro r hr
    exact (Real.exp_pos _).le
  have hZpos : 0 < Z := by
    dsimp [Z]
    exact native_wilson_partition_pos L β hβ
  have hRbound : R ≤ K * Z := by
    dsimp [R, K, Z]
    have hcover : C ∪ nativePlaquetteComponentBoundary C ⊆
        nativePlaquetteSet L := by
      intro r hr
      rcases Finset.mem_union.mp hr with hrC | hrB
      · exact hC hrC
      · exact (Finset.mem_filter.mp hrB).1
    have hbound := native_restricted_activity_integral_le_boundary_mul_partition
      β hβ (nativeReplicaSafeComplement C)
      (C ∪ nativePlaquetteComponentBoundary C)
      (by exact Finset.sdiff_disjoint)
      (Finset.sdiff_union_of_subset hcover)
    have hcardBoundary := nativePlaquetteComponentBoundary_card_le C
    have hcard : ((C ∪ nativePlaquetteComponentBoundary C).card : ℝ) ≤
        257 * (C.card : ℝ) := by
      have hunion := Finset.card_union_le C (nativePlaquetteComponentBoundary C)
      have hcardNat : (C ∪ nativePlaquetteComponentBoundary C).card ≤
          257 * C.card := by omega
      exact_mod_cast hcardNat
    have hexp : Real.exp (2 * β *
        ((C ∪ nativePlaquetteComponentBoundary C).card : ℝ)) ≤
        Real.exp (514 * β * (C.card : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hbound.trans (mul_le_mul_of_nonneg_right hexp (le_of_lt hZpos))
  have hsq : R ^ 2 ≤ (K * Z) ^ 2 := by
    exact (sq_le_sq₀ hRnonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hZpos.le)).mpr
      hRbound
  calc
    R ^ 2 / (2 * Z ^ 2) ≤ (K * Z) ^ 2 / (2 * Z ^ 2) := by
      exact div_le_div_of_nonneg_right hsq (by positivity)
    _ = (Real.exp (514 * β * (C.card : ℝ))) ^ 2 / 2 := by
      field_simp [ne_of_gt hZpos]
      simp [K]

theorem nativeReplicaComponentFiber_abs_sum_le_local_signed_charge
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (hβ : 0 ≤ β)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (hC : C ⊆ nativePlaquetteSet L) :
    |∑ x ∈ nativeReplicaComponentFiber p q C,
        nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
      (Real.exp (514 * β * (C.card : ℝ))) ^ 2 / 2 *
        ∑ AB ∈ nativeReplicaLocalAllocations p q C,
          |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| := by
  rw [nativeReplicaFiber_sum_eq_factorized_signed_marked β hβ hp hq]
  rw [← Finset.sum_div]
  rw [nativeReplicaFiber_sum_eq_local_allocation_signed_marked β]
  let R : ℝ :=
    ∫ links : NativeLinks L,
      (∏ r ∈ nativeReplicaSafeComplement C,
        nativeWilsonPlaquetteActivity L β r links) ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))
  let Z : ℝ := nativeWilsonPartition L β
  have hZpos : 0 < Z := by
    dsimp [Z]
    exact native_wilson_partition_pos L β hβ
  have hsafe := native_replica_safe_activity_sq_div_partition_sq_le
    β hβ C hC
  have hfactor :
      (∑ AB ∈ nativeReplicaLocalAllocations p q C,
        R ^ 2 * nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C) /
          (2 * Z ^ 2) =
        (R ^ 2 / (2 * Z ^ 2)) *
          ∑ AB ∈ nativeReplicaLocalAllocations p q C,
            nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro AB hAB
    field_simp [ne_of_gt hZpos]
  rw [show (∫ links : NativeLinks L,
      (∏ r ∈ nativeReplicaSafeComplement C,
        nativeWilsonPlaquetteActivity L β r links) ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) = R by rfl]
  rw [show nativeWilsonPartition L β = Z by rfl]
  rw [hfactor]
  calc
    |(R ^ 2 / (2 * Z ^ 2)) *
        ∑ AB ∈ nativeReplicaLocalAllocations p q C,
          nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| ≤
      |R ^ 2 / (2 * Z ^ 2)| *
        ∑ AB ∈ nativeReplicaLocalAllocations p q C,
          |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| := by
      rw [abs_mul]
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ = (R ^ 2 / (2 * Z ^ 2)) *
        ∑ AB ∈ nativeReplicaLocalAllocations p q C,
          |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| := by
      rw [abs_of_nonneg]
      positivity
    _ ≤ (Real.exp (514 * β * (C.card : ℝ))) ^ 2 / 2 *
        ∑ AB ∈ nativeReplicaLocalAllocations p q C,
          |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| := by
      exact mul_le_mul_of_nonneg_right hsafe
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem nativeReplicaFactorizedSignedMarked_abs_le_mayer_power
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C A B : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (hβ : 0 ≤ β)
    (hAB : (A, B) ∈ nativeReplicaLocalAllocations p q C) :
    |nativeReplicaFactorizedSignedMarkedNumerator β p q A B C| ≤
      4 * (Real.exp (|β| * 2) - 1) ^ (A.card + B.card) := by
  have hlocal := Finset.mem_filter.mp hAB
  have hconn : nativeReplicaPairConnected A B p q := hlocal.2.2.1
  have hweight := native_normalized_connected_replica_cluster_weight_abs_le
    L β hβ p q (A, B)
  have hfactor :=
    native_normalized_connected_replica_cluster_weight_eq_factorized_signed_marked_numerator
      β hβ p q A B hconn
  let D : ℝ := 2 * (nativeWilsonPartition L β)^2
  have hD : 0 < D := by
    dsimp [D]
    have hZ := native_wilson_partition_pos L β hβ
    positivity
  have hN :
      |nativeReplicaFactorizedSignedMarkedNumerator β p q A B C| =
        |nativeNormalizedConnectedReplicaClusterWeight β p q (A, B)| * D := by
    have hEq : nativeReplicaFactorizedSignedMarkedNumerator β p q A B C =
        nativeNormalizedConnectedReplicaClusterWeight β p q (A, B) * D := by
      rw [hfactor]
      rw [hlocal.2.2.2]
      dsimp [D]
      field_simp [ne_of_gt (native_wilson_partition_pos L β hβ)]
    rw [hEq, abs_mul, abs_of_pos hD]
  rw [hN]
  have hweight' :
      |nativeNormalizedConnectedReplicaClusterWeight β p q (A, B)| ≤
        4 * (Real.exp (|β| * 2) - 1) ^ (A.card + B.card) / D := by
    simpa [D] using hweight
  calc
    |nativeNormalizedConnectedReplicaClusterWeight β p q (A, B)| * D ≤
        (4 * (Real.exp (|β| * 2) - 1) ^ (A.card + B.card) / D) * D := by
      exact mul_le_mul_of_nonneg_right hweight' hD.le
    _ = 4 * (Real.exp (|β| * 2) - 1) ^ (A.card + B.card) := by
      field_simp [ne_of_gt hD]

theorem nativeReplicaLocalAllocation_component_remainder_subset
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C A B : Finset (NativePlaquetteIndex L)}
    (hAB : (A, B) ∈ nativeReplicaLocalAllocations p q C) :
    C \ {p, q} ⊆ A ∪ B := by
  have hlocal := Finset.mem_filter.mp hAB
  have hC : nativeReplicaMarkedComponent A B p q = C := hlocal.2.2.2
  intro r hr
  have hrDiff := Finset.mem_sdiff.mp hr
  have hrC : r ∈ nativeReplicaMarkedComponent A B p q := by
    rw [hC]
    exact hrDiff.1
  have hrT := nativeReplicaMarkedComponent_subset_union A B p q hrC
  simp only [nativeReplicaPlaquetteUnion, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at hrT
  rcases hrT with hrAB | hrpq
  · simp only [Finset.mem_union]
    exact hrAB
  · rcases hrpq with rfl | rfl
    · exact False.elim (hrDiff.2 (by simp))
    · exact False.elim (hrDiff.2 (by simp))

theorem nativeReplicaLocalAllocation_mayer_power_le_component_power
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C A B : Finset (NativePlaquetteIndex L)}
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hAB : (A, B) ∈ nativeReplicaLocalAllocations p q C) :
    a ^ (A.card + B.card) ≤ a ^ (C.card - 2) := by
  have hrem := nativeReplicaLocalAllocation_component_remainder_subset hAB
  have hremCard : (C \ {p, q}).card ≤ (A ∪ B).card :=
    Finset.card_le_card hrem
  have hunionCard : (A ∪ B).card ≤ A.card + B.card :=
    Finset.card_union_le A B
  have hremoved : C.card - 2 ≤ (C \ {p, q}).card := by
    have hdiff := Finset.le_card_sdiff ({p, q} : Finset (NativePlaquetteIndex L)) C
    have hpair : ({p, q} : Finset (NativePlaquetteIndex L)).card ≤ 2 := by
      simpa using (Finset.card_insert_le p ({q} : Finset (NativePlaquetteIndex L)))
    omega
  have hexp : C.card - 2 ≤ A.card + B.card :=
    hremoved.trans (hremCard.trans hunionCard)
  exact pow_le_pow_of_le_one ha0 ha1 hexp

theorem nativeReplicaLocalAllocation_abs_sum_le_component_cover_majorant
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (hβ : 0 ≤ β)
    (ha1 : Real.exp (|β| * 2) - 1 ≤ 1) :
    (∑ AB ∈ nativeReplicaLocalAllocations p q C,
      |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C|) ≤
      4 * (4 : ℝ) ^ C.card *
        (Real.exp (|β| * 2) - 1) ^ (C.card - 2) := by
  classical
  let a : ℝ := Real.exp (|β| * 2) - 1
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr (by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity))
  have hsum :
      (∑ AB ∈ nativeReplicaLocalAllocations p q C,
        |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C|) ≤
        ∑ AB ∈ nativeReplicaLocalAllocations p q C,
          4 * a ^ (C.card - 2) := by
    apply Finset.sum_le_sum
    intro AB hAB
    calc
      |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| ≤
          4 * a ^ (AB.1.card + AB.2.card) := by
        simpa [a] using
          nativeReplicaFactorizedSignedMarked_abs_le_mayer_power β hβ hAB
      _ ≤ 4 * a ^ (C.card - 2) := by
        exact mul_le_mul_of_nonneg_left
          (nativeReplicaLocalAllocation_mayer_power_le_component_power
            ha0 ha1 hAB) (by norm_num)
  have hcard : (nativeReplicaLocalAllocations p q C).card ≤ 4 ^ C.card := by
    calc
      (nativeReplicaLocalAllocations p q C).card ≤
          (C.powerset ×ˢ C.powerset).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = 4 ^ C.card := by
        simp [Finset.card_product, Finset.card_powerset]
        rw [← mul_pow]
        norm_num
  have hcardReal :
      ((nativeReplicaLocalAllocations p q C).card : ℝ) ≤ (4 : ℝ) ^ C.card := by
    exact_mod_cast hcard
  calc
    (∑ AB ∈ nativeReplicaLocalAllocations p q C,
      |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C|) ≤
        ∑ AB ∈ nativeReplicaLocalAllocations p q C,
          4 * a ^ (C.card - 2) := hsum
    _ = (nativeReplicaLocalAllocations p q C).card *
          (4 * a ^ (C.card - 2)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ C.card * (4 * a ^ (C.card - 2)) := by
      exact mul_le_mul_of_nonneg_right hcardReal (by positivity)
    _ = 4 * (4 : ℝ) ^ C.card * a ^ (C.card - 2) := by ring
    _ = 4 * (4 : ℝ) ^ C.card *
          (Real.exp (|β| * 2) - 1) ^ (C.card - 2) := by rfl

theorem nativeReplicaLocalAllocation_abs_sum_le_mayer_power
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (hβ : 0 ≤ β) :
    (∑ AB ∈ nativeReplicaLocalAllocations p q C,
      |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C|) ≤
      4 * (1 + (Real.exp (|β| * 2) - 1)) ^ (2 * C.card) := by
  classical
  let a : ℝ := Real.exp (|β| * 2) - 1
  have ha : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr (by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity))
  have hpow : ∀ s : Finset (NativePlaquetteIndex L),
      (∑ U ∈ s.powerset, a ^ U.card) = (1 + a) ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
        rw [Finset.powerset_insert]
        · rw [Finset.sum_union]
          · rw [Finset.sum_image (by
                intro U hU V hV hUV
                have hrU : r ∉ U := by
                  intro hrU
                  exact hr (Finset.mem_powerset.mp hU hrU)
                have hrV : r ∉ V := by
                  intro hrV
                  exact hr (Finset.mem_powerset.mp hV hrV)
                apply Finset.ext
                intro x
                constructor
                · intro hx
                  have hx' : x ∈ insert r V :=
                    (Finset.ext_iff.mp hUV x).mp (Finset.mem_insert_of_mem hx)
                  rcases Finset.mem_insert.mp hx' with hxr | hxV
                  · exact (hrU (hxr ▸ hx)).elim
                  · exact hxV
                · intro hx
                  have hx' : x ∈ insert r U :=
                    (Finset.ext_iff.mp hUV x).mpr (Finset.mem_insert_of_mem hx)
                  rcases Finset.mem_insert.mp hx' with hxr | hxU
                  · exact (hrV (hxr ▸ hx)).elim
                  · exact hxU)]
            calc
              (∑ x ∈ s.powerset, a ^ x.card) +
                  (∑ x ∈ s.powerset, a ^ (insert r x).card) =
                  (∑ x ∈ s.powerset, a ^ x.card) +
                    (∑ x ∈ s.powerset, a * a ^ x.card) := by
                congr 1
                apply Finset.sum_congr rfl
                intro x hx
                have hrx : r ∉ x := by
                  intro hrx
                  exact hr (Finset.mem_powerset.mp hx hrx)
                rw [Finset.card_insert_of_notMem hrx, pow_add, pow_one]
                ring
              _ = a * (1 + a) ^ s.card + (1 + a) ^ s.card := by
                rw [← Finset.mul_sum, ih]
                ring
              _ = (1 + a) ^ (insert r s).card := by
                rw [Finset.card_insert_of_notMem hr]
                ring
          · exact Finset.disjoint_left.2 (by
              intro U hU hUimage
              obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hUimage
              simp only [Finset.mem_insert, Finset.mem_powerset] at hU hV
              exact hr (hU (Finset.mem_insert_self r V)))
  have hfiltered :
      (∑ AB ∈ nativeReplicaLocalAllocations p q C,
        |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C|) ≤
        ∑ AB ∈ C.powerset ×ˢ C.powerset,
          4 * a ^ (AB.1.card + AB.2.card) := by
    rw [nativeReplicaLocalAllocations]
    apply le_trans
      (Finset.sum_le_sum (fun AB hAB => by
        simpa [a] using
          nativeReplicaFactorizedSignedMarked_abs_le_mayer_power β hβ hAB))
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity))
  calc
    (∑ AB ∈ nativeReplicaLocalAllocations p q C,
      |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C|) ≤
        ∑ AB ∈ C.powerset ×ˢ C.powerset,
          4 * a ^ (AB.1.card + AB.2.card) := hfiltered
    _ = 4 * (∑ A ∈ C.powerset, a ^ A.card) ^ 2 := by
      rw [Finset.sum_product' C.powerset C.powerset
        (fun A B => 4 * a ^ (A.card + B.card))]
      simp_rw [pow_add]
      let S : ℝ := ∑ A ∈ C.powerset, a ^ A.card
      calc
        (∑ x ∈ C.powerset, ∑ x_1 ∈ C.powerset,
            4 * (a ^ x.card * a ^ x_1.card)) =
            ∑ x ∈ C.powerset, (4 * a ^ x.card) * S := by
          apply Finset.sum_congr rfl
          intro x hx
          dsimp [S]
          calc
            (∑ i ∈ C.powerset, 4 * (a ^ x.card * a ^ i.card)) =
                ∑ i ∈ C.powerset, (4 * a ^ x.card) * a ^ i.card := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = (4 * a ^ x.card) * (∑ i ∈ C.powerset, a ^ i.card) := by
              rw [Finset.mul_sum]
        _ = (∑ x ∈ C.powerset, 4 * a ^ x.card) * S := by
          rw [Finset.sum_mul]
        _ = (4 * S) * S := by
          rw [← Finset.mul_sum]
        _ = 4 * (∑ A ∈ C.powerset, a ^ A.card) ^ 2 := by
          dsimp [S]
          ring
    _ = 4 * (1 + a) ^ (2 * C.card) := by
      rw [hpow]
      ring
    _ = 4 * (1 + (Real.exp (|β| * 2) - 1)) ^ (2 * C.card) := by
      rfl
  

theorem nativeReplicaComponentFiber_abs_sum_le_component_cover_charge
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (hβ : 0 ≤ β)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (hC : C ⊆ nativePlaquetteSet L)
    (ha1 : Real.exp (|β| * 2) - 1 ≤ 1) :
    |∑ x ∈ nativeReplicaComponentFiber p q C,
        nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
      (Real.exp (514 * β * (C.card : ℝ))) ^ 2 / 2 *
        (4 * (4 : ℝ) ^ C.card *
          (Real.exp (|β| * 2) - 1) ^ (C.card - 2)) := by
  have htriangle := nativeReplicaComponentFiber_abs_sum_le_local_signed_charge
    β hβ hp hq hC
  have hlocal := nativeReplicaLocalAllocation_abs_sum_le_component_cover_majorant
    (L := L) (p := p) (q := q) (C := C) β hβ ha1
  calc
    |∑ x ∈ nativeReplicaComponentFiber p q C,
        nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
      (Real.exp (514 * β * (C.card : ℝ))) ^ 2 / 2 *
        ∑ AB ∈ nativeReplicaLocalAllocations p q C,
          |nativeReplicaFactorizedSignedMarkedNumerator β p q AB.1 AB.2 C| :=
      htriangle
    _ ≤ (Real.exp (514 * β * (C.card : ℝ))) ^ 2 / 2 *
        (4 * (4 : ℝ) ^ C.card *
          (Real.exp (|β| * 2) - 1) ^ (C.card - 2)) := by
      exact mul_le_mul_of_nonneg_left hlocal (by positivity)


theorem nativeReplicaFiber_abs_weight_sum_le_mayer_majorant
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (hβ : 0 ≤ β)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L) :
    (∑ x ∈ nativeReplicaComponentFiber p q C,
      |nativeNormalizedConnectedReplicaClusterWeight β p q x|) ≤
      ∑ d ∈ nativeReplicaFiberDomain p q C,
        4 * (Real.exp (|β| * 2) - 1) ^
          ((nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).1.card +
            (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).2.card) /
          (2 * (nativeWilsonPartition L β)^2) := by
  rw [nativeReplicaFiberDomain_sum_reassemble hp hq
    (fun x => |nativeNormalizedConnectedReplicaClusterWeight β p q x|)]
  apply Finset.sum_le_sum
  intro d hd
  exact native_normalized_connected_replica_cluster_weight_abs_le L β hβ p q
    (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d)

theorem nativeReplicaComponentFiber_sum_regroup
    {L : ℕ} [NeZero L]
    (p q : NativePlaquetteIndex L)
    (w : NativeConnectedReplicaCluster L → ℝ) :
    (∑ x ∈ nativeConnectedReplicaClusters p q, w x) =
      ∑ C ∈ (nativeConnectedReplicaClusters p q).image
          (fun x => nativeReplicaMarkedComponent x.1 x.2 p q),
        ∑ x ∈ nativeReplicaComponentFiber p q C, w x := by
  classical
  let K := nativeConnectedReplicaClusters p q
  let φ : NativeConnectedReplicaCluster L → Finset (NativePlaquetteIndex L) :=
    fun x => nativeReplicaMarkedComponent x.1 x.2 p q
  have hmaps : ∀ x ∈ K, φ x ∈ K.image φ := by
    intro x hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have h := Finset.sum_fiberwise_of_maps_to
    (s := K) (t := K.image φ) (f := w) (g := φ) hmaps
  simpa [K, φ, nativeReplicaComponentFiber] using h.symm

theorem nativeReplicaComponentImage_subset_connectedMarkedPolymers
    {L : ℕ} [NeZero L]
    (p q : NativePlaquetteIndex L)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L) :
    (nativeConnectedReplicaClusters p q).image
        (fun x => nativeReplicaMarkedComponent x.1 x.2 p q) ⊆
      nativeConnectedMarkedPolymers L p q := by
  intro C hC
  rcases Finset.mem_image.mp hC with ⟨x, hx, rfl⟩
  have hsets : x.1 ∈ (nativePlaquetteSet L).powerset ∧
      x.2 ∈ (nativePlaquetteSet L).powerset := by
    exact Finset.mem_product.mp (Finset.mem_filter.mp hx).1
  exact native_replica_marked_component_mem_connected_marked_polymers
    x.1 x.2 p q hsets.1 hsets.2 hp hq (Finset.mem_filter.mp hx).2

theorem nativeReplicaMarkedComponent_shell_charge_le
    {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (hβpos : 0 < β)
    (hpq : p ≠ q)
    (hsmall : (257 : ℝ) ^ 2 *
        (4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1)) < 1) :
    (∑ C ∈ (nativeConnectedReplicaClusters p q).image
        (fun x => nativeReplicaMarkedComponent x.1 x.2 p q),
      |∑ x ∈ nativeReplicaComponentFiber p q C,
        nativeNormalizedConnectedReplicaClusterWeight β p q x|) ≤
      (2 / (Real.exp (β * 2) - 1) ^ 2) /
        (1 - (257 : ℝ) ^ 2 *
          (4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1))) := by
  classical
  let a : ℝ := Real.exp (β * 2) - 1
  let b : ℝ := 4 * Real.exp (1028 * β) * a
  have ha_pos : 0 < a := by
    dsimp [a]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have hs_pos : 0 < Real.exp (1028 * β) := Real.exp_pos _
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    positivity
  have hb_small : (257 : ℝ) ^ 2 * b < 1 := by
    simpa [b] using hsmall
  have ha_le_one : a ≤ 1 := by
    have hs_one : 1 ≤ Real.exp (1028 * β) :=
      Real.one_le_exp (by positivity)
    have hb_lt : b < 1 := by
      dsimp [b]
      nlinarith [hsmall]
    have hba : 4 * a ≤ b := by
      dsimp [b]
      nlinarith [ha_nonneg, hs_one]
    linarith
  have hcharge : ∀ C ∈
      (nativeConnectedReplicaClusters p q).image
        (fun x => nativeReplicaMarkedComponent x.1 x.2 p q),
      |∑ x ∈ nativeReplicaComponentFiber p q C,
        nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
        (2 / a ^ 2) * b ^ C.card := by
    intro C hC
    have hCmem : C ∈ nativeConnectedMarkedPolymers L p q :=
      nativeReplicaComponentImage_subset_connectedMarkedPolymers p q hp hq hC
    have hroot : C ∈ nativeConnectedRootedPolymers L p := by
      exact (Finset.mem_filter.mp hCmem).1
    have hrootCond : C ∈ nativeConnectedPolymers L ∧ p ∈ C :=
      (Finset.mem_filter.mp hroot).2
    have hbound := nativeReplicaComponentFiber_abs_sum_le_component_cover_charge
      (L := L) (p := p) (q := q) (C := C) β hβ hp hq
      (by
        have hset := (Finset.mem_filter.mp hrootCond.1).1
        exact Finset.mem_powerset.mp hset) (by
        simpa [a, abs_of_nonneg hβ] using ha_le_one)
    have hcard : 2 ≤ C.card := by
      have hpC : p ∈ C := by
        exact hrootCond.2
      have hqC : q ∈ C := (Finset.mem_filter.mp hCmem).2
      have hpair : ({p, q} : Finset (NativePlaquetteIndex L)) ⊆ C := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hpC
        · exact hqC
      have hpair_card : ({p, q} : Finset (NativePlaquetteIndex L)).card ≤ C.card :=
        Finset.card_le_card hpair
      have hpair_eq : ({p, q} : Finset (NativePlaquetteIndex L)).card = 2 := by
        simp [hpq]
      omega
    have hpow : a ^ (C.card - 2) = a ^ C.card / a ^ 2 := by
      calc
        a ^ (C.card - 2) =
            (a ^ (C.card - 2) * a ^ 2) / a ^ 2 := by
              field_simp [ha_pos.ne']
        _ = a ^ C.card / a ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hcard]
    have hbound' :
        |∑ x ∈ nativeReplicaComponentFiber p q C,
          nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
        Real.exp (514 * β * (C.card : ℝ)) ^ 2 / 2 *
          (4 * (4 : ℝ) ^ C.card * a ^ (C.card - 2)) := by
      simpa [a, abs_of_nonneg hβ] using hbound
    rw [hpow] at hbound'
    calc
      |∑ x ∈ nativeReplicaComponentFiber p q C,
          nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
        Real.exp (514 * β * (C.card : ℝ)) ^ 2 / 2 *
          (4 * (4 : ℝ) ^ C.card * (a ^ C.card / a ^ 2)) := hbound'
      _ = (2 / a ^ 2) * b ^ C.card := by
        dsimp [b]
        rw [pow_two, ← Real.exp_add]
        have hexp :
            514 * β * (C.card : ℝ) + 514 * β * (C.card : ℝ) =
              (C.card : ℝ) * (1028 * β) := by ring
        rw [hexp, Real.exp_nat_mul]
        field_simp [ha_pos.ne']
        ring_nf
  have hsum_subset :
      (∑ C ∈ (nativeConnectedReplicaClusters p q).image
          (fun x => nativeReplicaMarkedComponent x.1 x.2 p q),
        (2 / a ^ 2) * b ^ C.card) ≤
      ∑ C ∈ nativeConnectedRootedPolymers L p, (2 / a ^ 2) * b ^ C.card := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (fun C hC => by
        have hmarked := nativeReplicaComponentImage_subset_connectedMarkedPolymers
          p q hp hq hC
        exact (Finset.mem_filter.mp hmarked).1)
      (fun C hC hnot => by positivity)
  have hgeom := native_connected_rooted_power_sum_geometric_le L b hb_nonneg hb_small p
  calc
    (∑ C ∈ (nativeConnectedReplicaClusters p q).image
        (fun x => nativeReplicaMarkedComponent x.1 x.2 p q),
      |∑ x ∈ nativeReplicaComponentFiber p q C,
        nativeNormalizedConnectedReplicaClusterWeight β p q x|) ≤
      ∑ C ∈ (nativeConnectedReplicaClusters p q).image
        (fun x => nativeReplicaMarkedComponent x.1 x.2 p q),
        (2 / a ^ 2) * b ^ C.card := by
      apply Finset.sum_le_sum
      intro C hC
      exact hcharge C hC
    _ ≤ ∑ C ∈ nativeConnectedRootedPolymers L p, (2 / a ^ 2) * b ^ C.card := hsum_subset
    _ = (2 / a ^ 2) *
        (∑ C ∈ nativeConnectedRootedPolymers L p, b ^ C.card) := by
      rw [Finset.mul_sum]
    _ ≤ (2 / a ^ 2) /
        (1 - (257 : ℝ) ^ 2 * b) := by
      have hleft : 0 ≤ 2 / a ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hgeom hleft
      simpa [div_eq_mul_inv, sub_eq_add_neg] using this
    _ = (2 / (Real.exp (β * 2) - 1) ^ 2) /
        (1 - (257 : ℝ) ^ 2 *
          (4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1))) := by
      rfl

theorem nativeWilsonProbabilityCovariance_eq_factorized_component_sum
    {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L) :
    nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable p)
        (nativeWilsonCMP116Observable q) =
      ∑ C ∈ (nativeConnectedReplicaClusters p q).image
          (fun x => nativeReplicaMarkedComponent x.1 x.2 p q),
        ∑ d ∈ nativeReplicaFiberDomain p q C,
          nativeReplicaFactorizedSignedMarkedNumerator β p q
            (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).1
            (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).2 C /
            (2 * (nativeWilsonPartition L β)^2) := by
  rw [native_normalized_connected_replica_cluster_weight_sum_eq_covariance]
  rw [nativeReplicaComponentFiber_sum_regroup]
  apply Finset.sum_congr rfl
  intro C hC
  exact nativeReplicaFiber_sum_eq_factorized_signed_marked β hβ hp hq

/-! The native two-source centered response and the literal marked-replica
component sum are the same normalized object.  This is a consuming identity:
it does not introduce a CMP116 source carrier, an analytic-radius estimate, or
a shell bound.  The denominator remains the explicit `2 * Z^2` from the
two-replica normalization. -/
theorem nativeWilsonCenteredMarkedDifference_eq_factorized_component_sum
    {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L) :
    nativeWilsonCenteredMarkedDifference L β hβ p q 0 =
      ∑ C ∈ (nativeConnectedReplicaClusters p q).image
          (fun x => nativeReplicaMarkedComponent x.1 x.2 p q),
        ∑ d ∈ nativeReplicaFiberDomain p q C,
          nativeReplicaFactorizedSignedMarkedNumerator β p q
            (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).1
            (nativeReplicaFiberReassemble (p := p) (q := q) (C := C) d).2 C /
            (2 * (nativeWilsonPartition L β)^2) := by
  rw [native_wilson_covariance_eq_centered_marked_difference]
  simpa [nativeWilsonCMP116TimeTranslate, nativeWilsonTimeTranslateFamily,
    nativeTimeTranslateIndex, nativeTimeTranslateSite] using
    (nativeWilsonProbabilityCovariance_eq_factorized_component_sum
      β hβ p q hp hq)

/-! A componentwise source interpolation.  The four endpoint placements keep
the local/outside Mayer weights instead of replacing them by the full Wilson
weight.  This is an exact finite source-coordinate identity; it is not yet a
CMP116 derivative or analytic-radius statement. -/
noncomputable def nativeReplicaMarkedPlacementWeight
    {L : ℕ} [NeZero L] (β : ℝ)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (a b c d : NativeLinks L → ℝ) : ℝ :=
  (∫ x, nativeMarkedPlacementLocalFirst a b β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
  (∫ x, nativeMarkedPlacementOutsideFirst β Su C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
  (∫ x, nativeMarkedPlacementLocalSecond c d β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) *
  (∫ x, nativeMarkedPlacementOutsideSecond β Sv C x ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))

noncomputable def nativeReplicaComponentSourceInterpolation
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (s t : ℝ) : ℝ :=
  (s * t) * nativeReplicaMarkedPlacementWeight β Su Sv C
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
      (fun _ => 1) (fun _ => 1) +
  (s * (1 - t)) * nativeReplicaMarkedPlacementWeight β Su Sv C
      (nativeWilsonCMP116Observable p) (fun _ => 1)
      (fun _ => 1) (nativeWilsonCMP116Observable q) +
  ((1 - s) * t) * nativeReplicaMarkedPlacementWeight β Su Sv C
      (fun _ => 1) (nativeWilsonCMP116Observable q)
      (nativeWilsonCMP116Observable p) (fun _ => 1) +
  ((1 - s) * (1 - t)) * nativeReplicaMarkedPlacementWeight β Su Sv C
      (fun _ => 1) (fun _ => 1)
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)

theorem nativeReplicaComponentSourceInterpolation_eq_bilinear_normal_form
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (s t : ℝ) :
    nativeReplicaComponentSourceInterpolation β p q Su Sv C s t =
      s * t * (
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
            (fun _ => 1) (fun _ => 1) -
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (nativeWilsonCMP116Observable p) (fun _ => 1)
            (fun _ => 1) (nativeWilsonCMP116Observable q) -
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (nativeWilsonCMP116Observable q)
            (nativeWilsonCMP116Observable p) (fun _ => 1) +
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (fun _ => 1)
            (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)) +
      s * (
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (nativeWilsonCMP116Observable p) (fun _ => 1)
            (fun _ => 1) (nativeWilsonCMP116Observable q) -
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (fun _ => 1)
            (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)) +
      t * (
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (nativeWilsonCMP116Observable q)
            (nativeWilsonCMP116Observable p) (fun _ => 1) -
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (fun _ => 1)
            (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)) +
      nativeReplicaMarkedPlacementWeight β Su Sv C
        (fun _ => 1) (fun _ => 1)
        (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q) := by
  simp [nativeReplicaComponentSourceInterpolation]
  ring

theorem nativeReplicaComponentSourceInterpolation_hasDerivAt_left
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (s t : ℝ) :
    HasDerivAt
      (fun x => nativeReplicaComponentSourceInterpolation β p q Su Sv C x t)
      (t * (
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
            (fun _ => 1) (fun _ => 1) -
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (nativeWilsonCMP116Observable p) (fun _ => 1)
            (fun _ => 1) (nativeWilsonCMP116Observable q) -
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (nativeWilsonCMP116Observable q)
            (nativeWilsonCMP116Observable p) (fun _ => 1) +
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (fun _ => 1)
            (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)) +
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (nativeWilsonCMP116Observable p) (fun _ => 1)
            (fun _ => 1) (nativeWilsonCMP116Observable q) -
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (fun _ => 1)
            (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)) s := by
  let A := nativeReplicaMarkedPlacementWeight β Su Sv C
    (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
    (fun _ => 1) (fun _ => 1)
  let B := nativeReplicaMarkedPlacementWeight β Su Sv C
    (nativeWilsonCMP116Observable p) (fun _ => 1)
    (fun _ => 1) (nativeWilsonCMP116Observable q)
  let C' := nativeReplicaMarkedPlacementWeight β Su Sv C
    (fun _ => 1) (nativeWilsonCMP116Observable q)
    (nativeWilsonCMP116Observable p) (fun _ => 1)
  let D := nativeReplicaMarkedPlacementWeight β Su Sv C
    (fun _ => 1) (fun _ => 1)
    (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
  have hfun :
      (fun x => nativeReplicaComponentSourceInterpolation β p q Su Sv C x t) =
        (fun x => x * t * (A - B - C' + D) + x * (B - D) +
          t * (C' - D) + D) := by
    funext x
    simpa [A, B, C', D] using
      (nativeReplicaComponentSourceInterpolation_eq_bilinear_normal_form
        β p q Su Sv C x t)
  rw [hfun]
  have h₁ : HasDerivAt (fun x : ℝ => x * (t * (A - B - C' + D)))
      (t * (A - B - C' + D)) s :=
    by simpa only [id_eq, one_mul] using
      (hasDerivAt_id s).mul_const (t * (A - B - C' + D))
  have h₂ : HasDerivAt (fun x : ℝ => x * (B - D)) (B - D) s :=
    by simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const (B - D)
  have h₃ : HasDerivAt (fun _ : ℝ => t * (C' - D) + D) 0 s :=
    hasDerivAt_const s _
  convert (h₁.add h₂).add h₃ using 1
  · funext x
    simp only [Pi.add_apply]
    ring
  · ring

noncomputable def nativeReplicaComponentSourceMixedCoefficient
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) : ℝ :=
  nativeReplicaMarkedPlacementWeight β Su Sv C
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
      (fun _ => 1) (fun _ => 1) -
    nativeReplicaMarkedPlacementWeight β Su Sv C
      (nativeWilsonCMP116Observable p) (fun _ => 1)
      (fun _ => 1) (nativeWilsonCMP116Observable q) -
    nativeReplicaMarkedPlacementWeight β Su Sv C
      (fun _ => 1) (nativeWilsonCMP116Observable q)
      (nativeWilsonCMP116Observable p) (fun _ => 1) +
    nativeReplicaMarkedPlacementWeight β Su Sv C
      (fun _ => 1) (fun _ => 1)
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)

theorem nativeReplicaComponentSourceInterpolation_mixed_coefficient_hasDerivAt
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (t : ℝ) :
    HasDerivAt
      (fun x => x * nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C +
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (nativeWilsonCMP116Observable p) (fun _ => 1)
            (fun _ => 1) (nativeWilsonCMP116Observable q) -
        nativeReplicaMarkedPlacementWeight β Su Sv C
            (fun _ => 1) (fun _ => 1)
            (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q))
      (nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C) t := by
  let B := nativeReplicaMarkedPlacementWeight β Su Sv C
    (nativeWilsonCMP116Observable p) (fun _ => 1)
    (fun _ => 1) (nativeWilsonCMP116Observable q)
  let D := nativeReplicaMarkedPlacementWeight β Su Sv C
    (fun _ => 1) (fun _ => 1)
    (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
  have hlin : HasDerivAt
      (fun x : ℝ => x * nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C)
      (nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C) t := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id t).mul_const
        (nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C)
  have hconst : HasDerivAt (fun _ : ℝ => B - D) 0 t :=
    hasDerivAt_const t _
  convert hlin.add hconst using 1
  · funext x
    simp [B, D]
    ring
  · ring

noncomputable def nativeReplicaComponentSourceLeftDerivativeCoefficient
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) (t : ℝ) : ℝ :=
  t * nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C +
    nativeReplicaMarkedPlacementWeight β Su Sv C
      (nativeWilsonCMP116Observable p) (fun _ => 1)
      (fun _ => 1) (nativeWilsonCMP116Observable q) -
    nativeReplicaMarkedPlacementWeight β Su Sv C
      (fun _ => 1) (fun _ => 1)
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)

theorem nativeReplicaComponentNormalizedSourceLeftDerivativeCoefficient_hasDerivAt
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q)
    (hC : C = nativeReplicaMarkedComponent Su Sv p q)
    (t : ℝ) :
    HasDerivAt
      (fun x => nativeReplicaComponentSourceLeftDerivativeCoefficient
        β p q Su Sv C x /
        (2 * (nativeWilsonPartition L β)^2))
      (nativeNormalizedConnectedReplicaClusterWeight β p q (Su, Sv)) t := by
  have hden : 2 * (nativeWilsonPartition L β)^2 ≠ 0 := by
    exact (native_normalized_connected_replica_cluster_weight_denominator_pos
      L β hβ).ne'
  have hbase : HasDerivAt
      (fun x => nativeReplicaComponentSourceLeftDerivativeCoefficient
        β p q Su Sv C x)
      (nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C) t := by
    let B := nativeReplicaMarkedPlacementWeight β Su Sv C
      (nativeWilsonCMP116Observable p) (fun _ => 1)
      (fun _ => 1) (nativeWilsonCMP116Observable q)
    let D := nativeReplicaMarkedPlacementWeight β Su Sv C
      (fun _ => 1) (fun _ => 1)
      (nativeWilsonCMP116Observable p) (nativeWilsonCMP116Observable q)
    have hlin : HasDerivAt
        (fun x : ℝ => x * nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C)
        (nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C) t := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id t).mul_const
          (nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C)
    have hconst : HasDerivAt (fun _ : ℝ => B - D) 0 t :=
      hasDerivAt_const t _
    convert hlin.add hconst using 1
    · funext x
      simp [nativeReplicaComponentSourceLeftDerivativeCoefficient, B, D]
      ring
    · ring
  have hscaled := hbase.mul_const (1 / (2 * (nativeWilsonPartition L β)^2))
  have hvalue :
      nativeNormalizedConnectedReplicaClusterWeight β p q (Su, Sv) =
      nativeReplicaComponentSourceMixedCoefficient β p q Su Sv C /
        (2 * (nativeWilsonPartition L β)^2) := by
    subst C
    simpa [nativeReplicaComponentSourceMixedCoefficient,
      nativeReplicaMarkedPlacementWeight,
      nativeReplicaFactorizedSignedMarkedNumerator,
      nativeMarkedP1Q1LocalFirst, nativeMarkedP1Q1LocalSecond,
      nativeMarkedP1Q1OutsideFirst, nativeMarkedP1Q1OutsideSecond,
      nativeMarkedPlacementLocalFirst, nativeMarkedPlacementLocalSecond,
      nativeMarkedPlacementOutsideFirst, nativeMarkedPlacementOutsideSecond] using
      (native_normalized_connected_replica_cluster_weight_eq_factorized_signed_marked_numerator
        β hβ p q Su Sv hconn)
  convert hscaled using 1
  · funext x
    field_simp [hden]
  · rw [hvalue]
    field_simp [hden]

theorem nativeReplicaComponentSourceInterpolation_mixed_difference
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) :
    nativeReplicaComponentSourceInterpolation β p q Su Sv C 1 1 -
      nativeReplicaComponentSourceInterpolation β p q Su Sv C 1 0 -
      nativeReplicaComponentSourceInterpolation β p q Su Sv C 0 1 +
      nativeReplicaComponentSourceInterpolation β p q Su Sv C 0 0 =
      nativeReplicaFactorizedSignedMarkedNumerator β p q Su Sv C := by
  simp [nativeReplicaComponentSourceInterpolation,
    nativeReplicaMarkedPlacementWeight,
    nativeReplicaFactorizedSignedMarkedNumerator,
    nativeMarkedP1Q1LocalFirst, nativeMarkedP1Q1LocalSecond,
    nativeMarkedP1Q1OutsideFirst, nativeMarkedP1Q1OutsideSecond,
    nativeMarkedPlacementLocalFirst, nativeMarkedPlacementLocalSecond,
    nativeMarkedPlacementOutsideFirst, nativeMarkedPlacementOutsideSecond]

noncomputable def nativeReplicaComponentNormalizedSourceInterpolation
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (s t : ℝ) : ℝ :=
  nativeReplicaComponentSourceInterpolation β p q Su Sv C s t /
    (2 * (nativeWilsonPartition L β)^2)

theorem nativeReplicaComponentNormalizedSourceInterpolation_mixed_difference
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L)) :
    nativeReplicaComponentNormalizedSourceInterpolation β p q Su Sv C 1 1 -
      nativeReplicaComponentNormalizedSourceInterpolation β p q Su Sv C 1 0 -
      nativeReplicaComponentNormalizedSourceInterpolation β p q Su Sv C 0 1 +
      nativeReplicaComponentNormalizedSourceInterpolation β p q Su Sv C 0 0 =
      nativeReplicaFactorizedSignedMarkedNumerator β p q Su Sv C /
        (2 * (nativeWilsonPartition L β)^2) := by
  have hden : 2 * (nativeWilsonPartition L β)^2 ≠ 0 := by
    exact (native_normalized_connected_replica_cluster_weight_denominator_pos
      L β hβ).ne'
  rw [nativeReplicaComponentNormalizedSourceInterpolation,
    nativeReplicaComponentNormalizedSourceInterpolation,
    nativeReplicaComponentNormalizedSourceInterpolation,
    nativeReplicaComponentNormalizedSourceInterpolation]
  rw [← sub_div, ← sub_div, ← add_div]
  rw [nativeReplicaComponentSourceInterpolation_mixed_difference]

theorem nativeReplicaComponentNormalizedSourceInterpolation_eq_connected_weight
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (hconn : nativeReplicaPairConnected Su Sv p q)
    (hC : C = nativeReplicaMarkedComponent Su Sv p q) :
    nativeReplicaComponentNormalizedSourceInterpolation β p q Su Sv C 1 1 -
      nativeReplicaComponentNormalizedSourceInterpolation β p q Su Sv C 1 0 -
      nativeReplicaComponentNormalizedSourceInterpolation β p q Su Sv C 0 1 +
      nativeReplicaComponentNormalizedSourceInterpolation β p q Su Sv C 0 0 =
      nativeNormalizedConnectedReplicaClusterWeight β p q (Su, Sv) := by
  rw [nativeReplicaComponentNormalizedSourceInterpolation_mixed_difference β hβ]
  subst C
  exact (native_normalized_connected_replica_cluster_weight_eq_factorized_signed_marked_numerator
    β hβ p q Su Sv hconn).symm

/-! A same-carrier calculus weld for the normalized logarithmic response.

This is a DASHI real-analysis extension, not a claim that the component
interpolation above is already the physical Wilson source.  The hypotheses
keep the source partition `Z` and its two source directions on the same
`ℝ` carrier.  The resulting coefficient is the quotient required by the
CMP116 consumer: `I11 / Z - I10 * I01 / Z^2`. -/
theorem hasDerivAt_mixedLogSource_eq_quotient
    (Z : ℝ → ℝ → ℝ) (K : ℝ → ℝ)
    (I10 I01 I11 : ℝ)
    (hZpos : 0 < Z 0 0)
    (hZline : ∀ t, 0 < Z 0 t)
    (hleft : ∀ t, HasDerivAt (fun s => Z s t) (K t) 0)
    (hK : HasDerivAt K I11 0)
    (hright : HasDerivAt (fun t => Z 0 t) I01 0)
    (hI10 : K 0 = I10) :
    HasDerivAt
      (fun t => deriv (fun s => Real.log (Z s t)) 0)
      (I11 / Z 0 0 - I10 * I01 / (Z 0 0)^2) 0 := by
  have hZne : Z 0 0 ≠ 0 := ne_of_gt hZpos
  have hquot : HasDerivAt
      (fun t => K t / Z 0 t)
      ((I11 * Z 0 0 - K 0 * I01) / (Z 0 0)^2) 0 := by
    exact hK.div hright hZne
  have hpointwise :
      (fun t => deriv (fun s => Real.log (Z s t)) 0) =
        (fun t => K t / Z 0 t) := by
    funext t
    have hzt : Z 0 t ≠ 0 := ne_of_gt (hZline t)
    have hlog := (hleft t).log (hzt)
    simpa using hlog.deriv
  rw [hpointwise]
  convert hquot using 1
  rw [hI10]
  field_simp [hZne]

theorem hasDerivAt_mixedLogSource_eq_quotient_of_eventually_ne
    (Z : ℝ → ℝ → ℝ) (K : ℝ → ℝ)
    (I10 I01 I11 : ℝ)
    (hZpos : 0 < Z 0 0)
    (hZnear : ∀ᶠ t in 𝓝 (0 : ℝ), Z 0 t ≠ 0)
    (hleft : ∀ t, HasDerivAt (fun s => Z s t) (K t) 0)
    (hK : HasDerivAt K I11 0)
    (hright : HasDerivAt (fun t => Z 0 t) I01 0)
    (hI10 : K 0 = I10) :
    HasDerivAt
      (fun t => deriv (fun s => Real.log (Z s t)) 0)
      (I11 / Z 0 0 - I10 * I01 / (Z 0 0)^2) 0 := by
  have hZne : Z 0 0 ≠ 0 := ne_of_gt hZpos
  have hquot : HasDerivAt
      (fun t => K t / Z 0 t)
      ((I11 * Z 0 0 - K 0 * I01) / (Z 0 0)^2) 0 := by
    exact hK.div hright hZne
  have hev :
      (fun t => deriv (fun s => Real.log (Z s t)) 0) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => K t / Z 0 t) := by
    filter_upwards [hZnear] with t ht
    have hlog := (hleft t).log ht
    simpa using hlog.deriv
  have hlocal := hquot.congr_of_eventuallyEq hev
  convert hlocal using 1
  rw [hI10]
  field_simp [hZne]

/-! The literal unnormalised two-source Wilson partition.  This keeps the
original Haar measure and Wilson weight; the normalized response theorem is
used only to expose its exact finite polynomial, with the base partition
retained as the scale factor. -/
noncomputable def nativeWilsonTwoSourcePartition
    {L : ℕ} [NeZero L] (β : ℝ)
    (leftMark rightMark : NativeLinks L → ℝ) (s t : ℝ) : ℝ :=
  ∫ links : NativeLinks L,
    nativeWilsonWeight L β links *
      nativeMarkedProductObservable leftMark rightMark s t links ∂
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))

theorem nativeWilsonTwoSourcePartition_eq_scaled_polynomial
    {L : ℕ} [NeZero L] (β s t : ℝ) (hβ : 0 ≤ β)
    (leftMark rightMark : NativeLinks L → ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hProduct : Integrable
      (fun links => nativeWilsonWeight L β links *
        (leftMark links * rightMark links))
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) :
    nativeWilsonTwoSourcePartition β leftMark rightMark s t =
      nativeWilsonPartition L β *
        (1 + s * nativeWilsonNormalizedExpectation L β leftMark
          + t * nativeWilsonNormalizedExpectation L β rightMark
          + (s * t) * nativeWilsonNormalizedExpectation L β
            (fun links => leftMark links * rightMark links)) := by
  have hZ : nativeWilsonPartition L β ≠ 0 := by
    exact (native_wilson_partition_pos L β hβ).ne'
  have hresp := native_wilson_two_marked_response
    L β s t hβ leftMark rightMark hLeft hRight hProduct hZ
  unfold nativeWilsonTwoSourcePartition nativeWilsonNormalizedExpectation at *
  field_simp [hZ] at hresp ⊢
  simpa [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using hresp

theorem nativeWilsonTwoSourcePartition_sourceLine_pos_of_abs_lt
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (leftMark rightMark : NativeLinks L → ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hProduct : Integrable
      (fun links => nativeWilsonWeight L β links *
        (leftMark links * rightMark links))
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (t : ℝ)
    (hsmall : |t| *
      |nativeWilsonNormalizedExpectation L β rightMark| < 1) :
    0 < nativeWilsonTwoSourcePartition β leftMark rightMark 0 t := by
  let B : ℝ := nativeWilsonNormalizedExpectation L β rightMark
  have habs : |t * B| < 1 := by
    simpa [B, abs_mul] using hsmall
  have hinterval : -1 < t * B ∧ t * B < 1 := (abs_lt.mp habs)
  have hfactor : 0 < 1 + t * B := by linarith [hinterval.1]
  have hZ : 0 < nativeWilsonPartition L β :=
    native_wilson_partition_pos L β hβ
  rw [nativeWilsonTwoSourcePartition_eq_scaled_polynomial
    β 0 t hβ leftMark rightMark hLeft hRight hProduct]
  have htarget : 0 < nativeWilsonPartition L β * (1 + t * B) :=
    mul_pos hZ hfactor
  simpa [B] using htarget

theorem nativeWilsonTwoSourcePartition_sourceLine_eventually_ne
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (leftMark rightMark : NativeLinks L → ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hProduct : Integrable
      (fun links => nativeWilsonWeight L β links *
        (leftMark links * rightMark links))
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| *
      |nativeWilsonNormalizedExpectation L β rightMark| < 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      nativeWilsonTwoSourcePartition β leftMark rightMark 0 t ≠ 0 := by
  filter_upwards [hsmall] with t ht
  exact ne_of_gt (nativeWilsonTwoSourcePartition_sourceLine_pos_of_abs_lt
    β hβ leftMark rightMark hLeft hRight hProduct t ht)

theorem nativeWilsonTwoSourcePartition_mixedLogDerivative
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (leftMark rightMark : NativeLinks L → ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hProduct : Integrable
      (fun links => nativeWilsonWeight L β links *
        (leftMark links * rightMark links))
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hsourcePos : ∀ t : ℝ,
      0 < nativeWilsonTwoSourcePartition β leftMark rightMark 0 t) :
    HasDerivAt
      (fun t => deriv
        (fun s => Real.log
          (nativeWilsonTwoSourcePartition β leftMark rightMark s t)) 0)
      ((nativeWilsonPartition L β *
          nativeWilsonNormalizedExpectation L β
            (fun links => leftMark links * rightMark links)) /
        nativeWilsonPartition L β -
        (nativeWilsonPartition L β *
          nativeWilsonNormalizedExpectation L β leftMark) *
          (nativeWilsonPartition L β *
            nativeWilsonNormalizedExpectation L β rightMark) /
          (nativeWilsonPartition L β)^2) 0 := by
  let Z₀ : ℝ := nativeWilsonPartition L β
  let A : ℝ := nativeWilsonNormalizedExpectation L β leftMark
  let B : ℝ := nativeWilsonNormalizedExpectation L β rightMark
  let C : ℝ := nativeWilsonNormalizedExpectation L β
    (fun links => leftMark links * rightMark links)
  let Zsrc : ℝ → ℝ → ℝ :=
    nativeWilsonTwoSourcePartition β leftMark rightMark
  let K : ℝ → ℝ := fun t => Z₀ * (A + t * C)
  have hpoly : ∀ s t : ℝ,
      Zsrc s t = Z₀ * (1 + s * A + t * B + (s * t) * C) := by
    intro s t
    simpa [Zsrc, Z₀, A, B, C] using
      (nativeWilsonTwoSourcePartition_eq_scaled_polynomial
        β s t hβ leftMark rightMark hLeft hRight hProduct)
  have hleft : ∀ t : ℝ, HasDerivAt (fun s => Zsrc s t) (K t) 0 := by
    intro t
    have heq : (fun s => Zsrc s t) =
        (fun s => Z₀ * (1 + s * A + t * B + (s * t) * C)) := by
      funext s
      exact hpoly s t
    rw [heq]
    have hlin : HasDerivAt
        (fun s : ℝ => s * (Z₀ * (A + t * C)))
        (Z₀ * (A + t * C)) 0 := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id (0 : ℝ)).mul_const (Z₀ * (A + t * C))
    have hconst : HasDerivAt
        (fun _ : ℝ => Z₀ * (1 + t * B)) 0 0 :=
      hasDerivAt_const 0 _
    convert hlin.add hconst using 1
    · funext s
      simp only [Pi.add_apply]
      ring
    · simp [K]
  have hK : HasDerivAt K (Z₀ * C) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t * (Z₀ * C)) (Z₀ * C) 0 := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id (0 : ℝ)).mul_const (Z₀ * C)
    have hconst : HasDerivAt (fun _ : ℝ => Z₀ * A) 0 0 :=
      hasDerivAt_const 0 _
    convert hlin.add hconst using 1
    · funext t
      simp [K]
      ring
    · ring
  have hright : HasDerivAt (fun t => Zsrc 0 t) (Z₀ * B) 0 := by
    have heq : (fun t => Zsrc 0 t) =
        (fun t => Z₀ * (1 + t * B)) := by
      funext t
      rw [hpoly]
      ring
    rw [heq]
    have hlin : HasDerivAt (fun t : ℝ => t * (Z₀ * B)) (Z₀ * B) 0 := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id (0 : ℝ)).mul_const (Z₀ * B)
    have hconst : HasDerivAt (fun _ : ℝ => Z₀) 0 0 :=
      hasDerivAt_const 0 _
    convert hlin.add hconst using 1
    · funext t
      simp only [Pi.add_apply]
      ring
    · ring
  have hmain := hasDerivAt_mixedLogSource_eq_quotient
    Zsrc K (Z₀ * A) (Z₀ * B) (Z₀ * C)
    (hsourcePos 0) hsourcePos hleft hK hright (by simp [K])
  have h00 : Zsrc 0 0 = Z₀ := by
    rw [hpoly]
    ring
  rw [h00] at hmain
  change HasDerivAt
    (fun t => deriv (fun s => Real.log (Zsrc s t)) 0)
    (Z₀ * C / Z₀ - (Z₀ * A) * (Z₀ * B) / Z₀^2) 0
  exact hmain

/-! The preceding source theorem is now read back as the covariance of the
literal bounded observables on the same native Haar/Gibbs carrier.  This is a
finite same-object weld only: it does not identify the native observable with
the Agda CMP116 differentiated source. -/
theorem nativeWilsonTwoSourcePartition_mixedLogDerivative_eq_covariance
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (leftMark rightMark : BoundedContinuousFunction (NativeLinks L) ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hProduct : Integrable
      (fun links => nativeWilsonWeight L β links *
        (leftMark links * rightMark links))
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hsourcePos : ∀ t : ℝ,
      0 < nativeWilsonTwoSourcePartition β leftMark rightMark 0 t) :
    HasDerivAt
      (fun t => deriv
        (fun s => Real.log
          (nativeWilsonTwoSourcePartition β leftMark rightMark s t)) 0)
      (nativeWilsonProbabilityCovariance L β hβ leftMark rightMark) 0 := by
  have hmain := nativeWilsonTwoSourcePartition_mixedLogDerivative
    β hβ leftMark rightMark hLeft hRight hProduct hsourcePos
  have hcov := native_wilson_probability_covariance_eq_normalized
    L β hβ leftMark rightMark
  have hZ : nativeWilsonPartition L β ≠ 0 :=
    (native_wilson_partition_pos L β hβ).ne'
  convert hmain using 1
  rw [hcov]
  field_simp [hZ]

/-! The same finite calculus with the minimal local hypothesis actually used by
the logarithm: nonvanishing of the source line in a neighborhood of zero.
This avoids turning a local source-admissibility fact into a global positivity
assumption. -/
theorem nativeWilsonTwoSourcePartition_mixedLogDerivative_of_eventually_ne
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (leftMark rightMark : BoundedContinuousFunction (NativeLinks L) ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hProduct : Integrable
      (fun links => nativeWilsonWeight L β links *
        (leftMark links * rightMark links))
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hsourceNear : ∀ᶠ t in 𝓝 (0 : ℝ),
      nativeWilsonTwoSourcePartition β leftMark rightMark 0 t ≠ 0) :
    HasDerivAt
      (fun t => deriv
        (fun s => Real.log
          (nativeWilsonTwoSourcePartition β leftMark rightMark s t)) 0)
      (nativeWilsonProbabilityCovariance L β hβ
        leftMark rightMark) 0 := by
  let Z₀ : ℝ := nativeWilsonPartition L β
  let A : ℝ := nativeWilsonNormalizedExpectation L β leftMark
  let B : ℝ := nativeWilsonNormalizedExpectation L β rightMark
  let C : ℝ := nativeWilsonNormalizedExpectation L β
    (fun links => leftMark links * rightMark links)
  let Zsrc : ℝ → ℝ → ℝ :=
    nativeWilsonTwoSourcePartition β leftMark rightMark
  let K : ℝ → ℝ := fun t => Z₀ * (A + t * C)
  have hpoly : ∀ s t : ℝ,
      Zsrc s t = Z₀ * (1 + s * A + t * B + (s * t) * C) := by
    intro s t
    simpa [Zsrc, Z₀, A, B, C] using
      (nativeWilsonTwoSourcePartition_eq_scaled_polynomial
        β s t hβ leftMark rightMark hLeft hRight hProduct)
  have hleft : ∀ t : ℝ, HasDerivAt (fun s => Zsrc s t) (K t) 0 := by
    intro t
    have heq : (fun s => Zsrc s t) =
        (fun s => Z₀ * (1 + s * A + t * B + (s * t) * C)) := by
      funext s
      exact hpoly s t
    rw [heq]
    have hlin : HasDerivAt
        (fun s : ℝ => s * (Z₀ * (A + t * C)))
        (Z₀ * (A + t * C)) 0 := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id (0 : ℝ)).mul_const (Z₀ * (A + t * C))
    have hconst : HasDerivAt
        (fun _ : ℝ => Z₀ * (1 + t * B)) 0 0 :=
      hasDerivAt_const 0 _
    convert hlin.add hconst using 1
    · funext s
      simp only [Pi.add_apply]
      ring
    · simp [K]
  have hK : HasDerivAt K (Z₀ * C) 0 := by
    have hlin : HasDerivAt
        (fun t : ℝ => t * (Z₀ * C)) (Z₀ * C) 0 := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id (0 : ℝ)).mul_const (Z₀ * C)
    have hconst : HasDerivAt (fun _ : ℝ => Z₀ * A) 0 0 :=
      hasDerivAt_const 0 _
    convert hlin.add hconst using 1
    · funext t
      simp [K]
      ring
    · ring
  have hright : HasDerivAt (fun t => Zsrc 0 t) (Z₀ * B) 0 := by
    have heq : (fun t => Zsrc 0 t) =
        (fun t => Z₀ * (1 + t * B)) := by
      funext t
      rw [hpoly]
      ring
    rw [heq]
    have hlin : HasDerivAt
        (fun t : ℝ => t * (Z₀ * B)) (Z₀ * B) 0 := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id (0 : ℝ)).mul_const (Z₀ * B)
    have hconst : HasDerivAt (fun _ : ℝ => Z₀) 0 0 :=
      hasDerivAt_const 0 _
    convert hlin.add hconst using 1
    · funext t
      simp only [Pi.add_apply]
      ring
    · ring
  have h00 : Zsrc 0 0 = Z₀ := by
    rw [hpoly]
    ring
  have hmain := hasDerivAt_mixedLogSource_eq_quotient_of_eventually_ne
    Zsrc K (Z₀ * A) (Z₀ * B) (Z₀ * C)
    (by
      rw [h00]
      exact native_wilson_partition_pos L β hβ)
    hsourceNear hleft hK hright (by simp [K])
  rw [h00] at hmain
  have hcov := native_wilson_probability_covariance_eq_normalized
    L β hβ leftMark rightMark
  have hZ : nativeWilsonPartition L β ≠ 0 :=
    (native_wilson_partition_pos L β hβ).ne'
  have hZ₀ : Z₀ ≠ 0 := by
    simpa [Z₀] using hZ
  convert hmain using 1
  rw [hcov]
  simp only [A, B, C]
  field_simp [hZ₀]

/-! A literal source specialization of the preceding calculus receipt.  The
marks are the native CMP116 plaquette and time-translated plaquette
observables, rather than arbitrary bounded continuous functions.  This is
still a finite native Lean theorem; it deliberately does not identify the
native carrier with the Agda `originalWilsonMeasure`. -/
theorem nativeWilsonCMP116TwoSourcePartition_mixedLogDerivative_eq_covariance
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ)
    (hsourcePos : ∀ t : ℝ,
      0 < nativeWilsonTwoSourcePartition β
        (nativeWilsonCMP116Observable left)
        (nativeWilsonCMP116TimeTranslate right time) 0 t) :
    HasDerivAt
      (fun t => deriv
        (fun s => Real.log
          (nativeWilsonTwoSourcePartition β
            (nativeWilsonCMP116Observable left)
            (nativeWilsonCMP116TimeTranslate right time) s t)) 0)
      (nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable left)
        (nativeWilsonCMP116TimeTranslate right time)) 0 := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let f : BoundedContinuousFunction (NativeLinks L) ℝ :=
    nativeWilsonCMP116Observable left
  let g : BoundedContinuousFunction (NativeLinks L) ℝ :=
    nativeWilsonCMP116TimeTranslate right time
  have hW : Integrable (nativeWilsonWeight L β) μ := by
    exact native_wilson_weight_integrable L β hβ
  have hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * f links) μ := by
    exact hW.mul_bdd f.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  have hRight : Integrable
      (fun links => nativeWilsonWeight L β links * g links) μ := by
    exact hW.mul_bdd g.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall g.norm_coe_le_norm)
  have hProduct : Integrable
      (fun links => nativeWilsonWeight L β links * (f links * g links)) μ := by
    exact hW.mul_bdd (f.measurable.mul g.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun links =>
        (f * g).norm_coe_le_norm links))
  simpa [μ, f, g] using
    (nativeWilsonTwoSourcePartition_mixedLogDerivative_eq_covariance
      (L := L) β hβ f g hLeft hRight hProduct hsourcePos)

/-! Literal CMP116 marks with local source admissibility.  The premise is the
explicit neighborhood bound used by `nativeWilsonTwoSourcePartition_sourceLine_pos_of_abs_lt`,
not positivity on the entire source line. -/
theorem nativeWilsonCMP116TwoSourcePartition_mixedLogDerivative_of_local_source
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ)
    (hsmall : ∀ᶠ t in 𝓝 (0 : ℝ),
      |t| *
        |nativeWilsonNormalizedExpectation L β
          (nativeWilsonCMP116TimeTranslate right time)| < 1) :
    HasDerivAt
      (fun t => deriv
        (fun s => Real.log
          (nativeWilsonTwoSourcePartition β
            (nativeWilsonCMP116Observable left)
            (nativeWilsonCMP116TimeTranslate right time) s t)) 0)
      (nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable left)
        (nativeWilsonCMP116TimeTranslate right time)) 0 := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let f : BoundedContinuousFunction (NativeLinks L) ℝ :=
    nativeWilsonCMP116Observable left
  let g : BoundedContinuousFunction (NativeLinks L) ℝ :=
    nativeWilsonCMP116TimeTranslate right time
  have hW : Integrable (nativeWilsonWeight L β) μ := by
    exact native_wilson_weight_integrable L β hβ
  have hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * f links) μ := by
    exact hW.mul_bdd f.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  have hRight : Integrable
      (fun links => nativeWilsonWeight L β links * g links) μ := by
    exact hW.mul_bdd g.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall g.norm_coe_le_norm)
  have hProduct : Integrable
      (fun links => nativeWilsonWeight L β links * (f links * g links)) μ := by
    exact hW.mul_bdd (f.measurable.mul g.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun links =>
        (f * g).norm_coe_le_norm links))
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ),
      nativeWilsonTwoSourcePartition β f g 0 t ≠ 0 := by
    exact nativeWilsonTwoSourcePartition_sourceLine_eventually_ne
      β hβ f g hLeft hRight hProduct hsmall
  simpa [μ, f, g] using
    (nativeWilsonTwoSourcePartition_mixedLogDerivative_of_eventually_ne
      (L := L) β hβ f g hLeft hRight hProduct hnear)

/-! The literal neighborhood condition is automatic for the finite native
observable: a sufficiently small source parameter makes the affine source
line nonzero. -/
theorem nativeWilsonCMP116TwoSourcePartition_mixedLogDerivative_of_auto_local_source
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ) :
    HasDerivAt
      (fun t => deriv
        (fun s => Real.log
          (nativeWilsonTwoSourcePartition β
            (nativeWilsonCMP116Observable left)
            (nativeWilsonCMP116TimeTranslate right time) s t)) 0)
      (nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable left)
        (nativeWilsonCMP116TimeTranslate right time)) 0 := by
  let B : ℝ := nativeWilsonNormalizedExpectation L β
    (nativeWilsonCMP116TimeTranslate right time)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * |B| < 1 := by
    let ε : ℝ := 1 / (|B| + 1)
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    filter_upwards [
      eventually_gt_nhds (show -ε < (0 : ℝ) by linarith),
      eventually_lt_nhds hε] with t hlow hupp
    have habs : |t| < ε := (abs_lt).2 ⟨hlow, hupp⟩
    have hB : 0 ≤ |B| := abs_nonneg B
    calc
      |t| * |B| ≤ |t| * (|B| + 1) := by
        nlinarith [abs_nonneg t]
      _ < ε * (|B| + 1) := by
        exact mul_lt_mul_of_pos_right habs (by positivity)
      _ ≤ 1 := by
        dsimp [ε]
        have hden : 0 < |B| + 1 := by positivity
        field_simp
        exact le_rfl
  exact nativeWilsonCMP116TwoSourcePartition_mixedLogDerivative_of_local_source
    β hβ left right time (by simpa [B] using hsmall)

/-! The component-cover estimate in the preceding theorem is often used
through a geometric tail.  Expose its pointwise form on the same normalized
replica carrier, keeping the explicit `2 * Z^2` normalization. -/

theorem nativeReplicaComponentFiber_abs_sum_le_geometric_charge
    {L : ℕ} [NeZero L]
    {p q : NativePlaquetteIndex L}
    {C : Finset (NativePlaquetteIndex L)}
    (β : ℝ) (hβ : 0 ≤ β)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (hβpos : 0 < β)
    (hpq : p ≠ q)
    (hC : C ⊆ nativePlaquetteSet L)
    (hCimage : C ∈ (nativeConnectedReplicaClusters p q).image
      (fun x => nativeReplicaMarkedComponent x.1 x.2 p q))
    (ha1 : Real.exp (|β| * 2) - 1 ≤ 1) :
    |∑ x ∈ nativeReplicaComponentFiber p q C,
        nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
      (2 / (Real.exp (|β| * 2) - 1) ^ 2) *
        (4 * Real.exp (1028 * β) *
          (Real.exp (|β| * 2) - 1)) ^ C.card := by
  let a : ℝ := Real.exp (|β| * 2) - 1
  let b : ℝ := 4 * Real.exp (1028 * β) * a
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hbound := nativeReplicaComponentFiber_abs_sum_le_component_cover_charge
    (L := L) (p := p) (q := q) (C := C) β hβ hp hq hC ha1
  have hcard : 2 ≤ C.card := by
    have hCmem : C ∈ nativeConnectedMarkedPolymers L p q := by
      exact nativeReplicaComponentImage_subset_connectedMarkedPolymers
        p q hp hq hCimage
    have hroot : C ∈ nativeConnectedRootedPolymers L p :=
      (Finset.mem_filter.mp hCmem).1
    have hpC : p ∈ C := (Finset.mem_filter.mp hroot).2.2
    have hqC : q ∈ C := (Finset.mem_filter.mp hCmem).2
    have hpair : ({p, q} : Finset (NativePlaquetteIndex L)) ⊆ C := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hpC
      · exact hqC
    have hpair_card : ({p, q} : Finset (NativePlaquetteIndex L)).card ≤ C.card :=
      Finset.card_le_card hpair
    have hpair_eq : ({p, q} : Finset (NativePlaquetteIndex L)).card = 2 := by
      simp [hpq]
    omega
  have ha_pos : 0 < a := by
    dsimp [a]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hpow : a ^ (C.card - 2) = a ^ C.card / a ^ 2 := by
    calc
      a ^ (C.card - 2) =
          (a ^ (C.card - 2) * a ^ 2) / a ^ 2 := by
            field_simp [ha_pos.ne']
      _ = a ^ C.card / a ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hpow] at hbound
  calc
    |∑ x ∈ nativeReplicaComponentFiber p q C,
        nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
      Real.exp (514 * β * (C.card : ℝ)) ^ 2 / 2 *
        (4 * (4 : ℝ) ^ C.card * (a ^ C.card / a ^ 2)) := hbound
    _ = (2 / a ^ 2) * b ^ C.card := by
      dsimp [b]
      rw [pow_two, ← Real.exp_add]
      have hexp :
          514 * β * (C.card : ℝ) + 514 * β * (C.card : ℝ) =
            (C.card : ℝ) * (1028 * β) := by ring
      rw [hexp, Real.exp_nat_mul]
      field_simp [ha_pos.ne']
      ring_nf
    _ = (2 / (Real.exp (|β| * 2) - 1) ^ 2) *
        (4 * Real.exp (1028 * β) *
          (Real.exp (|β| * 2) - 1)) ^ C.card := by
      rfl

set_option maxHeartbeats 800000 in
theorem nativeReplicaComponentFiber_abs_sum_tail_le
    {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (hβpos : 0 < β)
    (p : NativePlaquetteIndex L) (time : ℕ)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : nativeTimeTranslateIndex p time ∈ nativePlaquetteSet L)
    (hpq : p ≠ nativeTimeTranslateIndex p time)
    (hsmall : (257 : ℝ) ^ 2 *
        (4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1)) ≤ 1 / 5) :
    (∑ C ∈ ((nativeConnectedReplicaClusters p
        (nativeTimeTranslateIndex p time)).image
          (fun x => nativeReplicaMarkedComponent x.1 x.2 p
            (nativeTimeTranslateIndex p time))).filter
          (fun C => nativePeriodicTimeDistance L time < C.card),
      |∑ x ∈ nativeReplicaComponentFiber p
          (nativeTimeTranslateIndex p time) C,
          nativeNormalizedConnectedReplicaClusterWeight β p
            (nativeTimeTranslateIndex p time) x|) ≤
      (2 / (Real.exp (β * 2) - 1) ^ 2) *
        (((257 : ℝ) ^ 2 *
          (4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1))) ^
            (nativePeriodicTimeDistance L time + 1)) /
        (1 - (257 : ℝ) ^ 2 *
          (4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1))) := by
  classical
  let q : NativePlaquetteIndex L := nativeTimeTranslateIndex p time
  let d : ℕ := nativePeriodicTimeDistance L time
  let a : ℝ := Real.exp (β * 2) - 1
  let b : ℝ := 4 * Real.exp (1028 * β) * a
  let r : ℝ := (257 : ℝ) ^ 2 * b
  let K : Finset (Finset (NativePlaquetteIndex L)) :=
    (nativeConnectedReplicaClusters p q).image
      (fun x => nativeReplicaMarkedComponent x.1 x.2 p q)
  let S : Finset (Finset (NativePlaquetteIndex L)) :=
    K.filter (fun C => d < C.card)
  let T : Finset ℕ := Finset.Ico (d + 1)
      (Fintype.card (NativePlaquetteIndex L) + 1)
  have ha_pos : 0 < a := by
    dsimp [a]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    positivity
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr_small : r ≤ 1 / 5 := by
    simpa [r, b, a, abs_of_nonneg hβ] using hsmall
  have hr_lt_one : r < 1 := lt_of_le_of_lt hr_small (by norm_num)
  have hden : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hmaps : ∀ C ∈ S, C.card ∈ T := by
    intro C hC
    simp only [S, T, Finset.mem_filter, Finset.mem_Ico] at hC ⊢
    have hle : C.card ≤ Fintype.card (NativePlaquetteIndex L) :=
      Finset.card_le_univ C
    exact ⟨hC.2, by omega⟩
  have hpowtail :
      (∑ C ∈ S, b ^ C.card) ≤
        ∑ j ∈ T, (257 : ℝ) ^ (2 * j) * b ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro j hj
    let Sj : Finset (Finset (NativePlaquetteIndex L)) :=
      S.filter (fun C => C.card = j)
    have hj_ge : d + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hSj_sub :
        Sj ⊆ (Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
          (fun C => p ∈ C ∧ C ∈ nativeConnectedPolymers L ∧
            C.card = n + 1) := by
      intro C hC
      have hCS := Finset.mem_filter.mp hC
      have hCK := Finset.mem_filter.mp hCS.1
      have hmarked : C ∈ nativeConnectedMarkedPolymers L p q :=
        nativeReplicaComponentImage_subset_connectedMarkedPolymers
          p q hp hq hCK.1
      have hroot : C ∈ nativeConnectedRootedPolymers L p :=
        (Finset.mem_filter.mp hmarked).1
      have hroot' := (Finset.mem_filter.mp hroot).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hroot'.2, hroot'.1, hCS.2⟩
    have hcardSj : Sj.card ≤ 257 ^ (2 * (n + 1)) := by
      have h1 := Finset.card_le_card hSj_sub
      have h2 := NativeWalk.nativeConnectedPolymer_card_through_le p n
      have h3 : 257 ^ (2 * n) ≤ 257 ^ (2 * (n + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact h1.trans (h2.trans h3)
    change (Finset.sum Sj (fun C => b ^ C.card)) ≤
      (257 : ℝ) ^ (2 * (n + 1)) * b ^ (n + 1)
    calc
      Finset.sum Sj (fun C => b ^ C.card) =
          (Sj.card : ℝ) * b ^ (n + 1) := by
        calc
          Finset.sum Sj (fun C => b ^ C.card) =
              Finset.sum Sj (fun _ => b ^ (n + 1)) := by
            apply Finset.sum_congr rfl
            intro C hC
            simpa using congrArg (fun m : ℕ => b ^ m)
              (Finset.mem_filter.mp hC).2
          _ = Sj.card • b ^ (n + 1) := by simp [Finset.sum_const]
          _ = (Sj.card : ℝ) * b ^ (n + 1) := by simp [nsmul_eq_mul]
      _ ≤ (257 : ℝ) ^ (2 * (n + 1)) * b ^ (n + 1) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardSj)
          (pow_nonneg hb_nonneg _)
  have hrewrite :
      (∑ j ∈ T, (257 : ℝ) ^ (2 * j) * b ^ j) =
        ∑ j ∈ T, r ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [r]
    rw [pow_mul, mul_pow]
    simp [b, mul_pow, mul_assoc]
  have hgeom : (∑ j ∈ T, r ^ j) ≤ r ^ (d + 1) / (1 - r) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hfactor :
        (∑ k ∈ Finset.range
            (Fintype.card (NativePlaquetteIndex L) + 1 - (d + 1)),
          r ^ (d + 1 + k)) =
          r ^ (d + 1) *
            ∑ k ∈ Finset.range
              (Fintype.card (NativePlaquetteIndex L) + 1 - (d + 1)),
            r ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_add]
    rw [hfactor]
    have hsum :
        (∑ k ∈ Finset.range
            (Fintype.card (NativePlaquetteIndex L) + 1 - (d + 1)), r ^ k) ≤
          1 / (1 - r) := by
      rw [geom_sum_eq hr_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg hr_nonneg _)) hden.le
    exact (mul_le_mul_of_nonneg_left hsum
      (pow_nonneg hr_nonneg _)).trans_eq (by rw [mul_one_div])
  have hcharge :
      (∑ C ∈ S,
        |∑ x ∈ nativeReplicaComponentFiber p q C,
          nativeNormalizedConnectedReplicaClusterWeight β p q x|) ≤
      (2 / a ^ 2) * (∑ C ∈ S, b ^ C.card) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro C hC
    have hCK := (Finset.mem_filter.mp hC).1
    have hCsub : C ⊆ nativePlaquetteSet L := by
      have hmarked := nativeReplicaComponentImage_subset_connectedMarkedPolymers
        p q hp hq hCK
      have hroot : C ∈ nativeConnectedRootedPolymers L p :=
        (Finset.mem_filter.mp hmarked).1
      have hconnected : C ∈ nativeConnectedPolymers L :=
        (Finset.mem_filter.mp hroot).2.1
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hconnected).1
    have ha1 : a ≤ 1 := by
      have hexp1028 : 1 ≤ Real.exp (1028 * β) :=
        Real.one_le_exp (by positivity)
      have hcoef : 0 ≤ (257 : ℝ) ^ 2 * 4 * Real.exp (1028 * β) := by
        positivity
      have hcoef_ge : 1 ≤ (257 : ℝ) ^ 2 * 4 * Real.exp (1028 * β) := by
        nlinarith [hexp1028]
      dsimp [r, b] at hr_small
      nlinarith [hr_small]
    have hchargeC := nativeReplicaComponentFiber_abs_sum_le_geometric_charge
      β hβ hp hq hβpos hpq hCsub hCK (by
        simpa [a, abs_of_nonneg hβ] using ha1)
    simpa [q, a, b, abs_of_nonneg hβ] using hchargeC
  calc
    (∑ C ∈ S,
        |∑ x ∈ nativeReplicaComponentFiber p q C,
          nativeNormalizedConnectedReplicaClusterWeight β p q x|) ≤
      (2 / a ^ 2) * (∑ C ∈ S, b ^ C.card) := hcharge
    _ ≤ (2 / a ^ 2) * (∑ j ∈ T, r ^ j) := by
      exact mul_le_mul_of_nonneg_left (hrewrite.symm ▸ hpowtail) (by positivity)
    _ ≤ (2 / a ^ 2) * (r ^ (d + 1) / (1 - r)) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (2 / (Real.exp (β * 2) - 1) ^ 2) *
        (((257 : ℝ) ^ 2 *
          (4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1))) ^
            (nativePeriodicTimeDistance L time + 1)) /
        (1 - (257 : ℝ) ^ 2 *
          (4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1))) := by
      dsimp [a, b, r, d, q]
      ring

end
end RequestProject.YangMills
