import YangMills.CompactGroupWilsonClusteringCore
import YangMills.CompactGroupWilsonMarkedFactorization
import YangMills.NativeSU2WilsonSmallBetaClustering

/-!
# Finite-Support Bounded Cylinder Observable Clustering for Compact-Group Wilson Models

This module extends the small-`β` uniform-in-volume exponential clustering bound
of `CompactGroupWilsonMarkedFactorization` from single plaquettes to arbitrary
bounded measurable observables `F, G : M.Links L → ℝ` supported on nonempty
finite plaquette covers `PF, PG ⊆ nativePlaquetteSet L` separated in periodic
Euclidean time by at least `d : ℕ`.

## Source attribution

- Wilson lattice gauge action and plaquette observable:
  K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974), 2445–2459,
  DOI: `10.1103/PhysRevD.10.2445`.
- Lattice Gibbs measure and cluster/polymer expansion framework:
  K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys.
  110 (1978), 440–471, DOI: `10.1016/0003-4916(78)90039-8`;
  T. Bałaban, *Renormalization Group Approach to Lattice Gauge Field Theories.
  II. Cluster Expansions*, Commun. Math. Phys. 116 (1988), 1–22,
  DOI: `10.1007/BF01239022`.
- All finite-support block-component cancellation, safe-complement resummation,
  and polymer counting bounds below are DASHI formalizations reusing
  `CompactGroupWilsonClusteringCore`, `CompactGroupWilsonMarkedFactorization`,
  and the pure `Finset (NativePlaquetteIndex L)` combinatorics in
  `NativeSU2WilsonMarkedLocalization` and `NativeSU2WilsonConnectedWalk`.
-/

namespace RequestProject.YangMills

open MeasureTheory
open ProbabilityTheory
open Classical

noncomputable section

section SetGraphCombinatorics

variable {L : ℕ}

/-- Block connectedness between nonempty marked plaquette sets `PF` and `PG` inside
`Su ∪ Sv ∪ (PF ∪ PG)`. -/
def replicaSetPairConnected (Su Sv PF PG : Finset (NativePlaquetteIndex L)) : Prop :=
  ∃ p ∈ PF, ∃ q ∈ PG, ∃ hp : p ∈ Su ∪ Sv ∪ (PF ∪ PG),
    ∃ hq : q ∈ Su ∪ Sv ∪ (PF ∪ PG),
      (nativePlaquetteGraph (Su ∪ Sv ∪ (PF ∪ PG))).Reachable ⟨p, hp⟩ ⟨q, hq⟩

/-- Union of all connected components of `Su ∪ Sv ∪ R` that intersect `S`. -/
def replicaBlockComponent (Su Sv R S : Finset (NativePlaquetteIndex L)) :
    Finset (NativePlaquetteIndex L) :=
  let T := Su ∪ Sv ∪ R
  T.filter fun r => ∃ s ∈ S, ∃ hs : s ∈ T, ∃ hr : r ∈ T,
    (nativePlaquetteGraph T).Reachable ⟨s, hs⟩ ⟨r, hr⟩

theorem replicaBlockComponent_subset_union (Su Sv R S : Finset (NativePlaquetteIndex L)) :
    replicaBlockComponent Su Sv R S ⊆ Su ∪ Sv ∪ R :=
  Finset.filter_subset _ _

theorem replicaBlockComponent_subset_self {Su Sv R S : Finset (NativePlaquetteIndex L)}
    (hSR : S ⊆ R) :
    S ⊆ replicaBlockComponent Su Sv R S := by
  intro s hs
  have hsT : s ∈ Su ∪ Sv ∪ R := Finset.mem_union_right _ (hSR hs)
  exact Finset.mem_filter.mpr ⟨hsT, s, hs, hsT, hsT, SimpleGraph.Reachable.refl _⟩

theorem replicaBlockComponent_support_disjoint_of_not_mem
    (Su Sv R S : Finset (NativePlaquetteIndex L))
    {r : NativePlaquetteIndex L} (hrT : r ∈ Su ∪ Sv ∪ R)
    (hrC : r ∉ replicaBlockComponent Su Sv R S) :
    Disjoint (nativePlaquetteSupport r)
      (nativeReplicaLinkSupport (replicaBlockComponent Su Sv R S)) := by
  rw [Finset.disjoint_left]
  intro e her heC
  obtain ⟨c, hcC, hec⟩ := Finset.mem_biUnion.mp heC
  have hcT : c ∈ Su ∪ Sv ∪ R := replicaBlockComponent_subset_union Su Sv R S hcC
  have hne : c ≠ r := fun h => hrC (h ▸ hcC)
  have hneSub : (⟨c, hcT⟩ : ↥(Su ∪ Sv ∪ R)) ≠ ⟨r, hrT⟩ := fun h => hne (congrArg Subtype.val h)
  have hadj : (nativePlaquetteGraph (Su ∪ Sv ∪ R)).Adj ⟨c, hcT⟩ ⟨r, hrT⟩ :=
    ⟨hneSub, ⟨e, Finset.mem_inter.mpr ⟨hec, her⟩⟩⟩
  obtain ⟨s, hsS, hsT, _, hreach⟩ := (Finset.mem_filter.mp hcC).2
  exact hrC (Finset.mem_filter.mpr ⟨hrT, s, hsS, hsT, hrT, hreach.trans hadj.reachable⟩)

theorem replicaBlockComponent_disjoint_PG_of_not_connected
    (Su Sv PF PG : Finset (NativePlaquetteIndex L))
    (hdisc : ¬ replicaSetPairConnected Su Sv PF PG) :
    ∀ q ∈ PG, Disjoint (nativePlaquetteSupport q)
      (nativeReplicaLinkSupport (replicaBlockComponent Su Sv (PF ∪ PG) PF)) := by
  intro q hq
  have hqT : q ∈ Su ∪ Sv ∪ (PF ∪ PG) :=
    Finset.mem_union_right _ (Finset.mem_union_right _ hq)
  have hqNot : q ∉ replicaBlockComponent Su Sv (PF ∪ PG) PF := by
    intro hqC
    obtain ⟨p, hp, hpT, _, hreach⟩ := (Finset.mem_filter.mp hqC).2
    exact hdisc ⟨p, hp, q, hq, hpT, hqT, hreach⟩
  exact replicaBlockComponent_support_disjoint_of_not_mem Su Sv (PF ∪ PG) PF hqT hqNot

private theorem walk_stays_in_of_disjoint
    {A B : Finset (NativePlaquetteIndex L)}
    (hDisj : ∀ a ∈ A, ∀ b ∈ B, b ∉ A →
      Disjoint (nativePlaquetteSupport a) (nativePlaquetteSupport b))
    {u v : ↥B} (w : (nativePlaquetteGraph B).Walk u v) (hu : u.1 ∈ A) :
    v.1 ∈ A := by
  induction w with
  | nil => exact hu
  | @cons u x v hadj _ ih =>
    apply ih
    by_contra hxA
    have hdis := hDisj u.1 hu x.1 x.2 hxA
    rcases hadj.2 with ⟨e, he⟩
    rw [Finset.mem_inter] at he
    exact Finset.disjoint_left.mp hdis he.1 he.2

private def walkRestrict
    {A B : Finset (NativePlaquetteIndex L)}
    (hDisj : ∀ a ∈ A, ∀ b ∈ B, b ∉ A →
      Disjoint (nativePlaquetteSupport a) (nativePlaquetteSupport b))
    {u v : ↥B} (w : (nativePlaquetteGraph B).Walk u v) (hu : u.1 ∈ A) :
    (nativePlaquetteGraph A).Walk ⟨u.1, hu⟩
      ⟨v.1, walk_stays_in_of_disjoint hDisj w hu⟩ := by
  induction w with
  | nil => exact SimpleGraph.Walk.nil
  | @cons u x v hadj w' ih =>
    have hxA : x.1 ∈ A := by
      by_contra hxnot
      rcases hadj.2 with ⟨e, he⟩
      rw [Finset.mem_inter] at he
      exact Finset.disjoint_left.mp (hDisj u.1 hu x.1 x.2 hxnot) he.1 he.2
    have hadj' : (nativePlaquetteGraph A).Adj ⟨u.1, hu⟩ ⟨x.1, hxA⟩ :=
      ⟨fun h => hadj.1 (Subtype.ext (congrArg (fun z : ↥A => z.1) h)), hadj.2⟩
    exact SimpleGraph.Walk.cons hadj' (ih hxA)

private def walkLift
    {A B : Finset (NativePlaquetteIndex L)} (hAB : A ⊆ B)
    {u v : ↥A} (w : (nativePlaquetteGraph A).Walk u v) :
    (nativePlaquetteGraph B).Walk ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ :=
  w.map ({ toFun := fun x => ⟨x.1, hAB x.2⟩, map_rel' := fun hadj =>
    ⟨fun h => hadj.1 (Subtype.ext (congrArg (fun z : ↥B => z.1) h)), hadj.2⟩ } :
    nativePlaquetteGraph A →g nativePlaquetteGraph B)

theorem replicaBlockComponent_eq_of_union_eq
    {Su Sv Su' Sv' R S : Finset (NativePlaquetteIndex L)}
    (hunion : Su ∪ Sv = Su' ∪ Sv') :
    replicaBlockComponent Su Sv R S = replicaBlockComponent Su' Sv' R S := by
  have hT : Su ∪ Sv ∪ R = Su' ∪ Sv' ∪ R := by rw [hunion]
  unfold replicaBlockComponent
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, s, hsS, hsT, hrT, ⟨w⟩⟩
    exact ⟨hT ▸ hr, s, hsS, hT ▸ hsT, hT ▸ hrT, ⟨walkLift (fun _ h => hT ▸ h) w⟩⟩
  · rintro ⟨hr, s, hsS, hsT, hrT, ⟨w⟩⟩
    exact ⟨hT.symm ▸ hr, s, hsS, hT.symm ▸ hsT, hT.symm ▸ hrT, ⟨walkLift (fun _ h => hT.symm ▸ h) w⟩⟩

theorem replicaSetPairConnected_iff_of_union_eq
    {Su Sv Su' Sv' PF PG : Finset (NativePlaquetteIndex L)}
    (hunion : Su ∪ Sv = Su' ∪ Sv') :
    replicaSetPairConnected Su Sv PF PG ↔ replicaSetPairConnected Su' Sv' PF PG := by
  have hT : Su ∪ Sv ∪ (PF ∪ PG) = Su' ∪ Sv' ∪ (PF ∪ PG) := by rw [hunion]
  unfold replicaSetPairConnected
  constructor
  · rintro ⟨p, hp, q, hq, hpT, hqT, ⟨w⟩⟩
    exact ⟨p, hp, q, hq, hT ▸ hpT, hT ▸ hqT, ⟨walkLift (fun _ h => hT ▸ h) w⟩⟩
  · rintro ⟨p, hp, q, hq, hpT, hqT, ⟨w⟩⟩
    exact ⟨p, hp, q, hq, hT.symm ▸ hpT, hT.symm ▸ hqT, ⟨walkLift (fun _ h => hT.symm ▸ h) w⟩⟩

end SetGraphCombinatorics

namespace CompactGroupWilsonModel

variable (M : CompactGroupWilsonModel)

/-- Covariance of any two bounded measurable observables under `M.gibbsProbability L β hβ`. -/
def funCovariance (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (F G : M.Links L → ℝ) : ℝ :=
  (∫ links : M.Links L, F links * G links ∂
    ((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) -
    (∫ links : M.Links L, F links ∂
      ((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) *
    (∫ links : M.Links L, G links ∂
      ((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))

theorem two_replica_funCovariance_identity (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (F G : M.Links L → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    {KF KG : ℝ} (hFB : ∀ u, |F u| ≤ KF) (hGB : ∀ u, |G u| ≤ KG) :
    2 * M.funCovariance L β hβ F G =
      ∫ x : M.Links L × M.Links L, (F x.1 - F x.2) * (G x.1 - G x.2) ∂
        (((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).prod
          ((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) := by
  let μ : Measure (M.Links L) :=
    ((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hf : Integrable F μ :=
    Integrable.of_bound hFm.aestronglyMeasurable KF (Filter.Eventually.of_forall hFB)
  have hg : Integrable G μ :=
    Integrable.of_bound hGm.aestronglyMeasurable KG (Filter.Eventually.of_forall hGB)
  have hfg : Integrable (fun x : M.Links L => F x * G x) μ :=
    hf.mul_bdd hGm.aestronglyMeasurable (Filter.Eventually.of_forall hGB)
  have h11 : Integrable (fun x : M.Links L × M.Links L => F x.1 * G x.1) (μ.prod μ) := hfg.comp_fst μ
  have h12 : Integrable (fun x : M.Links L × M.Links L => F x.1 * G x.2) (μ.prod μ) := hf.mul_prod hg
  have h21 : Integrable (fun x : M.Links L × M.Links L => F x.2 * G x.1) (μ.prod μ) := by
    simpa [mul_comm] using hg.mul_prod hf
  have h22 : Integrable (fun x : M.Links L × M.Links L => F x.2 * G x.2) (μ.prod μ) := hfg.comp_snd μ
  have h1 : (∫ x : M.Links L × M.Links L, F x.1 * G x.1 ∂μ.prod μ) =
      ∫ x : M.Links L, F x * G x ∂μ := by
    simpa [hμ.measure_univ] using integral_fun_fst (μ := μ) (ν := μ) (fun x => F x * G x)
  have h2 : (∫ x : M.Links L × M.Links L, F x.1 * G x.2 ∂μ.prod μ) =
      (∫ x : M.Links L, F x ∂μ) * (∫ x : M.Links L, G x ∂μ) := integral_prod_mul F G
  have h3 : (∫ x : M.Links L × M.Links L, F x.2 * G x.1 ∂μ.prod μ) =
      (∫ x : M.Links L, G x ∂μ) * (∫ x : M.Links L, F x ∂μ) := by
    simpa [mul_comm] using integral_prod_mul (μ := μ) (ν := μ) G F
  have h4 : (∫ x : M.Links L × M.Links L, F x.2 * G x.2 ∂μ.prod μ) =
      ∫ x : M.Links L, F x * G x ∂μ := by
    simpa [hμ.measure_univ] using integral_fun_snd (μ := μ) (ν := μ) (fun x => F x * G x)
  have hprod :
      (∫ x : M.Links L × M.Links L, (F x.1 - F x.2) * (G x.1 - G x.2) ∂μ.prod μ) =
        2 * ((∫ x : M.Links L, F x * G x ∂μ) -
          (∫ x : M.Links L, F x ∂μ) * (∫ x : M.Links L, G x ∂μ)) := by
    have hsub1 : (∫ x, (F x.1 * G x.1 - F x.1 * G x.2) - F x.2 * G x.1 ∂μ.prod μ) =
        (∫ x, F x.1 * G x.1 - F x.1 * G x.2 ∂μ.prod μ) -
          (∫ x, F x.2 * G x.1 ∂μ.prod μ) := by
      simpa only [Pi.sub_apply] using integral_sub (h11.sub h12) h21
    have hsub2 : (∫ x, F x.1 * G x.1 - F x.1 * G x.2 ∂μ.prod μ) =
        (∫ x, F x.1 * G x.1 ∂μ.prod μ) - (∫ x, F x.1 * G x.2 ∂μ.prod μ) := by
      simpa only [Pi.sub_apply] using integral_sub h11 h12
    calc
      (∫ x : M.Links L × M.Links L, (F x.1 - F x.2) * (G x.1 - G x.2) ∂μ.prod μ) =
          ∫ x : M.Links L × M.Links L,
            ((F x.1 * G x.1 - F x.1 * G x.2) - F x.2 * G x.1) + F x.2 * G x.2 ∂μ.prod μ := by
        congr 1; funext x; ring
      _ = (∫ x, (F x.1 * G x.1 - F x.1 * G x.2) - F x.2 * G x.1 ∂μ.prod μ) +
            (∫ x, F x.2 * G x.2 ∂μ.prod μ) := by
        simpa only [Pi.add_apply] using integral_add ((h11.sub h12).sub h21) h22
      _ = _ := by rw [hsub1, hsub2, h1, h2, h3, h4]; ring
  rw [hprod]
  rfl

def funReplicaMayerIntegrand {L : ℕ} (β : ℝ) (F G : M.Links L → ℝ)
    (Su Sv : Finset (NativePlaquetteIndex L)) (uv : M.Links L × M.Links L) : ℝ :=
  (F uv.1 - F uv.2) * (G uv.1 - G uv.2) *
    (∏ r ∈ Su, M.mayerActivity L β r uv.1) *
    (∏ r ∈ Sv, M.mayerActivity L β r uv.2)

theorem two_replica_fun_mayer_expansion (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (F G : M.Links L → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    {KF KG : ℝ} (hKF : 0 ≤ KF) (_hKG : 0 ≤ KG)
    (hFB : ∀ u, |F u| ≤ KF) (hGB : ∀ u, |G u| ≤ KG) :
    2 * (M.partition L β) ^ 2 * M.funCovariance L β hβ F G =
      ∑ Su ∈ (nativePlaquetteSet L).powerset,
        ∑ Sv ∈ (nativePlaquetteSet L).powerset,
          ∫ uv : M.Links L × M.Links L,
            M.funReplicaMayerIntegrand β F G Su Sv uv ∂M.replicaHaarPairMeasure := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  let P := (nativePlaquetteSet L).powerset
  have hW : Integrable (M.weight L β) μ := M.weight_integrable L β hβ
  have hterm (S : Finset (NativePlaquetteIndex L)) (mark : M.Links L → ℝ)
      (hmark : AEStronglyMeasurable mark μ) (C : ℝ) (hC : ∀ x, ‖mark x‖ ≤ C) :
      Integrable (fun links => (∏ r ∈ S, M.mayerActivity L β r links) * mark links) μ := by
    refine Integrable.of_bound
      ((M.mayerProductOnLinks_measurable β S).aestronglyMeasurable.mul hmark)
      ((Real.exp (|β| * 2) - 1) ^ S.card * C) (Filter.Eventually.of_forall fun links => ?_)
    have harg : 0 ≤ |β| * 2 := mul_nonneg (abs_nonneg β) (by norm_num)
    have hbase : 0 ≤ Real.exp (|β| * 2) - 1 := sub_nonneg.mpr (Real.one_le_exp harg)
    calc
      ‖(∏ r ∈ S, M.mayerActivity L β r links) * mark links‖ =
          ‖∏ r ∈ S, M.mayerActivity L β r links‖ * ‖mark links‖ := norm_mul _ _
      _ ≤ (Real.exp (|β| * 2) - 1) ^ S.card * ‖mark links‖ :=
        mul_le_mul_of_nonneg_right
          (by rw [Real.norm_eq_abs]; exact M.mayer_product_abs_le L β S links) (norm_nonneg _)
      _ ≤ (Real.exp (|β| * 2) - 1) ^ S.card * C :=
        mul_le_mul_of_nonneg_left (hC links) (pow_nonneg hbase _)
  have hFGB : ∀ x, ‖F x * G x‖ ≤ KF * KG := fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hFB x) (hGB x) (abs_nonneg _) hKF
  have hSFG (S : Finset (NativePlaquetteIndex L)) :=
    hterm S (fun x => F x * G x) (hFm.mul hGm).aestronglyMeasurable (KF * KG) hFGB
  have hSF (S : Finset (NativePlaquetteIndex L)) :=
    hterm S F hFm.aestronglyMeasurable KF hFB
  have hSG (S : Finset (NativePlaquetteIndex L)) :=
    hterm S G hGm.aestronglyMeasurable KG hGB
  have hS1 (S : Finset (NativePlaquetteIndex L)) :
      Integrable (fun x => ∏ r ∈ S, M.mayerActivity L β r x) μ := by
    simpa using hterm S (fun _ => (1 : ℝ)) measurable_const.aestronglyMeasurable 1 (by simp)
  have hpair (S T : Finset (NativePlaquetteIndex L)) :
      Integrable (fun uv : M.Links L × M.Links L => M.funReplicaMayerIntegrand β F G S T uv)
        (μ.prod μ) := by
    have hsum := (((hSFG S).mul_prod (hS1 T)).sub ((hSF S).mul_prod (hSG T))).sub
      ((hSG S).mul_prod (hSF T)) |>.add ((hS1 S).mul_prod (hSFG T))
    convert hsum using 1
    funext uv; dsimp [funReplicaMayerIntegrand]; ring
  have hsum_integral :
      (∫ uv : M.Links L × M.Links L,
        ∑ Su ∈ P, ∑ Sv ∈ P, M.funReplicaMayerIntegrand β F G Su Sv uv ∂μ.prod μ) =
        ∑ Su ∈ P, ∑ Sv ∈ P, ∫ uv, M.funReplicaMayerIntegrand β F G Su Sv uv ∂μ.prod μ := by
    rw [MeasureTheory.integral_finset_sum P]
    · refine Finset.sum_congr rfl fun Su _ =>
        MeasureTheory.integral_finset_sum P fun Sv _ => hpair Su Sv
    · exact fun Su _ => integrable_finset_sum P fun Sv _ => hpair Su Sv
  have hRHS :
      (∑ Su ∈ P, ∑ Sv ∈ P, ∫ uv, M.funReplicaMayerIntegrand β F G Su Sv uv ∂μ.prod μ) =
        ∫ uv : M.Links L × M.Links L,
          ((F uv.1 - F uv.2) * (G uv.1 - G uv.2)) * M.weight L β uv.1 * M.weight L β uv.2 ∂μ.prod μ := by
    rw [← hsum_integral]
    apply integral_congr_ae
    filter_upwards with uv
    calc
      (∑ Su ∈ P, ∑ Sv ∈ P, M.funReplicaMayerIntegrand β F G Su Sv uv) =
          ∑ Su ∈ P,
            (((F uv.1 - F uv.2) * (G uv.1 - G uv.2)) *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1)) *
              (∑ Sv ∈ P, ∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
        refine Finset.sum_congr rfl fun Su _ => ?_
        simp only [funReplicaMayerIntegrand]
        rw [← Finset.mul_sum]
      _ = (∑ Su ∈ P, ((F uv.1 - F uv.2) * (G uv.1 - G uv.2)) *
              ∏ r ∈ Su, M.mayerActivity L β r uv.1) *
            (∑ Sv ∈ P, ∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
        rw [Finset.sum_mul]
      _ = (((F uv.1 - F uv.2) * (G uv.1 - G uv.2)) *
            (∑ Su ∈ P, ∏ r ∈ Su, M.mayerActivity L β r uv.1)) *
            (∑ Sv ∈ P, ∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
        congr 1; rw [Finset.mul_sum]
      _ = ((F uv.1 - F uv.2) * (G uv.1 - G uv.2)) * M.weight L β uv.1 * M.weight L β uv.2 := by
        rw [M.weight_eq_mayer_subset_sum, M.weight_eq_mayer_subset_sum]
  have hWF : Integrable (fun x => M.weight L β x * F x) μ :=
    hW.mul_bdd hFm.aestronglyMeasurable (Filter.Eventually.of_forall hFB)
  have hWG : Integrable (fun x => M.weight L β x * G x) μ :=
    hW.mul_bdd hGm.aestronglyMeasurable (Filter.Eventually.of_forall hGB)
  have hWFG : Integrable (fun x => M.weight L β x * (F x * G x)) μ :=
    hW.mul_bdd (hFm.mul hGm).aestronglyMeasurable (Filter.Eventually.of_forall hFGB)
  have hI :
      (∫ uv : M.Links L × M.Links L,
        ((F uv.1 - F uv.2) * (G uv.1 - G uv.2)) * M.weight L β uv.1 * M.weight L β uv.2 ∂μ.prod μ) =
        2 * ((∫ x, M.weight L β x * (F x * G x) ∂μ) * (∫ x, M.weight L β x ∂μ) -
          (∫ x, M.weight L β x * F x ∂μ) * (∫ x, M.weight L β x * G x ∂μ)) := by
    have h₁ := hWFG.mul_prod hW
    have h₂ := hWF.mul_prod hWG
    have h₃ := hWG.mul_prod hWF
    have h₄ := hW.mul_prod hWFG
    have hsub1 :
        (∫ uv, (M.weight L β uv.1 * (F uv.1 * G uv.1)) * M.weight L β uv.2 -
            (M.weight L β uv.1 * F uv.1) * (M.weight L β uv.2 * G uv.2) -
            (M.weight L β uv.1 * G uv.1) * (M.weight L β uv.2 * F uv.2) ∂μ.prod μ) =
          (∫ uv, (M.weight L β uv.1 * (F uv.1 * G uv.1)) * M.weight L β uv.2 -
              (M.weight L β uv.1 * F uv.1) * (M.weight L β uv.2 * G uv.2) ∂μ.prod μ) -
            (∫ uv, (M.weight L β uv.1 * G uv.1) * (M.weight L β uv.2 * F uv.2) ∂μ.prod μ) := by
      simpa only [Pi.sub_apply] using integral_sub (h₁.sub h₂) h₃
    have hsub2 :
        (∫ uv, (M.weight L β uv.1 * (F uv.1 * G uv.1)) * M.weight L β uv.2 -
            (M.weight L β uv.1 * F uv.1) * (M.weight L β uv.2 * G uv.2) ∂μ.prod μ) =
          (∫ uv, (M.weight L β uv.1 * (F uv.1 * G uv.1)) * M.weight L β uv.2 ∂μ.prod μ) -
            (∫ uv, (M.weight L β uv.1 * F uv.1) * (M.weight L β uv.2 * G uv.2) ∂μ.prod μ) := by
      simpa only [Pi.sub_apply] using integral_sub h₁ h₂
    calc
      _ = ∫ uv,
          (((M.weight L β uv.1 * (F uv.1 * G uv.1)) * M.weight L β uv.2 -
            (M.weight L β uv.1 * F uv.1) * (M.weight L β uv.2 * G uv.2)) -
            (M.weight L β uv.1 * G uv.1) * (M.weight L β uv.2 * F uv.2)) +
            M.weight L β uv.1 * (M.weight L β uv.2 * (F uv.2 * G uv.2)) ∂μ.prod μ := by
        congr 1; funext uv; ring
      _ = (∫ uv, (M.weight L β uv.1 * (F uv.1 * G uv.1)) * M.weight L β uv.2 -
              (M.weight L β uv.1 * F uv.1) * (M.weight L β uv.2 * G uv.2) -
              (M.weight L β uv.1 * G uv.1) * (M.weight L β uv.2 * F uv.2) ∂μ.prod μ) +
            (∫ uv, M.weight L β uv.1 * (M.weight L β uv.2 * (F uv.2 * G uv.2)) ∂μ.prod μ) := by
        simpa only [Pi.add_apply] using integral_add ((h₁.sub h₂).sub h₃) h₄
      _ = _ := by
        rw [hsub1, hsub2,
          MeasureTheory.integral_prod_mul (f := fun x => M.weight L β x * (F x * G x))
            (g := fun y => M.weight L β y),
          MeasureTheory.integral_prod_mul (f := fun x => M.weight L β x * F x)
            (g := fun y => M.weight L β y * G y),
          MeasureTheory.integral_prod_mul (f := fun x => M.weight L β x * G x)
            (g := fun y => M.weight L β y * F y),
          MeasureTheory.integral_prod_mul (f := fun x => M.weight L β x)
            (g := fun y => M.weight L β y * (F y * G y))]
        ring
  have hZ : M.partition L β ≠ 0 := (M.partition_pos L β hβ).ne'
  have hZdef : M.partition L β = ∫ x, M.weight L β x ∂μ := rfl
  have hcov :
      2 * (M.partition L β) ^ 2 * M.funCovariance L β hβ F G =
        2 * ((∫ x, M.weight L β x * (F x * G x) ∂μ) * (∫ x, M.weight L β x ∂μ) -
          (∫ x, M.weight L β x * F x ∂μ) * (∫ x, M.weight L β x * G x ∂μ)) := by
    unfold funCovariance
    rw [M.gibbs_expectation_eq_ratio L β hβ (fun links => F links * G links),
      M.gibbs_expectation_eq_ratio L β hβ F,
      M.gibbs_expectation_eq_ratio L β hβ G]
    unfold normalizedExpectation
    rw [← hZdef]
    field_simp [hZ]
    rfl
  exact hcov.trans (hI.symm.trans hRHS.symm)

theorem two_replica_fun_disconnected_sum_eq_zero (L : ℕ) [NeZero L] (β : ℝ)
    (F G : M.Links L → ℝ)
    (PF PG : Finset (NativePlaquetteIndex L))
    (hFsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PF, u z.1 z.2 = v z.1 z.2) → F u = F v)
    (hGsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PG, u z.1 z.2 = v z.1 z.2) → G u = G v) :
    ∑ x ∈ ((nativePlaquetteSet L).powerset ×ˢ (nativePlaquetteSet L).powerset).filter
          (fun x => ¬ replicaSetPairConnected x.1 x.2 PF PG),
      ∫ uv : M.Links L × M.Links L,
        M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure = 0 := by
  let P := (nativePlaquetteSet L).powerset
  let D := (P ×ˢ P).filter (fun x => ¬ replicaSetPairConnected x.1 x.2 PF PG)
  let R := PF ∪ PG
  let swapPair : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) →
      Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) :=
    fun x => nativeReplicaComponentSwap x.1 x.2 (replicaBlockComponent x.1 x.2 R PF)
  let W : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) → ℝ :=
    fun x => ∫ uv : M.Links L × M.Links L,
      M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure
  have hmem : ∀ x ∈ D, swapPair x ∈ D := fun x hx => by
    have hx' := Finset.mem_filter.mp hx
    have hSu : x.1 ⊆ nativePlaquetteSet L := Finset.mem_powerset.mp (Finset.mem_product.mp hx'.1).1
    have hSv : x.2 ⊆ nativePlaquetteSet L := Finset.mem_powerset.mp (Finset.mem_product.mp hx'.1).2
    have hunion : x.1 ∪ x.2 ⊆ nativePlaquetteSet L := Finset.union_subset hSu hSv
    have hsub1 : (swapPair x).1 ⊆ x.1 ∪ x.2 := fun r hr => by
      simp [swapPair, nativeReplicaComponentSwap] at hr ⊢; tauto
    have hsub2 : (swapPair x).2 ⊆ x.1 ∪ x.2 := fun r hr => by
      simp [swapPair, nativeReplicaComponentSwap] at hr ⊢; tauto
    have hunion_eq : (swapPair x).1 ∪ (swapPair x).2 = x.1 ∪ x.2 :=
      nativeReplicaComponentSwap_union x.1 x.2 _
    have hdisc' : ¬ replicaSetPairConnected (swapPair x).1 (swapPair x).2 PF PG :=
      (not_congr (replicaSetPairConnected_iff_of_union_eq hunion_eq)).mpr hx'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (hsub1.trans hunion), Finset.mem_powerset.mpr (hsub2.trans hunion)⟩,
      hdisc'⟩
  have hinv : ∀ x ∈ D, swapPair (swapPair x) = x := fun x _ => by
    have hC := replicaBlockComponent_eq_of_union_eq (R := R) (S := PF)
      (nativeReplicaComponentSwap_union x.1 x.2 (replicaBlockComponent x.1 x.2 R PF)).symm
    dsimp [swapPair]
    rw [← hC]
    exact nativeReplicaComponentSwap_involutive x.1 x.2 (replicaBlockComponent x.1 x.2 R PF)
  have hneg : ∀ x ∈ D, W (swapPair x) = -W x := fun x hx => by
    let C := replicaBlockComponent x.1 x.2 R PF
    let sw := M.linksSwapEquiv (nativeReplicaLinkSupport C)
    have hdisc : ¬ replicaSetPairConnected x.1 x.2 PF PG := (Finset.mem_filter.mp hx).2
    have hMP : MeasurePreserving sw M.replicaHaarPairMeasure M.replicaHaarPairMeasure :=
      M.linksSwap_measurePreserving (nativeReplicaLinkSupport C)
    have hCcomp : ∀ r ∈ x.1 ∪ x.2 ∪ R, r ∉ C →
        Disjoint (nativePlaquetteSupport r) (nativeReplicaLinkSupport C) :=
      fun r hr hrC => replicaBlockComponent_support_disjoint_of_not_mem x.1 x.2 R PF hr hrC
    have hSu : x.1 ⊆ x.1 ∪ x.2 ∪ R := fun _ hr => Finset.mem_union_left _ (Finset.mem_union_left _ hr)
    have hSv : x.2 ⊆ x.1 ∪ x.2 ∪ R := fun _ hr => Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    have hPFsubC : PF ⊆ C := replicaBlockComponent_subset_self Finset.subset_union_left
    have hPGdisj : ∀ q ∈ PG, Disjoint (nativePlaquetteSupport q) (nativeReplicaLinkSupport C) :=
      replicaBlockComponent_disjoint_PG_of_not_connected x.1 x.2 PF PG hdisc
    have hint :
        (∫ uv : M.Links L × M.Links L,
          M.funReplicaMayerIntegrand β F G (swapPair x).1 (swapPair x).2 uv ∂M.replicaHaarPairMeasure) =
        ∫ uv : M.Links L × M.Links L,
          -M.funReplicaMayerIntegrand β F G x.1 x.2 (sw uv) ∂M.replicaHaarPairMeasure := by
      apply integral_congr_ae
      filter_upwards with uv
      have hprod := M.replica_mayer_product_swap β x.1 x.2 C (x.1 ∪ x.2 ∪ R) hSu hSv hCcomp (sw uv)
      have hsw_inv : M.linksSwap (nativeReplicaLinkSupport C) (sw uv) = uv :=
        M.linksSwap_involutive (nativeReplicaLinkSupport C) uv
      change (∏ r ∈ (nativeReplicaComponentSwap x.1 x.2 C).1,
            M.mayerActivity L β r (M.linksSwap (nativeReplicaLinkSupport C) (sw uv)).1) *
          (∏ r ∈ (nativeReplicaComponentSwap x.1 x.2 C).2,
            M.mayerActivity L β r (M.linksSwap (nativeReplicaLinkSupport C) (sw uv)).2) = _ at hprod
      rw [hsw_inv] at hprod
      have hF1 : F (sw uv).1 = F uv.2 := by
        apply hFsupp
        intro z hz
        obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz
        have hm : z ∈ nativeReplicaLinkSupport C := Finset.mem_biUnion.mpr ⟨p, hPFsubC hp, hzp⟩
        simp [sw, linksSwapEquiv, linksSwap, hm]
      have hF2 : F (sw uv).2 = F uv.1 := by
        apply hFsupp
        intro z hz
        obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz
        have hm : z ∈ nativeReplicaLinkSupport C := Finset.mem_biUnion.mpr ⟨p, hPFsubC hp, hzp⟩
        simp [sw, linksSwapEquiv, linksSwap, hm]
      have hG1 : G (sw uv).1 = G uv.1 := by
        apply hGsupp
        intro z hz
        obtain ⟨q, hq, hzq⟩ := Finset.mem_biUnion.mp hz
        have hnot : z ∉ nativeReplicaLinkSupport C := fun hm =>
          Finset.disjoint_left.mp (hPGdisj q hq) hzq hm
        simp [sw, linksSwapEquiv, linksSwap, hnot]
      have hG2 : G (sw uv).2 = G uv.2 := by
        apply hGsupp
        intro z hz
        obtain ⟨q, hq, hzq⟩ := Finset.mem_biUnion.mp hz
        have hnot : z ∉ nativeReplicaLinkSupport C := fun hm =>
          Finset.disjoint_left.mp (hPGdisj q hq) hzq hm
        simp [sw, linksSwapEquiv, linksSwap, hnot]
      have hFdiff : F uv.1 - F uv.2 = -(F (sw uv).1 - F (sw uv).2) := by
        rw [hF1, hF2]; ring
      have hGdiff : G uv.1 - G uv.2 = G (sw uv).1 - G (sw uv).2 := by
        rw [hG1, hG2]
      dsimp [funReplicaMayerIntegrand, swapPair, C]
      calc
        _ = ((∏ r ∈ (nativeReplicaComponentSwap x.1 x.2 C).1, M.mayerActivity L β r uv.1) *
              (∏ r ∈ (nativeReplicaComponentSwap x.1 x.2 C).2, M.mayerActivity L β r uv.2)) *
              ((F uv.1 - F uv.2) * (G uv.1 - G uv.2)) := by ring
        _ = _ := by
          rw [hprod, hFdiff, hGdiff]
          simp only [sw, linksSwapEquiv]
          ring
    dsimp [W]
    rw [hint, integral_neg]
    exact congrArg Neg.neg
      (hMP.integral_comp' (fun uv : M.Links L × M.Links L => M.funReplicaMayerIntegrand β F G x.1 x.2 uv))
  have hsum : ∀ x ∈ D, W x + W (swapPair x) = 0 := fun x hx => by rw [hneg x hx]; ring
  have hne : ∀ x ∈ D, W x ≠ 0 → swapPair x ≠ x := fun x hx hWx heq => by
    have hz := hsum x hx; rw [heq] at hz; exact hWx (by linarith)
  exact Finset.sum_involution (fun x _ => swapPair x) hsum hne hmem hinv

theorem two_replica_fun_connected_mayer_expansion (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (F G : M.Links L → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    {KF KG : ℝ} (hKF : 0 ≤ KF) (hKG : 0 ≤ KG)
    (hFB : ∀ u, |F u| ≤ KF) (hGB : ∀ u, |G u| ≤ KG)
    (PF PG : Finset (NativePlaquetteIndex L))
    (hFsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PF, u z.1 z.2 = v z.1 z.2) → F u = F v)
    (hGsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PG, u z.1 z.2 = v z.1 z.2) → G u = G v) :
    2 * (M.partition L β) ^ 2 * M.funCovariance L β hβ F G =
      ∑ x ∈ ((nativePlaquetteSet L).powerset ×ˢ (nativePlaquetteSet L).powerset).filter
          (fun x => replicaSetPairConnected x.1 x.2 PF PG),
        ∫ uv : M.Links L × M.Links L,
          M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure := by
  let P := (nativePlaquetteSet L).powerset
  let W : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) → ℝ :=
    fun x => ∫ uv, M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure
  have hsplit := Finset.sum_filter_add_sum_filter_not (P ×ˢ P)
    (fun x => replicaSetPairConnected x.1 x.2 PF PG) W
  have hExp := M.two_replica_fun_mayer_expansion L β hβ F G hFm hGm hKF hKG hFB hGB
  have hDisc := M.two_replica_fun_disconnected_sum_eq_zero L β F G PF PG hFsupp hGsupp
  rw [hExp, ← Finset.sum_product' P P, ← hsplit, hDisc, add_zero]

/-! ### Block factorized marked-component numerator & fiber bounds -/

def funMarkedTermFactorizes {L : ℕ} [NeZero L] (β : ℝ)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (m1 m2 : M.Links L → ℝ)
    (hm1Meas : Measurable m1) (hm2Meas : Measurable m2)
    {K1 K2 : ℝ} (hm1B : ∀ u, |m1 u| ≤ K1) (hm2B : ∀ u, |m2 u| ≤ K2)
    (hm1Supp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C, u z.1 z.2 = v z.1 z.2) → m1 u = m1 v)
    (hm2Supp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C, u z.1 z.2 = v z.1 z.2) → m2 u = m2 v)
    (hOutDisj : Disjoint (nativeReplicaLinkSupport C)
      (nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C)))) :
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
  let A := nativeReplicaLinkSupport C
  let B := nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hPart (S : Finset (NativePlaquetteIndex L)) (links : M.Links L) :
      (∏ r ∈ S ∩ C, M.mayerActivity L β r links) * (∏ r ∈ S \ C, M.mayerActivity L β r links) =
        ∏ r ∈ S, M.mayerActivity L β r links := by
    have hdis : Disjoint (S ∩ C) (S \ C) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [← Finset.prod_union hdis]
    congr 1; ext r; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hSubA : ∀ S : Finset (NativePlaquetteIndex L),
      (S ∩ C).biUnion nativePlaquetteSupport ⊆ A := fun S z hz => by
    obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hr).2, hzr⟩
  have hLoc1 : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) →
      M.markedLocalFactor β m1 C Su u = M.markedLocalFactor β m1 C Su v := fun u v huv => by
    dsimp [markedLocalFactor]
    rw [hm1Supp u v huv, M.mayer_product_congr_of_agree_on_support β (Su ∩ C) u v
      fun x ν hxm => huv (x, ν) (hSubA Su hxm)]
  have hLoc2 : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) →
      M.markedLocalFactor β m2 C Sv u = M.markedLocalFactor β m2 C Sv v := fun u v huv => by
    dsimp [markedLocalFactor]
    rw [hm2Supp u v huv, M.mayer_product_congr_of_agree_on_support β (Sv ∩ C) u v
      fun x ν hxm => huv (x, ν) (hSubA Sv hxm)]
  have hOut1 : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) →
      M.markedOutsideFactor β C Su u = M.markedOutsideFactor β C Su v := fun u v huv =>
    M.mayer_product_congr_of_agree_on_support β (Su \ C) u v fun x ν hxm =>
      huv (x, ν) (by
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hxm
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ hr, hzr⟩)
  have hOut2 : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) →
      M.markedOutsideFactor β C Sv u = M.markedOutsideFactor β C Sv v := fun u v huv =>
    M.mayer_product_congr_of_agree_on_support β (Sv \ C) u v fun x ν hxm =>
      huv (x, ν) (by
        obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hxm
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hzr⟩)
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
  have hIntO1 := M.mayerProductOnLinks_integrable β (Su \ C)
  have hIntO2 := M.mayerProductOnLinks_integrable β (Sv \ C)
  have hFactor := M.replica_pair_local_outside_integral_factorizes A B hOutDisj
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
      congr 1; funext uv; dsimp [markedLocalFactor, markedOutsideFactor]
      rw [← hPart Su uv.1, ← hPart Sv uv.2]; ring
    _ = _ := hFactor

def funFactorizedSignedNumerator {L : ℕ} [NeZero L] (β : ℝ)
    (F G : M.Links L → ℝ) (Su Sv C : Finset (NativePlaquetteIndex L)) : ℝ :=
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  let FG := fun u : M.Links L => F u * G u
  let one := fun _ : M.Links L => (1 : ℝ)
  ((∫ x, M.markedLocalFactor β FG C Su x ∂μ) * (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β one C Sv x ∂μ) * (∫ x, M.markedOutsideFactor β C Sv x ∂μ) -
    (∫ x, M.markedLocalFactor β F C Su x ∂μ) * (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β G C Sv x ∂μ) * (∫ x, M.markedOutsideFactor β C Sv x ∂μ)) -
    (∫ x, M.markedLocalFactor β G C Su x ∂μ) * (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β F C Sv x ∂μ) * (∫ x, M.markedOutsideFactor β C Sv x ∂μ) +
    (∫ x, M.markedLocalFactor β one C Su x ∂μ) * (∫ x, M.markedOutsideFactor β C Su x ∂μ) *
      (∫ x, M.markedLocalFactor β FG C Sv x ∂μ) * (∫ x, M.markedOutsideFactor β C Sv x ∂μ)

theorem fun_connected_integral_eq_factorized {L : ℕ} [NeZero L] (β : ℝ)
    (F G : M.Links L → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    {KF KG : ℝ} (hKF : 0 ≤ KF)
    (hFB : ∀ u, |F u| ≤ KF) (hGB : ∀ u, |G u| ≤ KG)
    (PF PG Su Sv : Finset (NativePlaquetteIndex L))
    (hFsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PF, u z.1 z.2 = v z.1 z.2) → F u = F v)
    (hGsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PG, u z.1 z.2 = v z.1 z.2) → G u = G v) :
    let C := replicaBlockComponent Su Sv (PF ∪ PG) (PF ∪ PG)
    (∫ uv : M.Links L × M.Links L,
      M.funReplicaMayerIntegrand β F G Su Sv uv ∂M.replicaHaarPairMeasure) =
      M.funFactorizedSignedNumerator β F G Su Sv C := by
  dsimp only
  let R := PF ∪ PG
  let C := replicaBlockComponent Su Sv R R
  have hRC : R ⊆ C := replicaBlockComponent_subset_self Finset.Subset.rfl
  have hFC : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C, u z.1 z.2 = v z.1 z.2) → F u = F v :=
    fun u v huv => hFsupp u v fun z hz => huv z (by
      obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨p, hRC (Finset.mem_union_left _ hp), hzp⟩)
  have hGC : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C, u z.1 z.2 = v z.1 z.2) → G u = G v :=
    fun u v huv => hGsupp u v fun z hz => huv z (by
      obtain ⟨q, hq, hzq⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨q, hRC (Finset.mem_union_right _ hq), hzq⟩)
  have hFGC : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport C, u z.1 z.2 = v z.1 z.2) →
      F u * G u = F v * G v := fun u v huv => by rw [hFC u v huv, hGC u v huv]
  have hFGB : ∀ u, |F u * G u| ≤ KF * KG := fun u => by
    rw [abs_mul]; exact mul_le_mul (hFB u) (hGB u) (abs_nonneg _) hKF
  have hOneB : ∀ _u : M.Links L, |(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have hOutDisj : Disjoint (nativeReplicaLinkSupport C)
      (nativeReplicaLinkSupport ((Su \ C) ∪ (Sv \ C))) := by
    rw [Finset.disjoint_right]
    intro e heOut
    obtain ⟨r, hrOut, her⟩ := Finset.mem_biUnion.mp heOut
    have hrT : r ∈ Su ∪ Sv ∪ R := by
      rcases Finset.mem_union.mp hrOut with hr1 | hr2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp hr1).1)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hr2).1)
    have hrNotC : r ∉ C := by
      rcases Finset.mem_union.mp hrOut with hr1 | hr2
      · exact (Finset.mem_sdiff.mp hr1).2
      · exact (Finset.mem_sdiff.mp hr2).2
    have hdis := replicaBlockComponent_support_disjoint_of_not_mem Su Sv R R hrT hrNotC
    exact Finset.disjoint_left.mp hdis her
  have h1 := M.markedTerm_integrable β (fun u => F u * G u) (fun _ => 1)
    (hFm.mul hGm) measurable_const hFGB hOneB Su Sv
  have h2 := M.markedTerm_integrable β F G hFm hGm hFB hGB Su Sv
  have h3 := M.markedTerm_integrable β G F hGm hFm hGB hFB Su Sv
  have h4 := M.markedTerm_integrable β (fun _ => 1) (fun u => F u * G u)
    measurable_const (hFm.mul hGm) hOneB hFGB Su Sv
  have hInt :
      (∫ uv : M.Links L × M.Links L, M.funReplicaMayerIntegrand β F G Su Sv uv ∂M.replicaHaarPairMeasure) =
        ((∫ uv, (F uv.1 * G uv.1) * 1 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) -
          (∫ uv, F uv.1 * G uv.2 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure)) -
          (∫ uv, G uv.1 * F uv.2 *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) +
          (∫ uv, 1 * (F uv.2 * G uv.2) *
            (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)
            ∂M.replicaHaarPairMeasure) := by
    have hsplit : (fun uv : M.Links L × M.Links L => M.funReplicaMayerIntegrand β F G Su Sv uv) =
        fun uv =>
          (((F uv.1 * G uv.1) * 1 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2) -
            F uv.1 * G uv.2 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)) -
            G uv.1 * F uv.2 *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2)) +
            1 * (F uv.2 * G uv.2) *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
      funext uv; dsimp [funReplicaMayerIntegrand]; ring
    rw [hsplit]
    have hs12 := integral_sub h1 h2
    have hs123 := integral_sub (h1.sub h2) h3
    have hs1234 := integral_add ((h1.sub h2).sub h3) h4
    simp only [Pi.sub_apply] at hs12 hs123 hs1234
    rw [hs1234, hs123, hs12]
  have hf1 := M.funMarkedTermFactorizes β Su Sv C (fun u => F u * G u) (fun _ => 1)
    (hFm.mul hGm) measurable_const hFGB hOneB hFGC (fun _ _ _ => rfl) hOutDisj
  have hf2 := M.funMarkedTermFactorizes β Su Sv C F G hFm hGm hFB hGB hFC hGC hOutDisj
  have hf3 := M.funMarkedTermFactorizes β Su Sv C G F hGm hFm hGB hFB hGC hFC hOutDisj
  have hf4 := M.funMarkedTermFactorizes β Su Sv C (fun _ => 1) (fun u => F u * G u)
    measurable_const (hFm.mul hGm) hOneB hFGB (fun _ _ _ => rfl) hFGC hOutDisj
  rw [hInt, hf1, hf2, hf3, hf4]
  rfl

theorem funFactorized_safe_double_sum {L : ℕ} [NeZero L] (β : ℝ)
    (F G : M.Links L → ℝ) (A B C : Finset (NativePlaquetteIndex L))
    (hA : A ⊆ C) (hB : B ⊆ C) :
    (∑ E ∈ (nativeReplicaSafeComplement C).powerset,
      ∑ F' ∈ (nativeReplicaSafeComplement C).powerset,
        M.funFactorizedSignedNumerator β F G (A ∪ E) (B ∪ F') C) =
      (∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
          ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 *
        M.funFactorizedSignedNumerator β F G A B C := by
  let P := (nativeReplicaSafeComplement C).powerset
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hdisjC : ∀ E ∈ P, Disjoint E C := fun E hE => by
    rw [Finset.disjoint_left]; intro r hrE hrC
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hE hrE)).2 (Finset.mem_union_left _ hrC)
  have hAinter : ∀ E ∈ P, (A ∪ E) ∩ C = A := fun E hE => by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisjC E hE), Finset.union_empty]
  have hBinter : ∀ F' ∈ P, (B ∪ F') ∩ C = B := fun F' hF' => by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisjC F' hF'), Finset.union_empty]
  have hAoutside : ∀ E ∈ P, (A ∪ E) \ C = E := fun E hE => by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hA,
      Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint.mpr (hdisjC E hE)]
  have hBoutside : ∀ F' ∈ P, (B ∪ F') \ C = F' := fun F' hF' => by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hB,
      Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint.mpr (hdisjC F' hF')]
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
  have hpoint (E F' : Finset (NativePlaquetteIndex L)) (hE : E ∈ P) (hF' : F' ∈ P) :
      M.funFactorizedSignedNumerator β F G (A ∪ E) (B ∪ F') C =
        (o E * o F') * M.funFactorizedSignedNumerator β F G A B C := by
    have hEself : E \ C = E := Finset.sdiff_eq_self_iff_disjoint.mpr (hdisjC E hE)
    have hFself : F' \ C = F' := Finset.sdiff_eq_self_iff_disjoint.mpr (hdisjC F' hF')
    have hAE : ∀ m, M.markedLocalFactor β m C (A ∪ E) = M.markedLocalFactor β m C A := fun m => by
      funext x; simp [markedLocalFactor, hAinter E hE, hAself]
    have hBF : ∀ m, M.markedLocalFactor β m C (B ∪ F') = M.markedLocalFactor β m C B := fun m => by
      funext x; simp [markedLocalFactor, hBinter F' hF', hBself]
    have hOA : M.markedOutsideFactor β C (A ∪ E) = M.markedOutsideFactor β C E := by
      funext x; simp [markedOutsideFactor, hAoutside E hE, hEself]
    have hOB : M.markedOutsideFactor β C (B ∪ F') = M.markedOutsideFactor β C F' := by
      funext x; simp [markedOutsideFactor, hBoutside F' hF', hFself]
    have hOA0 : M.markedOutsideFactor β C A = M.markedOutsideFactor β C ∅ := by
      funext x; simp [markedOutsideFactor, hAsdiff]
    have hOB0 : M.markedOutsideFactor β C B = M.markedOutsideFactor β C ∅ := by
      funext x; simp [markedOutsideFactor, hBsdiff]
    dsimp only [funFactorizedSignedNumerator]
    simp only [hAE, hBF]
    change _ = (o E * o F') * _
    rw [show (∫ x, M.markedOutsideFactor β C (A ∪ E) x ∂μ) = o E by rw [hOA],
      show (∫ x, M.markedOutsideFactor β C (B ∪ F') x ∂μ) = o F' by rw [hOB],
      show (∫ x, M.markedOutsideFactor β C A x ∂μ) = 1 by rw [hOA0]; exact hoEmpty,
      show (∫ x, M.markedOutsideFactor β C B x ∂μ) = 1 by rw [hOB0]; exact hoEmpty]
    ring
  calc
    (∑ E ∈ P, ∑ F' ∈ P, M.funFactorizedSignedNumerator β F G (A ∪ E) (B ∪ F') C) =
        ∑ E ∈ P, ∑ F' ∈ P, (o E * o F') * M.funFactorizedSignedNumerator β F G A B C := by
      refine Finset.sum_congr rfl fun E hE => Finset.sum_congr rfl fun F' hF' => hpoint E F' hE hF'
    _ = (∑ E ∈ P, ∑ F' ∈ P, o E * o F') * M.funFactorizedSignedNumerator β F G A B C := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => (Finset.sum_mul _ _ _).symm
    _ = ((∑ E ∈ P, o E) * (∑ F' ∈ P, o F')) * M.funFactorizedSignedNumerator β F G A B C := by
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => (Finset.mul_sum _ _ _).symm
    _ = R ^ 2 * M.funFactorizedSignedNumerator β F G A B C := by
      rw [ho, sq]

theorem funFactorizedSignedNumerator_eq_local_integral {L : ℕ} [NeZero L] (β : ℝ)
    (F G : M.Links L → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    {KF KG : ℝ} (hKF : 0 ≤ KF)
    (hFB : ∀ u, |F u| ≤ KF) (hGB : ∀ u, |G u| ≤ KG)
    (A B C : Finset (NativePlaquetteIndex L)) (hA : A ⊆ C) (hB : B ⊆ C) :
    M.funFactorizedSignedNumerator β F G A B C =
      ∫ uv : M.Links L × M.Links L, M.funReplicaMayerIntegrand β F G A B uv ∂M.replicaHaarPairMeasure := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hFGB : ∀ u, |F u * G u| ≤ KF * KG := fun u => by
    rw [abs_mul]; exact mul_le_mul (hFB u) (hGB u) (abs_nonneg _) hKF
  have hOneB : ∀ _u : M.Links L, |(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have hsplit_term : ∀ (m1 m2 : M.Links L → ℝ) (hm1m : Measurable m1) (hm2m : Measurable m2)
      {K1 K2 : ℝ} (hm1b : ∀ u, |m1 u| ≤ K1) (hm2b : ∀ u, |m2 u| ≤ K2),
      (∫ uv : M.Links L × M.Links L, m1 uv.1 * m2 uv.2 *
          (∏ r ∈ A, M.mayerActivity L β r uv.1) *
          (∏ r ∈ B, M.mayerActivity L β r uv.2) ∂M.replicaHaarPairMeasure) =
        (∫ x, M.markedLocalFactor β m1 C A x ∂μ) * (∫ x, M.markedOutsideFactor β C A x ∂μ) *
        (∫ x, M.markedLocalFactor β m2 C B x ∂μ) * (∫ x, M.markedOutsideFactor β C B x ∂μ) := by
    intro m1 m2 hm1m hm2m K1 K2 hm1b hm2b
    have hAsdiff : A \ C = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hA
    have hBsdiff : B \ C = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hB
    have hAself : A ∩ C = A := Finset.inter_eq_left.mpr hA
    have hBself : B ∩ C = B := Finset.inter_eq_left.mpr hB
    have hoEmpty : (∫ _ : M.Links L, (1 : ℝ) ∂μ) = 1 := by
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hOA : (∫ x, M.markedOutsideFactor β C A x ∂μ) = 1 := by
      simp [markedOutsideFactor, hAsdiff, hoEmpty]
    have hOB : (∫ x, M.markedOutsideFactor β C B x ∂μ) = 1 := by
      simp [markedOutsideFactor, hBsdiff, hoEmpty]
    rw [hOA, hOB, mul_one, mul_one]
    have hloc1 : M.markedLocalFactor β m1 C A = fun x => m1 x * ∏ r ∈ A, M.mayerActivity L β r x := by
      funext x; simp [markedLocalFactor, hAself]
    have hloc2 : M.markedLocalFactor β m2 C B = fun x => m2 x * ∏ r ∈ B, M.mayerActivity L β r x := by
      funext x; simp [markedLocalFactor, hBself]
    rw [hloc1, hloc2]
    have hconv : (fun uv : M.Links L × M.Links L => m1 uv.1 * m2 uv.2 *
          (∏ r ∈ A, M.mayerActivity L β r uv.1) *
          (∏ r ∈ B, M.mayerActivity L β r uv.2)) =
        fun uv => (m1 uv.1 * ∏ r ∈ A, M.mayerActivity L β r uv.1) *
          (m2 uv.2 * ∏ r ∈ B, M.mayerActivity L β r uv.2) := by
      funext uv; ring
    rw [hconv]
    exact MeasureTheory.integral_prod_mul
      (f := fun u => m1 u * ∏ r ∈ A, M.mayerActivity L β r u)
      (g := fun v => m2 v * ∏ r ∈ B, M.mayerActivity L β r v)
  have ht1 := hsplit_term (fun u => F u * G u) (fun _ => 1) (hFm.mul hGm) measurable_const hFGB hOneB
  have ht2 := hsplit_term F G hFm hGm hFB hGB
  have ht3 := hsplit_term G F hGm hFm hGB hFB
  have ht4 := hsplit_term (fun _ => 1) (fun u => F u * G u) measurable_const (hFm.mul hGm) hOneB hFGB
  have h1 := M.markedTerm_integrable β (fun u => F u * G u) (fun _ => 1)
    (hFm.mul hGm) measurable_const hFGB hOneB A B
  have h2 := M.markedTerm_integrable β F G hFm hGm hFB hGB A B
  have h3 := M.markedTerm_integrable β G F hGm hFm hGB hFB A B
  have h4 := M.markedTerm_integrable β (fun _ => 1) (fun u => F u * G u)
    measurable_const (hFm.mul hGm) hOneB hFGB A B
  dsimp only [funFactorizedSignedNumerator]
  rw [← ht1, ← ht2, ← ht3, ← ht4]
  have hs12 := integral_sub h1 h2
  have hs123 := integral_sub (h1.sub h2) h3
  have hs1234 := integral_add ((h1.sub h2).sub h3) h4
  simp only [Pi.sub_apply] at hs12 hs123 hs1234
  rw [← hs12, ← hs123, ← hs1234]
  congr 1; funext uv; dsimp [funReplicaMayerIntegrand]; ring

/-! ### Finite-support fiber decomposition and geometric clustering theorem -/

private def setConnectedClusters {L : ℕ} [NeZero L]
    (PF PG : Finset (NativePlaquetteIndex L)) : Finset (NativeConnectedReplicaCluster L) :=
  ((nativePlaquetteSet L).powerset ×ˢ (nativePlaquetteSet L).powerset).filter
    (fun x => replicaSetPairConnected x.1 x.2 PF PG)

private def setComponentFiber {L : ℕ} [NeZero L]
    (PF PG C : Finset (NativePlaquetteIndex L)) : Finset (NativeConnectedReplicaCluster L) :=
  (setConnectedClusters PF PG).filter
    (fun x => replicaBlockComponent x.1 x.2 (PF ∪ PG) (PF ∪ PG) = C)

private def setLocalAllocations {L : ℕ} [NeZero L]
    (PF PG C : Finset (NativePlaquetteIndex L)) : Finset (NativeConnectedReplicaCluster L) :=
  (C.powerset ×ˢ C.powerset).filter
    (fun x => C ⊆ nativePlaquetteSet L ∧
      replicaSetPairConnected x.1 x.2 PF PG ∧
      replicaBlockComponent x.1 x.2 (PF ∪ PG) (PF ∪ PG) = C)

private theorem setComponentFiber_reassemble_mem {L : ℕ} [NeZero L]
    {PF PG C A B Eu Ev : Finset (NativePlaquetteIndex L)}
    (hAB : (A, B) ∈ setLocalAllocations PF PG C)
    (hEu : Eu ∈ (nativeReplicaSafeComplement C).powerset)
    (hEv : Ev ∈ (nativeReplicaSafeComplement C).powerset) :
    (A ∪ Eu, B ∪ Ev) ∈ setComponentFiber PF PG C := by
  let R := PF ∪ PG
  have hAB' := Finset.mem_filter.mp hAB
  have hA : A ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp hAB'.1).1
  have hB : B ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp hAB'.1).2
  have hCsub : C ⊆ nativePlaquetteSet L := hAB'.2.1
  have hconnAB : replicaSetPairConnected A B PF PG := hAB'.2.2.1
  have hCeqAB : replicaBlockComponent A B R R = C := hAB'.2.2.2
  have hEuSub : Eu ⊆ nativeReplicaSafeComplement C := Finset.mem_powerset.mp hEu
  have hEvSub : Ev ⊆ nativeReplicaSafeComplement C := Finset.mem_powerset.mp hEv
  have hSuSub : A ∪ Eu ⊆ nativePlaquetteSet L :=
    Finset.union_subset (hA.trans hCsub) (hEuSub.trans Finset.sdiff_subset)
  have hSvSub : B ∪ Ev ⊆ nativePlaquetteSet L :=
    Finset.union_subset (hB.trans hCsub) (hEvSub.trans Finset.sdiff_subset)
  have hTAB : A ∪ B ∪ R ⊆ C := by
    have hRsubC : R ⊆ C := by
      rw [← hCeqAB]
      exact replicaBlockComponent_subset_self Finset.Subset.rfl
    exact Finset.union_subset (Finset.union_subset hA hB) hRsubC
  have hCTAB : C ⊆ A ∪ B ∪ R := by
    rw [← hCeqAB]
    exact replicaBlockComponent_subset_union A B R R
  have hTAB_eq : A ∪ B ∪ R = C := Finset.Subset.antisymm hTAB hCTAB
  let Tfull := (A ∪ Eu) ∪ (B ∪ Ev) ∪ R
  have hCTfull : C ⊆ Tfull := by
    intro r hr
    rw [← hTAB_eq] at hr
    rcases Finset.mem_union.mp hr with hrAB | hrR
    · rcases Finset.mem_union.mp hrAB with hrA | hrB
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hrA))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hrB))
    · exact Finset.mem_union_right _ hrR
  have hDisjFull : ∀ a ∈ C, ∀ b ∈ Tfull, b ∉ C →
      Disjoint (nativePlaquetteSupport a) (nativePlaquetteSupport b) := by
    intro a ha b hb hbC
    have hbEuEv : b ∈ Eu ∪ Ev := by
      rcases Finset.mem_union.mp hb with hbAB | hbR
      · rcases Finset.mem_union.mp hbAB with hbAEu | hbBEv
        · rcases Finset.mem_union.mp hbAEu with hbA | hbEu'
          · exact False.elim (hbC (hA hbA))
          · exact Finset.mem_union_left _ hbEu'
        · rcases Finset.mem_union.mp hbBEv with hbB | hbEv'
          · exact False.elim (hbC (hB hbB))
          · exact Finset.mem_union_right _ hbEv'
      · exact False.elim (hbC (hTAB (Finset.mem_union_right _ hbR)))
    have hbSafe : b ∈ nativeReplicaSafeComplement C :=
      (Finset.mem_union.mp hbEuEv).elim (fun h => hEuSub h) (fun h => hEvSub h)
    have hdisj := nativeReplicaSafeComplement_disjoint C hbSafe
    rw [Finset.disjoint_left]
    intro e hea heb
    exact Finset.disjoint_right.mp hdisj
      (Finset.mem_biUnion.mpr ⟨a, ha, hea⟩) heb
  have hconnFull : replicaSetPairConnected (A ∪ Eu) (B ∪ Ev) PF PG := by
    obtain ⟨p, hpPF, q, hqPG, hpAB, hqAB, hreach⟩ := hconnAB
    obtain ⟨w⟩ := hreach
    have hpC : p ∈ C := hTAB hpAB
    have hqC : q ∈ C := hTAB hqAB
    refine ⟨p, hpPF, q, hqPG, hCTfull hpC, hCTfull hqC, ?_⟩
    exact ⟨walkLift hCTfull (walkLift (fun r hr => by rw [hTAB_eq] at hr; exact hr) w)⟩
  have hCfull : replicaBlockComponent (A ∪ Eu) (B ∪ Ev) R R = C := by
    apply Finset.Subset.antisymm
    · intro r hr
      obtain ⟨s, hsR, hsT, hrT, w⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨w'⟩ := w
      exact walk_stays_in_of_disjoint hDisjFull w' (hTAB (Finset.mem_union_right _ hsR))
    · intro r hr
      have hrAB : r ∈ replicaBlockComponent A B R R := hCeqAB.symm ▸ hr
      obtain ⟨s, hsR, hsT, hrT, w⟩ := (Finset.mem_filter.mp hrAB).2
      obtain ⟨w'⟩ := w
      refine Finset.mem_filter.mpr ⟨hCTfull hr, s, hsR, hCTfull (hTAB hsT), hCTfull (hTAB hrT), ?_⟩
      exact ⟨walkLift hCTfull (walkLift (fun x hx => by rw [hTAB_eq] at hx; exact hx) w')⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hSuSub, Finset.mem_powerset.mpr hSvSub⟩,
      hconnFull⟩, hCfull⟩

private theorem setComponentFiber_decompose {L : ℕ} [NeZero L]
    {PF PG C : Finset (NativePlaquetteIndex L)}
    (hPFsub : PF ⊆ nativePlaquetteSet L) (hPGsub : PG ⊆ nativePlaquetteSet L)
    {x : NativeConnectedReplicaCluster L}
    (hx : x ∈ setComponentFiber PF PG C) :
    ∃ A B Eu Ev : Finset (NativePlaquetteIndex L),
      (A, B) ∈ setLocalAllocations PF PG C ∧
      Eu ∈ (nativeReplicaSafeComplement C).powerset ∧
      Ev ∈ (nativeReplicaSafeComplement C).powerset ∧
      x = (A ∪ Eu, B ∪ Ev) := by
  let R := PF ∪ PG
  have hx' := Finset.mem_filter.mp hx
  have hclu := Finset.mem_filter.mp hx'.1
  have hSu : x.1 ⊆ nativePlaquetteSet L := Finset.mem_powerset.mp (Finset.mem_product.mp hclu.1).1
  have hSv : x.2 ⊆ nativePlaquetteSet L := Finset.mem_powerset.mp (Finset.mem_product.mp hclu.1).2
  have hconn : replicaSetPairConnected x.1 x.2 PF PG := hclu.2
  have hCeq : replicaBlockComponent x.1 x.2 R R = C := hx'.2
  have hRsub : R ⊆ nativePlaquetteSet L := Finset.union_subset hPFsub hPGsub
  have hTsub : x.1 ∪ x.2 ∪ R ⊆ nativePlaquetteSet L :=
    Finset.union_subset (Finset.union_subset hSu hSv) hRsub
  have hCsub : C ⊆ nativePlaquetteSet L := by
    rw [← hCeq]
    exact (replicaBlockComponent_subset_union x.1 x.2 R R).trans hTsub
  let A := x.1 ∩ C
  let B := x.2 ∩ C
  let Eu := x.1 \ C
  let Ev := x.2 \ C
  have hRC : R ⊆ C := by rw [← hCeq]; exact replicaBlockComponent_subset_self Finset.Subset.rfl
  have hTfull : C ⊆ x.1 ∪ x.2 ∪ R := by rw [← hCeq]; exact replicaBlockComponent_subset_union x.1 x.2 R R
  have hTAB_eq : A ∪ B ∪ R = C := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) hRC
    · intro r hr
      have hr' := hTfull hr
      rcases Finset.mem_union.mp hr' with hr12 | hrR
      · rcases Finset.mem_union.mp hr12 with hr1 | hr2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hr1, hr⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hr2, hr⟩))
      · exact Finset.mem_union_right _ hrR
  have hDisj : ∀ a ∈ C, ∀ b ∈ x.1 ∪ x.2 ∪ R, b ∉ C →
      Disjoint (nativePlaquetteSupport a) (nativePlaquetteSupport b) := by
    intro a ha b hb hbC
    have hbC' : b ∉ replicaBlockComponent x.1 x.2 R R := hCeq.symm ▸ hbC
    have hdis := replicaBlockComponent_support_disjoint_of_not_mem x.1 x.2 R R hb hbC'
    rw [Finset.disjoint_left]
    intro e hea heb
    exact Finset.disjoint_right.mp hdis
      (Finset.mem_biUnion.mpr ⟨a, hCeq.symm ▸ ha, hea⟩) heb
  have hconnAB : replicaSetPairConnected A B PF PG := by
    obtain ⟨p, hpPF, q, hqPG, hpT, hqT, hreach⟩ := hconn
    obtain ⟨w⟩ := hreach
    have hpC : p ∈ C := hRC (Finset.mem_union_left _ hpPF)
    have hqC : q ∈ C := hRC (Finset.mem_union_right _ hqPG)
    have hw1 := walkRestrict hDisj w hpC
    have hw2 := walkLift (fun r (hr : r ∈ C) => (hTAB_eq.symm ▸ hr : r ∈ A ∪ B ∪ R)) hw1
    exact ⟨p, hpPF, q, hqPG, hTAB_eq.symm ▸ hpC, hTAB_eq.symm ▸ hqC, ⟨hw2⟩⟩
  have hCAB : replicaBlockComponent A B R R = C := by
    apply Finset.Subset.antisymm
    · exact (replicaBlockComponent_subset_union A B R R).trans (by rw [hTAB_eq])
    · intro r hr
      have hr' : r ∈ replicaBlockComponent x.1 x.2 R R := hCeq.symm ▸ hr
      obtain ⟨s, hsR, hsT, hrT, w⟩ := (Finset.mem_filter.mp hr').2
      obtain ⟨w'⟩ := w
      have hsC : s ∈ C := hRC hsR
      have hw1 := walkRestrict hDisj w' hsC
      have hw2 := walkLift (fun y (hy : y ∈ C) => (hTAB_eq.symm ▸ hy : y ∈ A ∪ B ∪ R)) hw1
      exact Finset.mem_filter.mpr ⟨hTAB_eq.symm ▸ hr, s, hsR,
        hTAB_eq.symm ▸ hsC, hTAB_eq.symm ▸ hr, ⟨hw2⟩⟩
  have hSafe : ∀ S : Finset (NativePlaquetteIndex L), S ⊆ nativePlaquetteSet L →
      (∀ r ∈ S \ C, r ∈ x.1 ∪ x.2 ∪ R) →
      S \ C ∈ (nativeReplicaSafeComplement C).powerset := fun S hS hST => by
    rw [Finset.mem_powerset]
    intro r hr
    have hr' := Finset.mem_sdiff.mp hr
    refine Finset.mem_sdiff.mpr ⟨hS hr'.1, ?_⟩
    intro hrB
    rcases Finset.mem_union.mp hrB with hrC | hrBdry
    · exact hr'.2 hrC
    · obtain ⟨s, hsC, hsr⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hrBdry).2
      have htouch : nativePlaquetteIncompatible s r := by simpa [nativeTouchingPlaquettes] using hsr
      rcases htouch with ⟨e, he⟩
      rw [Finset.mem_inter] at he
      exact Finset.disjoint_left.mp (hDisj s hsC r (hST r hr) hr'.2) he.1 he.2
  have hEu : Eu ∈ (nativeReplicaSafeComplement C).powerset :=
    hSafe x.1 hSu fun r hr => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp hr).1)
  have hEv : Ev ∈ (nativeReplicaSafeComplement C).powerset :=
    hSafe x.2 hSv fun r hr => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hr).1)
  refine ⟨A, B, Eu, Ev, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
     Finset.mem_powerset.mpr Finset.inter_subset_right⟩, hCsub, hconnAB, hCAB⟩, hEu, hEv, ?_⟩
  ext1 <;> [change x.1 = (x.1 ∩ C) ∪ (x.1 \ C); change x.2 = (x.2 ∩ C) ∪ (x.2 \ C)] <;>
    · ext r; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private theorem setFiber_sum_eq_local_allocation {L : ℕ} [NeZero L]
    (β : ℝ) (F G : M.Links L → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    {KF KG : ℝ} (hKF : 0 ≤ KF)
    (hFB : ∀ u, |F u| ≤ KF) (hGB : ∀ u, |G u| ≤ KG)
    (PF PG C : Finset (NativePlaquetteIndex L))
    (hPFsub : PF ⊆ nativePlaquetteSet L) (hPGsub : PG ⊆ nativePlaquetteSet L)
    (hFsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PF, u z.1 z.2 = v z.1 z.2) → F u = F v)
    (hGsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PG, u z.1 z.2 = v z.1 z.2) → G u = G v) :
    (∑ x ∈ setComponentFiber PF PG C,
        (∫ uv : M.Links L × M.Links L,
          M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure) /
        (2 * (M.partition L β) ^ 2)) =
      ((∫ links : M.Links L,
          (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
          ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 /
        (2 * (M.partition L β) ^ 2)) *
        ∑ AB ∈ setLocalAllocations PF PG C, M.funFactorizedSignedNumerator β F G AB.1 AB.2 C := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  let dom := (setLocalAllocations PF PG C ×ˢ (nativeReplicaSafeComplement C).powerset) ×ˢ
    (nativeReplicaSafeComplement C).powerset
  let reassemble : ((Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L)) ×
      Finset (NativePlaquetteIndex L)) × Finset (NativePlaquetteIndex L) →
      NativeConnectedReplicaCluster L :=
    fun d => (d.1.1.1 ∪ d.1.2, d.1.1.2 ∪ d.2)
  have himage : dom.image reassemble = setComponentFiber PF PG C := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, dom]
    constructor
    · rintro ⟨⟨⟨AB, Eu⟩, Ev⟩, ⟨⟨hAB, hEu⟩, hEv⟩, rfl⟩
      exact setComponentFiber_reassemble_mem hAB hEu hEv
    · intro hx
      obtain ⟨A, B, Eu, Ev, hAB, hEu, hEv, rfl⟩ :=
        setComponentFiber_decompose hPFsub hPGsub hx
      exact ⟨((⟨A, B⟩, Eu), Ev), ⟨⟨hAB, hEu⟩, hEv⟩, rfl⟩
  have hinj : Set.InjOn reassemble dom := by
    rintro ⟨⟨⟨A1, B1⟩, Eu1⟩, Ev1⟩ h1 ⟨⟨⟨A2, B2⟩, Eu2⟩, Ev2⟩ h2 heq
    have h1p := Finset.mem_product.mp h1
    have h1pp := Finset.mem_product.mp h1p.1
    have h2p := Finset.mem_product.mp h2
    have h2pp := Finset.mem_product.mp h2p.1
    have hA1 : A1 ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1pp.1).1).1
    have hB1 : B1 ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1pp.1).1).2
    have hA2 : A2 ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2pp.1).1).1
    have hB2 : B2 ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2pp.1).1).2
    have hdisj : ∀ S ∈ (nativeReplicaSafeComplement C).powerset, Disjoint S C := fun S hS => by
      rw [Finset.disjoint_left]; intro r hrS hrC
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hrS)).2 (Finset.mem_union_left _ hrC)
    have h1eq : A1 ∪ Eu1 = A2 ∪ Eu2 := congrArg Prod.fst heq
    have h2eq : B1 ∪ Ev1 = B2 ∪ Ev2 := congrArg Prod.snd heq
    have hA : A1 = A2 := by
      have hi1 := congrArg (fun S => S ∩ C) h1eq
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA1,
        Finset.inter_eq_left.mpr hA2, Finset.disjoint_iff_inter_eq_empty.mp (hdisj Eu1 h1pp.2),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj Eu2 h2pp.2)] using hi1
    have hB : B1 = B2 := by
      have hi2 := congrArg (fun S => S ∩ C) h2eq
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB1,
        Finset.inter_eq_left.mpr hB2, Finset.disjoint_iff_inter_eq_empty.mp (hdisj Ev1 h1p.2),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj Ev2 h2p.2)] using hi2
    have hEu : Eu1 = Eu2 := by
      have hd1 := congrArg (fun S => S \ C) h1eq
      simpa [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hA1,
        Finset.sdiff_eq_empty_iff_subset.mpr hA2,
        Finset.sdiff_eq_self_iff_disjoint.mpr (hdisj Eu1 h1pp.2),
        Finset.sdiff_eq_self_iff_disjoint.mpr (hdisj Eu2 h2pp.2)] using hd1
    have hEv : Ev1 = Ev2 := by
      have hd2 := congrArg (fun S => S \ C) h2eq
      simpa [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hB1,
        Finset.sdiff_eq_empty_iff_subset.mpr hB2,
        Finset.sdiff_eq_self_iff_disjoint.mpr (hdisj Ev1 h1p.2),
        Finset.sdiff_eq_self_iff_disjoint.mpr (hdisj Ev2 h2p.2)] using hd2
    subst hA hB hEu hEv
    rfl
  rw [← himage, Finset.sum_image hinj]
  dsimp only [dom, reassemble]
  rw [Finset.sum_product, Finset.sum_product]
  have hsum :
      (∑ AB ∈ setLocalAllocations PF PG C,
        ∑ Eu ∈ (nativeReplicaSafeComplement C).powerset,
          ∑ Ev ∈ (nativeReplicaSafeComplement C).powerset,
            (∫ uv, M.funReplicaMayerIntegrand β F G (AB.1 ∪ Eu) (AB.2 ∪ Ev) uv ∂M.replicaHaarPairMeasure) /
              (2 * (M.partition L β) ^ 2)) =
      ∑ AB ∈ setLocalAllocations PF PG C,
        ((∫ links : M.Links L,
            (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂μ) ^ 2 *
          M.funFactorizedSignedNumerator β F G AB.1 AB.2 C) / (2 * (M.partition L β) ^ 2) := by
    refine Finset.sum_congr rfl fun AB hAB => ?_
    have hAB' := Finset.mem_filter.mp hAB
    have hA : AB.1 ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp hAB'.1).1
    have hB : AB.2 ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp hAB'.1).2
    have hsum1 :
        (∑ Eu ∈ (nativeReplicaSafeComplement C).powerset,
          ∑ Ev ∈ (nativeReplicaSafeComplement C).powerset,
            (∫ uv, M.funReplicaMayerIntegrand β F G (AB.1 ∪ Eu) (AB.2 ∪ Ev) uv ∂M.replicaHaarPairMeasure) /
              (2 * (M.partition L β) ^ 2)) =
          (∑ Eu ∈ (nativeReplicaSafeComplement C).powerset,
            ∑ Ev ∈ (nativeReplicaSafeComplement C).powerset,
              M.funFactorizedSignedNumerator β F G (AB.1 ∪ Eu) (AB.2 ∪ Ev) C) /
            (2 * (M.partition L β) ^ 2) := by
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun Eu hEu => Finset.sum_congr rfl fun Ev hEv => ?_
      have hmem := setComponentFiber_reassemble_mem hAB hEu hEv
      have hCeq : replicaBlockComponent (AB.1 ∪ Eu) (AB.2 ∪ Ev) (PF ∪ PG) (PF ∪ PG) = C :=
        (Finset.mem_filter.mp hmem).2
      rw [M.fun_connected_integral_eq_factorized β F G hFm hGm hKF hFB hGB PF PG
        (AB.1 ∪ Eu) (AB.2 ∪ Ev) hFsupp hGsupp, hCeq]
    rw [hsum1, M.funFactorized_safe_double_sum β F G AB.1 AB.2 C hA hB]
  rw [hsum, ← Finset.sum_div, ← Finset.mul_sum]
  ring

private theorem setComponentFiber_abs_sum_le_geometric_charge {L : ℕ} [NeZero L]
    (β : ℝ) (hβpos : 0 < β)
    (F G : M.Links L → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    {KF KG : ℝ} (hKF : 0 ≤ KF) (hKG : 0 ≤ KG)
    (hFB : ∀ u, |F u| ≤ KF) (hGB : ∀ u, |G u| ≤ KG)
    (PF PG C : Finset (NativePlaquetteIndex L))
    (hPFsub : PF ⊆ nativePlaquetteSet L) (hPGsub : PG ⊆ nativePlaquetteSet L)
    (hFsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PF, u z.1 z.2 = v z.1 z.2) → F u = F v)
    (hGsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PG, u z.1 z.2 = v z.1 z.2) → G u = G v)
    (hCimage : C ∈ (setConnectedClusters PF PG).image
      (fun x => replicaBlockComponent x.1 x.2 (PF ∪ PG) (PF ∪ PG)))
    (ha1 : Real.exp (|β| * 2) - 1 ≤ 1) :
    |∑ x ∈ setComponentFiber PF PG C,
        (∫ uv : M.Links L × M.Links L,
          M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure) /
        (2 * (M.partition L β) ^ 2)| ≤
      (2 * KF * KG / (Real.exp (|β| * 2) - 1) ^ (PF ∪ PG).card) *
        (4 * Real.exp (1028 * β) * (Real.exp (|β| * 2) - 1)) ^ C.card := by
  let a : ℝ := Real.exp (|β| * 2) - 1
  have ha0 : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have ha_pos : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  obtain ⟨x, _, hxC⟩ := Finset.mem_image.mp hCimage
  have hRC : PF ∪ PG ⊆ C := by
    rw [← hxC]
    exact replicaBlockComponent_subset_self Finset.Subset.rfl
  have hRC_card : (PF ∪ PG).card ≤ C.card := Finset.card_le_card hRC
  rw [M.setFiber_sum_eq_local_allocation β F G hFm hGm hKF hFB hGB PF PG C
    hPFsub hPGsub hFsupp hGsupp, abs_mul]
  set safeRatioSq : ℝ :=
    (∫ links : M.Links L,
        (∏ r ∈ nativeReplicaSafeComplement C, M.plaquetteActivity L β r links) ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) ^ 2 /
      (2 * (M.partition L β) ^ 2)
  have hSafeNonneg : 0 ≤ safeRatioSq := by dsimp [safeRatioSq]; positivity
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
  have hLocalTerm : ∀ AB ∈ setLocalAllocations PF PG C,
      |M.funFactorizedSignedNumerator β F G AB.1 AB.2 C| ≤
        4 * KF * KG * a ^ (C.card - (PF ∪ PG).card) := fun AB hAB => by
    have hAB' := Finset.mem_filter.mp hAB
    have hA : AB.1 ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp hAB'.1).1
    have hB : AB.2 ⊆ C := Finset.mem_powerset.mp (Finset.mem_product.mp hAB'.1).2
    have hCeqAB : replicaBlockComponent AB.1 AB.2 (PF ∪ PG) (PF ∪ PG) = C := hAB'.2.2.2
    rw [M.funFactorizedSignedNumerator_eq_local_integral β F G hFm hGm hKF hFB hGB
      AB.1 AB.2 C hA hB]
    letI : IsProbabilityMeasure (M.replicaHaarPairMeasure (L := L)) := by
      dsimp [replicaHaarPairMeasure]; infer_instance
    have hRemSub : C \ (PF ∪ PG) ⊆ AB.1 ∪ AB.2 := by
      intro r hr
      have hrDiff := Finset.mem_sdiff.mp hr
      have hrC : r ∈ replicaBlockComponent AB.1 AB.2 (PF ∪ PG) (PF ∪ PG) :=
        hCeqAB.symm ▸ hrDiff.1
      have hrT := replicaBlockComponent_subset_union AB.1 AB.2 (PF ∪ PG) (PF ∪ PG) hrC
      rcases Finset.mem_union.mp hrT with hrAB | hrR
      · exact hrAB
      · exact False.elim (hrDiff.2 hrR)
    have hExp : C.card - (PF ∪ PG).card ≤ AB.1.card + AB.2.card := by
      have h1 : C.card - (PF ∪ PG).card ≤ (C \ (PF ∪ PG)).card := by
        have := Finset.le_card_sdiff (PF ∪ PG) C; omega
      exact h1.trans ((Finset.card_le_card hRemSub).trans (Finset.card_union_le AB.1 AB.2))
    have hPow : a ^ (AB.1.card + AB.2.card) ≤ a ^ (C.card - (PF ∪ PG).card) :=
      pow_le_pow_of_le_one ha0 ha1 hExp
    have hIntLe :
        |∫ uv : M.Links L × M.Links L, M.funReplicaMayerIntegrand β F G AB.1 AB.2 uv
            ∂M.replicaHaarPairMeasure| ≤
          4 * KF * KG * a ^ (AB.1.card + AB.2.card) := by
      have hpt : ∀ uv : M.Links L × M.Links L,
          ‖M.funReplicaMayerIntegrand β F G AB.1 AB.2 uv‖ ≤
            4 * KF * KG * a ^ (AB.1.card + AB.2.card) := fun uv => by
        have hdF : |F uv.1 - F uv.2| ≤ 2 * KF :=
          (abs_sub _ _).trans (by linarith [hFB uv.1, hFB uv.2])
        have hdG : |G uv.1 - G uv.2| ≤ 2 * KG :=
          (abs_sub _ _).trans (by linarith [hGB uv.1, hGB uv.2])
        have hprodA := M.mayer_product_abs_le L β AB.1 uv.1
        have hprodB := M.mayer_product_abs_le L β AB.2 uv.2
        dsimp [funReplicaMayerIntegrand]
        rw [abs_mul, abs_mul, abs_mul]
        calc
          |F uv.1 - F uv.2| * |G uv.1 - G uv.2| *
              |∏ r ∈ AB.1, M.mayerActivity L β r uv.1| *
              |∏ r ∈ AB.2, M.mayerActivity L β r uv.2| ≤
              (2 * KF) * (2 * KG) * a ^ AB.1.card * a ^ AB.2.card := by gcongr
          _ = 4 * KF * KG * a ^ (AB.1.card + AB.2.card) := by rw [pow_add]; ring
      simpa [Real.norm_eq_abs, measure_univ] using
        MeasureTheory.norm_integral_le_of_norm_le_const
          (μ := M.replicaHaarPairMeasure (L := L)) (Filter.Eventually.of_forall hpt)
    exact hIntLe.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
  have hCard : (setLocalAllocations PF PG C).card ≤ 4 ^ C.card := by
    calc
      (setLocalAllocations PF PG C).card ≤ (C.powerset ×ˢ C.powerset).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = 4 ^ C.card := by
        simp [Finset.card_product, Finset.card_powerset]
        rw [← mul_pow]; norm_num
  have hAbsLocal :
      |∑ AB ∈ setLocalAllocations PF PG C, M.funFactorizedSignedNumerator β F G AB.1 AB.2 C| ≤
        4 * KF * KG * (4 : ℝ) ^ C.card * a ^ (C.card - (PF ∪ PG).card) := by
    calc
      |∑ AB ∈ setLocalAllocations PF PG C, M.funFactorizedSignedNumerator β F G AB.1 AB.2 C| ≤
          ∑ AB ∈ setLocalAllocations PF PG C, |M.funFactorizedSignedNumerator β F G AB.1 AB.2 C| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _AB ∈ setLocalAllocations PF PG C, 4 * KF * KG * a ^ (C.card - (PF ∪ PG).card) :=
        Finset.sum_le_sum hLocalTerm
      _ = ((setLocalAllocations PF PG C).card : ℝ) * (4 * KF * KG * a ^ (C.card - (PF ∪ PG).card)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ C.card * (4 * KF * KG * a ^ (C.card - (PF ∪ PG).card)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
      _ = 4 * KF * KG * (4 : ℝ) ^ C.card * a ^ (C.card - (PF ∪ PG).card) := by ring
  rw [abs_of_nonneg hSafeNonneg]
  calc
    safeRatioSq * |∑ AB ∈ setLocalAllocations PF PG C,
        M.funFactorizedSignedNumerator β F G AB.1 AB.2 C| ≤
      (Real.exp (1028 * β * (C.card : ℝ)) / 2) *
        (4 * KF * KG * (4 : ℝ) ^ C.card * a ^ (C.card - (PF ∪ PG).card)) :=
      mul_le_mul hSafeLe hAbsLocal (abs_nonneg _) (by positivity)
    _ = (2 * KF * KG / a ^ (PF ∪ PG).card) * (4 * Real.exp (1028 * β) * a) ^ C.card := by
      have hexp : Real.exp (1028 * β * (C.card : ℝ)) = Real.exp (1028 * β) ^ C.card := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have ha_pow : a ^ C.card = a ^ (C.card - (PF ∪ PG).card) * a ^ (PF ∪ PG).card := by
        rw [← pow_add, Nat.sub_add_cancel hRC_card]
      rw [hexp, mul_pow, mul_pow, ha_pow]
      field_simp [ha_pos.ne']
      norm_num

private theorem rootedPlusEmpty_power_sum_le {L : ℕ} [NeZero L]
    (b : ℝ) (hb0 : 0 ≤ b) (hr1 : (257 : ℝ) ^ 2 * b < 1) (root : NativePlaquetteIndex L) :
    (∑ γ ∈ insert ∅ (nativeConnectedRootedPolymers L root), b ^ γ.card) ≤
      1 / (1 - (257 : ℝ) ^ 2 * b) := by
  let S : Finset (Finset (NativePlaquetteIndex L)) :=
    insert ∅ (nativeConnectedRootedPolymers L root)
  let N := Fintype.card (NativePlaquetteIndex L)
  let T : Finset ℕ := Finset.range (N + 1)
  let r : ℝ := (257 : ℝ) ^ 2 * b
  have hr0 : 0 ≤ r := by positivity
  have hmaps : ∀ γ ∈ S, γ.card ∈ T := fun γ _ => by
    simp only [T, Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_univ γ)
  have hfib : (∑ γ ∈ S, b ^ γ.card) ≤ ∑ j ∈ T, r ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun j _ => ?_
    let Sj := S.filter (fun γ => γ.card = j)
    have hcardSj : Sj.card ≤ 257 ^ (2 * j) := by
      by_cases hj0 : j = 0
      · subst j
        have hsub : Sj ⊆ ({∅} : Finset (Finset (NativePlaquetteIndex L))) := by
          intro γ hγ
          simp [Finset.card_eq_zero.mp (Finset.mem_filter.mp hγ).2]
        calc
          Sj.card ≤ ({∅} : Finset (Finset (NativePlaquetteIndex L))).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ = 257 ^ (2 * 0) := by norm_num
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hsub : Sj ⊆ (Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
            (fun C => root ∈ C ∧ C ∈ nativeConnectedPolymers L ∧ C.card = n + 1) := by
          intro C hC
          have hCS := Finset.mem_filter.mp hC
          rcases Finset.mem_insert.mp hCS.1 with rfl | hroot
          · simp at hCS
          · have hroot' := (Finset.mem_filter.mp hroot).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot'.2, hroot'.1, hCS.2⟩
        have h1 := Finset.card_le_card hsub
        have h2 := NativeWalk.nativeConnectedPolymer_card_through_le root n
        have h3 : 257 ^ (2 * n) ≤ 257 ^ (2 * (n + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact h1.trans (h2.trans h3)
    have hSj_sum : (∑ γ ∈ Sj, b ^ γ.card) = (Sj.card : ℝ) * b ^ j := by
      calc
        (∑ γ ∈ Sj, b ^ γ.card) = ∑ _γ ∈ Sj, b ^ j :=
          Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2]
        _ = (Sj.card : ℝ) * b ^ j := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.sum Sj (fun γ => b ^ γ.card)) = (Sj.card : ℝ) * b ^ j from hSj_sum]
    calc
      (Sj.card : ℝ) * b ^ j ≤ (257 : ℝ) ^ (2 * j) * b ^ j :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardSj) (pow_nonneg hb0 _)
      _ = r ^ j := by dsimp [r]; rw [pow_mul, ← mul_pow]
  have hgeom : (∑ j ∈ T, r ^ j) ≤ 1 / (1 - r) := by
    dsimp [T]
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 _)) (sub_pos.mpr hr1).le
  exact hfib.trans hgeom

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hrew : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by
      ext b; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hrew, Finset.sum_union (by
      rw [Finset.disjoint_right]; intro x hx; exact (Finset.mem_sdiff.mp hx).2)]
    have hsdiff : (∑ b ∈ s.biUnion t \ t a, f b) ≤ ∑ b ∈ s.biUnion t, f b :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => hf _
    exact add_le_add (le_refl _) (hsdiff.trans ih)

private theorem markedAll_power_sum_le {L : ℕ} [NeZero L]
    (β b : ℝ) (hb0 : 0 ≤ b) (hr1 : (257 : ℝ) ^ 2 * b < 1)
    (hbr : (257 : ℝ) ^ 2 * b = nativeSmallBetaRatio β)
    (PF PG : Finset (NativePlaquetteIndex L)) (d : ℕ)
    (hd : ∀ p ∈ PF, ∀ q ∈ PG, d ≤ nativePeriodicTimeDistance L (ZMod.val (q.1 0 - p.1 0))) :
    (∑ γ0 ∈ (PF ×ˢ PG).biUnion (fun pq => nativeConnectedMarkedPolymers L pq.1 pq.2), b ^ γ0.card) ≤
      (PF.card : ℝ) * (PG.card : ℝ) *
        (nativeSmallBetaRatio β ^ (d + 1) / (1 - nativeSmallBetaRatio β)) := by
  let r : ℝ := nativeSmallBetaRatio β
  have hr_pos : 0 ≤ r := by dsimp [r]; rw [← hbr]; positivity
  have hr_lt_one : r < 1 := by dsimp [r]; rw [← hbr]; exact hr1
  have hden : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hbi :
      (∑ γ0 ∈ (PF ×ˢ PG).biUnion (fun pq => nativeConnectedMarkedPolymers L pq.1 pq.2), b ^ γ0.card) ≤
        ∑ pq ∈ PF ×ˢ PG, ∑ γ0 ∈ nativeConnectedMarkedPolymers L pq.1 pq.2, b ^ γ0.card :=
    sum_biUnion_le_of_nonneg (PF ×ˢ PG)
      (fun pq => nativeConnectedMarkedPolymers L pq.1 pq.2)
      (fun γ0 => b ^ γ0.card) (fun _ => pow_nonneg hb0 _)
  have hpair_le : ∀ pq ∈ PF ×ˢ PG,
      (∑ γ0 ∈ nativeConnectedMarkedPolymers L pq.1 pq.2, b ^ γ0.card) ≤ r ^ (d + 1) / (1 - r) := by
    intro ⟨p0, q0⟩ hpq
    have hpq' := Finset.mem_product.mp hpq
    let T : Finset ℕ := Finset.Ico (d + 1) (Fintype.card (NativePlaquetteIndex L) + 1)
    have hmaps : ∀ γ ∈ nativeConnectedMarkedPolymers L p0 q0, γ.card ∈ T := fun γ hγ => by
      rw [nativeConnectedMarkedPolymers, Finset.mem_filter, nativeConnectedRootedPolymers,
        Finset.mem_filter] at hγ
      have hroot := (hγ.1.2).1
      have hpγ : p0 ∈ γ := (hγ.1.2).2
      have hqγ : q0 ∈ γ := hγ.2
      have hconnγ : (nativePlaquetteGraph γ).Reachable ⟨p0, hpγ⟩ ⟨q0, hqγ⟩ := by
        rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset] at hroot
        exact hroot.2.2 ⟨p0, hpγ⟩ ⟨q0, hqγ⟩
      obtain ⟨w, hw⟩ := hconnγ.exists_walk_length_eq_dist
      have hdist : d ≤ (nativePlaquetteGraph γ).dist ⟨p0, hpγ⟩ ⟨q0, hqγ⟩ := by
        rw [← hw]
        exact (hd p0 hpq'.1 q0 hpq'.2).trans (nativePeriodicTimeDistance_zmod_sub_le_walk_length w)
      have hlt : d < γ.card := lt_of_le_of_lt hdist (native_connected_polymer_dist_lt_card hroot hpγ hqγ)
      exact Finset.mem_Ico.mpr ⟨hlt, Nat.lt_succ_of_le (Finset.card_le_univ γ)⟩
    have hpowtail :
        (∑ γ0 ∈ nativeConnectedMarkedPolymers L p0 q0, b ^ γ0.card) ≤
          ∑ j ∈ T, (257 : ℝ) ^ (2 * j) * b ^ j := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun j hj => ?_
      let Sj := (nativeConnectedMarkedPolymers L p0 q0).filter (fun γ => γ.card = j)
      have hj_ge : d + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hSj_sub : Sj ⊆ (Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
          (fun C => p0 ∈ C ∧ C ∈ nativeConnectedPolymers L ∧ C.card = n + 1) := by
        intro C hC
        have hCS := Finset.mem_filter.mp hC
        have hroot := (Finset.mem_filter.mp (Finset.mem_filter.mp hCS.1).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot.2, hroot.1, hCS.2⟩
      have hcardSj : Sj.card ≤ 257 ^ (2 * (n + 1)) :=
        (Finset.card_le_card hSj_sub).trans
          ((NativeWalk.nativeConnectedPolymer_card_through_le p0 n).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hsumSj : (∑ γ ∈ Sj, b ^ γ.card) = (Sj.card : ℝ) * b ^ (n + 1) := by
        calc
          (∑ γ ∈ Sj, b ^ γ.card) = ∑ _γ ∈ Sj, b ^ (n + 1) :=
            Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2]
          _ = (Sj.card : ℝ) * b ^ (n + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [show Finset.sum Sj (fun γ => b ^ γ.card) = (Sj.card : ℝ) * b ^ (n + 1) from hsumSj]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardSj) (pow_nonneg hb0 _)
    have hrew : (∑ j ∈ T, (257 : ℝ) ^ (2 * j) * b ^ j) = ∑ j ∈ T, r ^ j :=
      Finset.sum_congr rfl fun j _ => by rw [pow_mul, ← mul_pow, hbr]
    have hgeom : (∑ j ∈ T, r ^ j) ≤ r ^ (d + 1) / (1 - r) := by
      dsimp [T]
      by_cases hM : d + 1 ≤ Fintype.card (NativePlaquetteIndex L) + 1
      · rw [Finset.sum_Ico_eq_sum_range]
        have hfac :
            (∑ k ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1 - (d + 1)), r ^ (d + 1 + k)) =
              r ^ (d + 1) *
                ∑ k ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1 - (d + 1)), r ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => pow_add _ _ _
        have hsum :
            (∑ k ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1 - (d + 1)), r ^ k) ≤
              1 / (1 - r) := by
          rw [geom_sum_eq hr_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos _)) hden.le
        rw [hfac]
        exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg hr_pos _)).trans_eq (by rw [mul_one_div])
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        exact div_nonneg (pow_nonneg hr_pos _) hden.le
    exact hpowtail.trans (hrew.symm ▸ hgeom)
  calc
    (∑ γ0 ∈ (PF ×ˢ PG).biUnion (fun pq => nativeConnectedMarkedPolymers L pq.1 pq.2), b ^ γ0.card) ≤
        ∑ _pq ∈ PF ×ˢ PG, r ^ (d + 1) / (1 - r) := hbi.trans (Finset.sum_le_sum hpair_le)
    _ = ((PF.card : ℝ) * (PG.card : ℝ)) * (r ^ (d + 1) / (1 - r)) := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.card_product]

private theorem setClusterCover_power_sum_le {L : ℕ} [NeZero L]
    (b : ℝ) (hb0 : 0 ≤ b)
    (PF PG : Finset (NativePlaquetteIndex L))
    (hPFsub : PF ⊆ nativePlaquetteSet L) (hPGsub : PG ⊆ nativePlaquetteSet L) :
    let R := PF ∪ PG
    let K := (setConnectedClusters PF PG).image (fun x => replicaBlockComponent x.1 x.2 R R)
    let MarkedAll := (PF ×ˢ PG).biUnion (fun pq => nativeConnectedMarkedPolymers L pq.1 pq.2)
    let RootedPlusEmpty := fun x : NativePlaquetteIndex L =>
      insert ∅ (nativeConnectedRootedPolymers L x)
    (∑ C ∈ K, b ^ C.card) ≤
      (∑ γ0 ∈ MarkedAll, b ^ γ0.card) *
        ∏ r0 ∈ R, ∑ γ ∈ RootedPlusEmpty r0, b ^ γ.card := by
  dsimp only
  let R := PF ∪ PG
  let K := (setConnectedClusters PF PG).image (fun x => replicaBlockComponent x.1 x.2 R R)
  let MarkedAll := (PF ×ˢ PG).biUnion (fun pq => nativeConnectedMarkedPolymers L pq.1 pq.2)
  let RootedPlusEmpty (x : NativePlaquetteIndex L) : Finset (Finset (NativePlaquetteIndex L)) :=
    insert ∅ (nativeConnectedRootedPolymers L x)
  let Domain := MarkedAll ×ˢ R.pi RootedPlusEmpty
  let assemble : Finset (NativePlaquetteIndex L) ×
      (∀ x ∈ R, Finset (NativePlaquetteIndex L)) → Finset (NativePlaquetteIndex L) :=
    fun x => x.1 ∪ R.attach.biUnion (fun s => x.2 s.1 s.2)
  let GoodDomain := Domain.filter
    (fun x => (assemble x).card = x.1.card + ∑ s ∈ R.attach, (x.2 s.1 s.2).card)
  let ord := Fintype.equivFin (NativePlaquetteIndex L)
  have hKcover : K ⊆ GoodDomain.image assemble := by
    intro C hC
    obtain ⟨x, hxClu, rfl⟩ := Finset.mem_image.mp hC
    have hxClu' := Finset.mem_filter.mp hxClu
    have hSu : x.1 ⊆ nativePlaquetteSet L := Finset.mem_powerset.mp (Finset.mem_product.mp hxClu'.1).1
    have hSv : x.2 ⊆ nativePlaquetteSet L := Finset.mem_powerset.mp (Finset.mem_product.mp hxClu'.1).2
    have hTsub : x.1 ∪ x.2 ∪ R ⊆ nativePlaquetteSet L :=
      Finset.union_subset (Finset.union_subset hSu hSv) (Finset.union_subset hPFsub hPGsub)
    let C := replicaBlockComponent x.1 x.2 R R
    have hCsub : C ⊆ nativePlaquetteSet L := (replicaBlockComponent_subset_union x.1 x.2 R R).trans hTsub
    have hDisjC : ∀ a ∈ C, ∀ b ∈ x.1 ∪ x.2 ∪ R, b ∉ C →
        Disjoint (nativePlaquetteSupport a) (nativePlaquetteSupport b) := by
      intro a ha b hb hbC
      have hdis := replicaBlockComponent_support_disjoint_of_not_mem x.1 x.2 R R hb hbC
      rw [Finset.disjoint_left]; intro e hea heb
      exact Finset.disjoint_right.mp hdis (Finset.mem_biUnion.mpr ⟨a, ha, hea⟩) heb
    obtain ⟨p0, hp0, q0, hq0, hp0T, hq0T, hreach0⟩ := hxClu'.2
    have hp0C : p0 ∈ C := replicaBlockComponent_subset_self Finset.Subset.rfl (Finset.mem_union_left _ hp0)
    have hq0C : q0 ∈ C := replicaBlockComponent_subset_self Finset.Subset.rfl (Finset.mem_union_right _ hq0)
    have hreachC : (nativePlaquetteGraph C).Reachable ⟨p0, hp0C⟩ ⟨q0, hq0C⟩ := by
      obtain ⟨w⟩ := hreach0
      exact ⟨walkRestrict hDisjC w hp0C⟩
    let γ0 := nativeComponentFinset C ((nativePlaquetteGraph C).connectedComponentMk ⟨p0, hp0C⟩)
    have hγ0_comp : γ0 ∈ nativeComponents C := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hγ0_conn : nativePlaquetteConnected γ0 := nativeComponents_connected C γ0 hγ0_comp
    have hγ0_sub : γ0 ⊆ nativePlaquetteSet L := (nativeComponentFinset_subset _).trans hCsub
    have hp0_γ0 : p0 ∈ γ0 := mem_nativeComponentFinset_iff.mpr ⟨hp0C, rfl⟩
    have hq0_γ0 : q0 ∈ γ0 :=
      mem_nativeComponentFinset_iff.mpr ⟨hq0C, (SimpleGraph.ConnectedComponent.eq.mpr hreachC).symm⟩
    have hγ0_marked : γ0 ∈ MarkedAll := by
      rw [Finset.mem_biUnion]
      refine ⟨(p0, q0), Finset.mem_product.mpr ⟨hp0, hq0⟩, ?_⟩
      rw [nativeConnectedMarkedPolymers, Finset.mem_filter, nativeConnectedRootedPolymers,
        Finset.mem_filter, nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨⟨Finset.mem_univ _, ⟨hγ0_sub, hγ0_conn⟩, hp0_γ0⟩, hq0_γ0⟩
    let compOf : ∀ s : NativePlaquetteIndex L, s ∈ R → Finset (NativePlaquetteIndex L) :=
      fun s hs => nativeComponentFinset C ((nativePlaquetteGraph C).connectedComponentMk
        ⟨s, replicaBlockComponent_subset_self Finset.Subset.rfl hs⟩)
    let f : ∀ s ∈ R, Finset (NativePlaquetteIndex L) := fun s hs =>
      if s ∉ γ0 ∧ ∀ s' ∈ R, ∀ hs' : s' ∈ R, ord s' < ord s → compOf s' hs' ≠ compOf s hs then
        compOf s hs
      else ∅
    have hf_mem : f ∈ R.pi RootedPlusEmpty := by
      rw [Finset.mem_pi]
      intro s hs
      dsimp [f, RootedPlusEmpty]
      split_ifs
      · apply Finset.mem_insert_of_mem
        have hcomp_mem : compOf s hs ∈ nativeComponents C := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        rw [nativeConnectedRootedPolymers, Finset.mem_filter, nativeConnectedPolymers,
          Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.mem_univ _, ⟨(nativeComponentFinset_subset _).trans hCsub,
          nativeComponents_connected C _ hcomp_mem⟩,
          mem_nativeComponentFinset_iff.mpr ⟨replicaBlockComponent_subset_self Finset.Subset.rfl hs, rfl⟩⟩
      · exact Finset.mem_insert_self _ _
    have hass : assemble (γ0, f) = C := by
      apply Finset.Subset.antisymm
      · refine Finset.union_subset (nativeComponentFinset_subset _) ?_
        rw [Finset.biUnion_subset_iff_forall_subset]
        intro s _
        dsimp [f]
        split_ifs
        · exact nativeComponentFinset_subset _
        · exact Finset.empty_subset _
      · intro r hrC
        have hr_block : r ∈ replicaBlockComponent x.1 x.2 R R := hrC
        obtain ⟨s, hsR, _, _, hreach⟩ := (Finset.mem_filter.mp hr_block).2
        have hsC : s ∈ C := replicaBlockComponent_subset_self Finset.Subset.rfl hsR
        have hreach_sr : (nativePlaquetteGraph C).Reachable ⟨s, hsC⟩ ⟨r, hrC⟩ := by
          obtain ⟨w⟩ := hreach
          exact ⟨walkRestrict hDisjC w hsC⟩
        have hr_in_comp : r ∈ compOf s hsR :=
          mem_nativeComponentFinset_iff.mpr ⟨hrC, (SimpleGraph.ConnectedComponent.eq.mpr hreach_sr).symm⟩
        by_cases hγ0_eq : compOf s hsR = γ0
        · exact Finset.mem_union_left _ (hγ0_eq ▸ hr_in_comp)
        · let Sibs := R.attach.filter (fun u => compOf u.1 u.2 = compOf s hsR)
          have hSibNe : Sibs.Nonempty := ⟨⟨s, hsR⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩
          obtain ⟨⟨sMin, hsMin⟩, hMinMem, hMinLeast⟩ :=
            Sibs.exists_min_image (fun u => ord u.1) hSibNe
          have hcompMin : compOf sMin hsMin = compOf s hsR := (Finset.mem_filter.mp hMinMem).2
          have hsMinNotγ0 : sMin ∉ γ0 := by
            intro hsMinγ0
            have hcc := (mem_nativeComponentFinset_iff.mp hsMinγ0).2
            have heq : compOf sMin hsMin = γ0 := by dsimp [compOf, γ0]; rw [hcc]
            exact hγ0_eq (hcompMin.symm.trans heq)
          have hleast : ∀ s' ∈ R, ∀ hs' : s' ∈ R, ord s' < ord sMin →
              compOf s' hs' ≠ compOf sMin hsMin := by
            intro s' hs' _ hlt heq
            have hmem' : (⟨s', hs'⟩ : {x // x ∈ R}) ∈ Sibs :=
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq.trans hcompMin⟩
            have hle : ord sMin ≤ ord s' := hMinLeast ⟨s', hs'⟩ hmem'
            exact (lt_irrefl _ (hlt.trans_le hle)).elim
          refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨sMin, hsMin⟩, Finset.mem_attach _ _, ?_⟩)
          have hfEq : f sMin hsMin = compOf sMin hsMin := if_pos ⟨hsMinNotγ0, hleast⟩
          change r ∈ f sMin hsMin
          rw [hfEq, hcompMin]
          exact hr_in_comp
    have hcardEq : (assemble (γ0, f)).card = γ0.card + ∑ s ∈ R.attach, (f s.1 s.2).card := by
      have hdisjγ0 : Disjoint γ0 (R.attach.biUnion fun s => f s.1 s.2) := by
        rw [Finset.disjoint_biUnion_right]
        intro ⟨s, hs⟩ _
        dsimp [f]
        split_ifs with hcond
        · rw [Finset.disjoint_left]
          intro r hr1 hr2
          have h1 : (nativePlaquetteGraph C).connectedComponentMk ⟨p0, hp0C⟩ =
              (nativePlaquetteGraph C).connectedComponentMk ⟨r, (mem_nativeComponentFinset_iff.mp hr1).1⟩ :=
            (mem_nativeComponentFinset_iff.mp hr1).2.symm
          have h2 : (nativePlaquetteGraph C).connectedComponentMk
                ⟨s, replicaBlockComponent_subset_self Finset.Subset.rfl hs⟩ =
              (nativePlaquetteGraph C).connectedComponentMk ⟨r, (mem_nativeComponentFinset_iff.mp hr2).1⟩ :=
            (mem_nativeComponentFinset_iff.mp hr2).2.symm
          exact hcond.1 (mem_nativeComponentFinset_iff.mpr
            ⟨replicaBlockComponent_subset_self Finset.Subset.rfl hs, h2.trans h1.symm⟩)
        · exact Finset.disjoint_empty_right _
      have hdisjPair : (R.attach : Set {x // x ∈ R}).PairwiseDisjoint (fun s => f s.1 s.2) := by
        rintro ⟨s1, hs1⟩ _ ⟨s2, hs2⟩ _ hne
        dsimp [Function.onFun, f]
        split_ifs with h1 h2
        · have hcomp_ne : compOf s1 hs1 ≠ compOf s2 hs2 := by
            intro heq
            rcases lt_trichotomy (ord s1) (ord s2) with hlt | heqOrd | hgt
            · exact h2.2 s1 hs1 hs1 hlt heq
            · exact hne (Subtype.ext (ord.injective heqOrd))
            · exact h1.2 s2 hs2 hs2 hgt heq.symm
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          have hc1 := (mem_nativeComponentFinset_iff.mp hr1).2
          have hc2 := (mem_nativeComponentFinset_iff.mp hr2).2
          exact hcomp_ne (by dsimp [compOf]; rw [← hc1, hc2])
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
      dsimp [assemble]
      rw [Finset.card_union_of_disjoint hdisjγ0, Finset.card_biUnion hdisjPair]
    refine Finset.mem_image.mpr ⟨(γ0, f), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hγ0_marked, hf_mem⟩, hcardEq⟩, hass⟩
  have hK1 : (∑ C ∈ K, b ^ C.card) ≤ ∑ C ∈ GoodDomain.image assemble, b ^ C.card :=
    Finset.sum_le_sum_of_subset_of_nonneg hKcover fun _ _ _ => pow_nonneg hb0 _
  have hK2 : (∑ C ∈ GoodDomain.image assemble, b ^ C.card) ≤
      ∑ x ∈ GoodDomain, b ^ (assemble x).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := GoodDomain) (t := GoodDomain.image assemble)
      (fun x hx => Finset.mem_image_of_mem _ hx) (fun x => b ^ (assemble x).card)]
    refine Finset.sum_le_sum fun C hC => ?_
    obtain ⟨x0, hx0, hx0Eq⟩ := Finset.mem_image.mp hC
    have hsingle : b ^ C.card = b ^ (assemble x0).card := by rw [hx0Eq]
    have hx0fib : x0 ∈ GoodDomain.filter (fun x => assemble x = C) :=
      Finset.mem_filter.mpr ⟨hx0, hx0Eq⟩
    exact hsingle.symm ▸ Finset.single_le_sum (f := fun x => b ^ (assemble x).card)
      (fun x _ => pow_nonneg hb0 _) hx0fib
  have hK3 : (∑ x ∈ GoodDomain, b ^ (assemble x).card) =
      ∑ x ∈ GoodDomain, b ^ x.1.card * ∏ s ∈ R.attach, b ^ (x.2 s.1 s.2).card := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, pow_add, Finset.prod_pow_eq_pow_sum]
  have hK4 : (∑ x ∈ GoodDomain, b ^ x.1.card * ∏ s ∈ R.attach, b ^ (x.2 s.1 s.2).card) ≤
      ∑ x ∈ Domain, b ^ x.1.card * ∏ s ∈ R.attach, b ^ (x.2 s.1 s.2).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      mul_nonneg (pow_nonneg hb0 _) (Finset.prod_nonneg fun _ _ => pow_nonneg hb0 _)
  have hDomainProd :
      (∑ x ∈ Domain, b ^ x.1.card * ∏ s ∈ R.attach, b ^ (x.2 s.1 s.2).card) =
        (∑ γ0 ∈ MarkedAll, b ^ γ0.card) *
          ∏ r0 ∈ R, ∑ γ ∈ RootedPlusEmpty r0, b ^ γ.card := by
    dsimp [Domain]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.prod_sum R RootedPlusEmpty (fun _ γ => b ^ γ.card)]
  exact (hK1.trans (hK2.trans (hK3 ▸ hK4))).trans hDomainProd.le

/-- Uniform-in-volume amplitude for finite-support bounded cylinder observable clustering. -/
def compactGroupFiniteSupportAmplitude
    (β KF KG : ℝ) (kF kG kU : ℕ) : ℝ :=
  (2 * KF * KG * (kF : ℝ) * (kG : ℝ) * nativeSmallBetaRatio β) /
    ((Real.exp (β * 2) - 1) ^ kU * (1 - nativeSmallBetaRatio β) ^ (kU + 1))

theorem compactGroupFiniteSupportAmplitude_nonneg
    {β KF KG : ℝ} (hβ : 0 < β) (hsmall : nativeSmallBetaRatio β ≤ 1 / 5)
    (hKF : 0 ≤ KF) (hKG : 0 ≤ KG) (kF kG kU : ℕ) :
    0 ≤ compactGroupFiniteSupportAmplitude β KF KG kF kG kU := by
  unfold compactGroupFiniteSupportAmplitude
  have ha : 0 < Real.exp (β * 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hr : 0 < nativeSmallBetaRatio β := nativeSmallBetaRatio_pos hβ
  have hden : 0 < 1 - nativeSmallBetaRatio β := by linarith
  positivity

theorem compactGroupFiniteSupportAmplitude_mono
    {β KF KG : ℝ} (hβ : 0 < β) (hsmall : nativeSmallBetaRatio β ≤ 1 / 5)
    (hKF : 0 ≤ KF) (hKG : 0 ≤ KG)
    {kF kF' kG kG' kU kU' : ℕ}
    (hkF : kF ≤ kF') (hkG : kG ≤ kG') (hkU : kU ≤ kU') :
    compactGroupFiniteSupportAmplitude β KF KG kF kG kU ≤
      compactGroupFiniteSupportAmplitude β KF KG kF' kG' kU' := by
  unfold compactGroupFiniteSupportAmplitude
  have ha_pos : 0 < Real.exp (β * 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hr_pos : 0 < nativeSmallBetaRatio β := nativeSmallBetaRatio_pos hβ
  have hden_pos : 0 < 1 - nativeSmallBetaRatio β := by linarith
  have ha_le : Real.exp (β * 2) - 1 ≤ 1 := by
    have hexp1028 : 1 ≤ Real.exp (1028 * β) := Real.one_le_exp (by positivity)
    have h1 : (257 : ℝ) ^ 2 * 4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1) ≤ 1 / 5 := by
      simpa [nativeSmallBetaRatio, mul_assoc] using hsmall
    nlinarith [hexp1028, ha_pos]
  have hden_le : 1 - nativeSmallBetaRatio β ≤ 1 := by linarith
  have hnum :
      2 * KF * KG * (kF : ℝ) * (kG : ℝ) * nativeSmallBetaRatio β ≤
        2 * KF * KG * (kF' : ℝ) * (kG' : ℝ) * nativeSmallBetaRatio β := by
    have hkF' : (kF : ℝ) ≤ (kF' : ℝ) := by exact_mod_cast hkF
    have hkG' : (kG : ℝ) ≤ (kG' : ℝ) := by exact_mod_cast hkG
    gcongr
  have hden :
      (Real.exp (β * 2) - 1) ^ kU' * (1 - nativeSmallBetaRatio β) ^ (kU' + 1) ≤
        (Real.exp (β * 2) - 1) ^ kU * (1 - nativeSmallBetaRatio β) ^ (kU + 1) := by
    exact mul_le_mul
      (pow_le_pow_of_le_one ha_pos.le ha_le hkU)
      (pow_le_pow_of_le_one hden_pos.le hden_le (Nat.add_le_add_right hkU 1))
      (by positivity) (by positivity)
  have hden_pos1 :
      0 < (Real.exp (β * 2) - 1) ^ kU * (1 - nativeSmallBetaRatio β) ^ (kU + 1) := by
    positivity
  have hden_pos' :
      0 < (Real.exp (β * 2) - 1) ^ kU' * (1 - nativeSmallBetaRatio β) ^ (kU' + 1) := by
    positivity
  rw [div_le_div_iff₀ hden_pos1 hden_pos']
  exact mul_le_mul hnum hden (by positivity) (by positivity)

/-- Unconditional uniform-in-volume small-`β` exponential clustering for arbitrary bounded
measurable observables `F, G : M.Links L → ℝ` supported on nonempty finite plaquette sets
`PF, PG ⊆ nativePlaquetteSet L` separated in periodic time by at least `d : ℕ`. -/
theorem compactGroup_finite_support_small_beta_clustering {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 < β) (hsmall : nativeSmallBetaRatio β ≤ 1 / 5)
    (F G : M.Links L → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    {KF KG : ℝ} (hKF : 0 ≤ KF) (hKG : 0 ≤ KG)
    (hFB : ∀ u, |F u| ≤ KF) (hGB : ∀ u, |G u| ≤ KG)
    (PF PG : Finset (NativePlaquetteIndex L))
    (hPFsub : PF ⊆ nativePlaquetteSet L) (hPGsub : PG ⊆ nativePlaquetteSet L)
    (hFsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PF, u z.1 z.2 = v z.1 z.2) → F u = F v)
    (hGsupp : ∀ u v, (∀ z ∈ nativeReplicaLinkSupport PG, u z.1 z.2 = v z.1 z.2) → G u = G v)
    (d : ℕ)
    (hd : ∀ p ∈ PF, ∀ q ∈ PG, d ≤ nativePeriodicTimeDistance L (ZMod.val (q.1 0 - p.1 0))) :
    |M.funCovariance L β hβ.le F G| ≤
      compactGroupFiniteSupportAmplitude β KF KG PF.card PG.card (PF ∪ PG).card *
        Real.exp (-nativeSmallBetaMassRate β * (d : ℝ)) := by
  let R := PF ∪ PG
  let K : Finset (Finset (NativePlaquetteIndex L)) :=
    (setConnectedClusters PF PG).image (fun x => replicaBlockComponent x.1 x.2 R R)
  have hZ : 0 < 2 * (M.partition L β) ^ 2 := by
    have hp := M.partition_pos L β hβ.le; positivity
  have hExp :
      M.funCovariance L β hβ.le F G =
        ∑ C ∈ K, ∑ x ∈ setComponentFiber PF PG C,
          (∫ uv : M.Links L × M.Links L,
            M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure) /
          (2 * (M.partition L β) ^ 2) := by
    have hconn := M.two_replica_fun_connected_mayer_expansion L β hβ.le F G hFm hGm
      hKF hKG hFB hGB PF PG hFsupp hGsupp
    let D : ℝ := 2 * (M.partition L β) ^ 2
    have hD : D ≠ 0 := hZ.ne'
    have hsum :
        M.funCovariance L β hβ.le F G =
          ∑ x ∈ setConnectedClusters PF PG,
            (∫ uv : M.Links L × M.Links L,
              M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure) /
            (2 * (M.partition L β) ^ 2) := by
      calc
        M.funCovariance L β hβ.le F G =
            (D * M.funCovariance L β hβ.le F G) / D := by field_simp [hD]
        _ = (∑ x ∈ setConnectedClusters PF PG,
              ∫ uv : M.Links L × M.Links L,
                M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure) / D := by
            rw [show D = 2 * (M.partition L β) ^ 2 by rfl, hconn]; rfl
        _ = _ := by rw [Finset.sum_div]
    rw [hsum]
    exact (Finset.sum_fiberwise_of_maps_to (s := setConnectedClusters PF PG) (t := K)
      (fun x hx => Finset.mem_image_of_mem _ hx)
      (fun x => (∫ uv, M.funReplicaMayerIntegrand β F G x.1 x.2 uv ∂M.replicaHaarPairMeasure) /
        (2 * (M.partition L β) ^ 2))).symm
  let a : ℝ := Real.exp (β * 2) - 1
  let b : ℝ := 4 * Real.exp (1028 * β) * a
  let r : ℝ := nativeSmallBetaRatio β
  have ha_pos : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hb_nonneg : 0 ≤ b := by positivity
  have hr_pos : 0 < r := nativeSmallBetaRatio_pos hβ
  have hr_lt_one : r < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hden : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have ha1 : Real.exp (|β| * 2) - 1 ≤ 1 := by
    have hexp1028 : 1 ≤ Real.exp (1028 * β) := Real.one_le_exp (by positivity)
    have h1 : (257 : ℝ) ^ 2 * 4 * Real.exp (1028 * β) * a ≤ 1 / 5 := by
      simpa [r, nativeSmallBetaRatio, a, mul_assoc] using hsmall
    rw [abs_of_nonneg hβ.le]
    nlinarith [hexp1028, ha_pos]
  have hpoint :
      |M.funCovariance L β hβ.le F G| ≤
        (2 * KF * KG / a ^ R.card) * ∑ C ∈ K, b ^ C.card := by
    rw [hExp, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C hC => ?_)
    have hloc := M.setComponentFiber_abs_sum_le_geometric_charge β hβ F G hFm hGm hKF hKG hFB hGB
      PF PG C hPFsub hPGsub hFsupp hGsupp hC ha1
    simpa [a, b, abs_of_nonneg hβ.le] using hloc
  let MarkedAll : Finset (Finset (NativePlaquetteIndex L)) :=
    (PF ×ˢ PG).biUnion (fun pq => nativeConnectedMarkedPolymers L pq.1 pq.2)
  let RootedPlusEmpty (x : NativePlaquetteIndex L) : Finset (Finset (NativePlaquetteIndex L)) :=
    insert ∅ (nativeConnectedRootedPolymers L x)
  have hhr_eq : (257 : ℝ) ^ 2 * b = r := by
    dsimp [r, nativeSmallBetaRatio, b, a]
  have hKsum_le := setClusterCover_power_sum_le b hb_nonneg PF PG hPFsub hPGsub
  have hMarkedBound :
      (∑ γ0 ∈ MarkedAll, b ^ γ0.card) ≤
        (PF.card : ℝ) * (PG.card : ℝ) * (r ^ (d + 1) / (1 - r)) :=
    markedAll_power_sum_le β b hb_nonneg (by simpa [hhr_eq] using hr_lt_one) hhr_eq PF PG d hd
  have hProdBound :
      (∏ r0 ∈ R, ∑ γ ∈ RootedPlusEmpty r0, b ^ γ.card) ≤ (1 / (1 - r)) ^ R.card := by
    have hterm : ∀ r0 ∈ R, (∑ γ ∈ RootedPlusEmpty r0, b ^ γ.card) ≤ 1 / (1 - r) :=
      fun r0 _ => rootedPlusEmpty_power_sum_le b hb_nonneg (by simpa [hhr_eq] using hr_lt_one) r0
    calc
      (∏ r0 ∈ R, ∑ γ ∈ RootedPlusEmpty r0, b ^ γ.card) ≤ ∏ _r0 ∈ R, (1 / (1 - r)) :=
        Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hb_nonneg _) hterm
      _ = (1 / (1 - r)) ^ R.card := Finset.prod_const _
  calc
    |M.funCovariance L β hβ.le F G| ≤
        (2 * KF * KG / a ^ R.card) * ∑ C ∈ K, b ^ C.card := hpoint
    _ ≤ (2 * KF * KG / a ^ R.card) *
        ((∑ γ0 ∈ MarkedAll, b ^ γ0.card) * ∏ r0 ∈ R, ∑ γ ∈ RootedPlusEmpty r0, b ^ γ.card) :=
      mul_le_mul_of_nonneg_left hKsum_le (by positivity)
    _ ≤ (2 * KF * KG / a ^ R.card) *
        (((PF.card : ℝ) * (PG.card : ℝ) * (r ^ (d + 1) / (1 - r))) * (1 / (1 - r)) ^ R.card) := by
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul hMarkedBound hProdBound
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hb_nonneg _)
          (by positivity)) (by positivity)
    _ = compactGroupFiniteSupportAmplitude β KF KG PF.card PG.card R.card *
        Real.exp (-nativeSmallBetaMassRate β * (d : ℝ)) := by
      rw [← nativeSmallBetaRatio_pow_eq_exp hβ d]
      unfold compactGroupFiniteSupportAmplitude
      change (2 * KF * KG / a ^ R.card) *
          ((PF.card : ℝ) * (PG.card : ℝ) * (r ^ (d + 1) / (1 - r)) * (1 / (1 - r)) ^ R.card) =
        (2 * KF * KG * (PF.card : ℝ) * (PG.card : ℝ) * r) /
          (a ^ R.card * (1 - r) ^ (R.card + 1)) * r ^ d
      rw [pow_succ' r d, pow_succ' (1 - r) R.card, one_div, inv_pow]
      field_simp [ha_pos.ne', hden.ne']

end CompactGroupWilsonModel

end

end RequestProject.YangMills
