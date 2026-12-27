import YangMills.NativeSU2WilsonPolymerCovariance
import YangMills.NativeSU2WilsonMarkedLocalization
import YangMills.NativeSU2WilsonPeriodicHalfRate
import YangMills.NativeSU2WilsonReplicaSwap

/-!
# Native SU(2) Wilson connected-cluster covariance consumer

The first theorem below is the exact two-replica identity for the native Gibbs
probability.  The finite-volume decay theorem is deliberately stated with the
connected-cluster expansion as an explicit hypothesis: the imported native
modules prove the Mayer activity bound, marked localization, and the geometric
half-rate sum, but do not contain the measure-preserving component-swap
construction needed to derive that expansion from the double Mayer sum.

The Wilson/Haar calibration is inherited from K. Wilson, *Confinement of
quarks*, Phys. Rev. D 10 (1974), DOI: 10.1103/PhysRevD.10.2445.  The replica
identity and the conditional cluster-decay consumers are DASHI reconstructions;
the connected-cluster representation remains an explicit mathematical input
until its component-swap proof is added.
-/

namespace RequestProject.YangMills

open MeasureTheory
noncomputable section
open Classical

/-! ## Two-replica Mayer bookkeeping

The definitions in this section are DASHI bookkeeping surfaces for the exact
finite-volume two-replica expansion.  The Wilson/Haar calibration is inherited
from K. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974),
DOI: 10.1103/PhysRevD.10.2445, and Balaban (1988), DOI:
10.1007/BF01217741.  The component involution and cancellation below are new
DASHI reconstructions on the native finite carrier.
-/

def nativeReplicaPlaquetteUnion
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) : Finset (NativePlaquetteIndex L) :=
  Su ∪ Sv ∪ {p, q}

noncomputable def nativeReplicaLinkSupport
    {L : ℕ} (C : Finset (NativePlaquetteIndex L)) :
    Finset (NativeTorusSite L × Fin 4) :=
  C.biUnion nativePlaquetteSupport

noncomputable def nativeLinksSwapEquiv {L : ℕ}
    (M : Finset (NativeTorusSite L × Fin 4)) :
    (NativeLinks L × NativeLinks L) ≃ᵐ (NativeLinks L × NativeLinks L) where
  toFun := nativeLinksSwap M
  invFun := nativeLinksSwap M
  left_inv := nativeLinksSwap_involutive M
  right_inv := nativeLinksSwap_involutive M
  measurable_toFun := nativeLinksSwap_measurable M
  measurable_invFun := nativeLinksSwap_measurable M

def nativeReplicaPairConnected
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) : Prop :=
  let T := nativeReplicaPlaquetteUnion Su Sv p q
  (nativePlaquetteGraph T).Reachable
    ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩
    ⟨q, by simp [T, nativeReplicaPlaquetteUnion]⟩

def nativeReplicaPairDisconnected
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) : Prop :=
  ¬ nativeReplicaPairConnected Su Sv p q

noncomputable def nativeReplicaMarkedComponent
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) : Finset (NativePlaquetteIndex L) := by
  classical
  let T := nativeReplicaPlaquetteUnion Su Sv p q
  exact nativeComponentFinset T
    ((nativePlaquetteGraph T).connectedComponentMk
      ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩)

def nativeReplicaComponentSwap
    {L : ℕ} (Su Sv C : Finset (NativePlaquetteIndex L)) :
    Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) :=
  ((Su \ C) ∪ (Sv ∩ C), (Sv \ C) ∪ (Su ∩ C))

theorem nativeReplicaComponentSwap_involutive
    {L : ℕ} (Su Sv C : Finset (NativePlaquetteIndex L)) :
    nativeReplicaComponentSwap
        (nativeReplicaComponentSwap Su Sv C).1
        (nativeReplicaComponentSwap Su Sv C).2 C = (Su, Sv) := by
  ext r <;> simp [nativeReplicaComponentSwap] <;> tauto

theorem nativeReplicaMarkedComponent_subset_union
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) :
    nativeReplicaMarkedComponent Su Sv p q ⊆
      nativeReplicaPlaquetteUnion Su Sv p q := by
  apply nativeComponentFinset_subset

theorem nativeReplicaMarkedComponent_mem
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) :
    p ∈ nativeReplicaMarkedComponent Su Sv p q := by
  apply mem_nativeComponentFinset_iff.mpr
  refine ⟨by simp [nativeReplicaMarkedComponent, nativeReplicaPlaquetteUnion], rfl⟩

theorem nativeReplicaMarkedComponent_q_not_mem_of_disconnected
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L)
    (hdisc : nativeReplicaPairDisconnected Su Sv p q) :
    q ∉ nativeReplicaMarkedComponent Su Sv p q := by
  intro hq
  obtain ⟨hqT, hqc⟩ := mem_nativeComponentFinset_iff.mp hq
  have hpc :
      (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).connectedComponentMk
          ⟨p, by simp [nativeReplicaPlaquetteUnion]⟩ =
        (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).connectedComponentMk
          ⟨q, hqT⟩ := by
    exact hqc.symm
  apply hdisc
  change (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).Reachable
    ⟨p, by simp [nativeReplicaPlaquetteUnion]⟩ ⟨q, by simp [nativeReplicaPlaquetteUnion]⟩
  rw [← SimpleGraph.ConnectedComponent.eq]
  exact hpc

theorem nativeReplicaMarkedComponent_support_disjoint_q_of_disconnected
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L)
    (hdisc : nativeReplicaPairDisconnected Su Sv p q) :
    Disjoint (nativePlaquetteSupport q)
      (nativeReplicaLinkSupport (nativeReplicaMarkedComponent Su Sv p q)) := by
  rw [Finset.disjoint_left]
  intro e hqe hCe
  obtain ⟨r, hrC, her⟩ := Finset.mem_biUnion.mp hCe
  have hrT : r ∈ nativeReplicaPlaquetteUnion Su Sv p q :=
    nativeReplicaMarkedComponent_subset_union Su Sv p q hrC
  have hqr : nativePlaquetteIncompatible q r :=
    ⟨e, Finset.mem_inter.mpr ⟨hqe, her⟩⟩
  have hqT : q ∈ nativeReplicaPlaquetteUnion Su Sv p q := by
    simp [nativeReplicaPlaquetteUnion]
  have hrMarked : r ∈ nativeReplicaMarkedComponent Su Sv p q := hrC
  have hcompR := (mem_nativeComponentFinset_iff.mp hrMarked).2
  have hne : q ≠ r := by
    intro hqrEq
    subst r
    apply hdisc
    change (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).Reachable
      ⟨p, by simp [nativeReplicaPlaquetteUnion]⟩ ⟨q, hqT⟩
    rw [← SimpleGraph.ConnectedComponent.eq]
    exact hcompR.symm
  have hqComp :
      (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).connectedComponentMk
          ⟨q, hqT⟩ =
        (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).connectedComponentMk
          ⟨r, hrT⟩ := by
    rw [SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.Adj.reachable
      ⟨fun h => hne (congrArg Subtype.val h), hqr⟩
  have hcompQ :
      (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).connectedComponentMk
          ⟨q, hqT⟩ =
        (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).connectedComponentMk
          ⟨p, by simp [nativeReplicaPlaquetteUnion]⟩ := by
    exact hqComp.trans hcompR
  apply hdisc
  change (nativePlaquetteGraph (nativeReplicaPlaquetteUnion Su Sv p q)).Reachable
    ⟨p, by simp [nativeReplicaPlaquetteUnion]⟩ ⟨q, by simp [nativeReplicaPlaquetteUnion]⟩
  rw [← SimpleGraph.ConnectedComponent.eq]
  exact hcompQ.symm

theorem nativeReplica_component_support_disjoint_of_not_mem
    {L : ℕ} (C T : Finset (NativePlaquetteIndex L))
    (c₀ : NativePlaquetteIndex L) (hc₀ : c₀ ∈ C)
    (hc₀T : c₀ ∈ T)
    (hC : C = nativeComponentFinset T
      ((nativePlaquetteGraph T).connectedComponentMk ⟨c₀, hc₀T⟩)) :
    ∀ r ∈ T, r ∉ C →
      Disjoint (nativePlaquetteSupport r) (nativeReplicaLinkSupport C) := by
  intro r hrT hrC
  rw [Finset.disjoint_left]
  intro e her heC
  obtain ⟨c, hcC, hec⟩ := Finset.mem_biUnion.mp heC
  have hcC' : c ∈ nativeComponentFinset T
      ((nativePlaquetteGraph T).connectedComponentMk ⟨c₀, hc₀T⟩) := by
    rw [← hC]
    exact hcC
  have hcT : c ∈ T := nativeComponentFinset_subset _ hcC'
  have hrc : nativePlaquetteIncompatible r c :=
    ⟨e, Finset.mem_inter.mpr ⟨her, hec⟩⟩
  have hne : r ≠ c := by
    intro h
    apply hrC
    rw [h]
    exact hcC
  have hadj : (nativePlaquetteGraph T).Adj ⟨r, hrT⟩ ⟨c, hcT⟩ :=
    ⟨fun h => hne (congrArg Subtype.val h), hrc⟩
  have hcomp :
      (nativePlaquetteGraph T).connectedComponentMk ⟨r, hrT⟩ =
        (nativePlaquetteGraph T).connectedComponentMk ⟨c, hcT⟩ := by
    rw [SimpleGraph.ConnectedComponent.eq]
    exact hadj.reachable
  have hccomp :
      (nativePlaquetteGraph T).connectedComponentMk ⟨c, hcT⟩ =
        (nativePlaquetteGraph T).connectedComponentMk ⟨c₀, hc₀T⟩ := by
    exact (mem_nativeComponentFinset_iff.mp hcC').2
  have hrmem : r ∈ C := by
    rw [hC]
    exact mem_nativeComponentFinset_iff.mpr ⟨hrT, hcomp.trans hccomp⟩
  exact hrC hrmem

theorem nativeReplica_marked_component_support_disjoint_of_not_mem
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q r : NativePlaquetteIndex L)
    (hrT : r ∈ nativeReplicaPlaquetteUnion Su Sv p q)
    (hrC : r ∉ nativeReplicaMarkedComponent Su Sv p q) :
    Disjoint (nativePlaquetteSupport r)
      (nativeReplicaLinkSupport (nativeReplicaMarkedComponent Su Sv p q)) := by
  exact nativeReplica_component_support_disjoint_of_not_mem
    (nativeReplicaMarkedComponent Su Sv p q)
    (nativeReplicaPlaquetteUnion Su Sv p q) p
    (nativeReplicaMarkedComponent_mem Su Sv p q)
    (by simp [nativeReplicaPlaquetteUnion])
    (by rfl) r hrT hrC

theorem nativeReplica_observable_swap
    {L : ℕ} [NeZero L] (p q : NativePlaquetteIndex L)
    (C : Finset (NativePlaquetteIndex L))
    (hpC : p ∈ C)
    (hqd : Disjoint (nativePlaquetteSupport q)
      (nativeReplicaLinkSupport C))
    (uv : NativeLinks L × NativeLinks L) :
    ((nativeWilsonCMP116Observable p) (nativeLinksSwap
      (nativeReplicaLinkSupport C) uv).1 -
      (nativeWilsonCMP116Observable p) (nativeLinksSwap
        (nativeReplicaLinkSupport C) uv).2) =
      -((nativeWilsonCMP116Observable p) uv.1 -
        (nativeWilsonCMP116Observable p) uv.2) ∧
    ((nativeWilsonCMP116Observable q) (nativeLinksSwap
      (nativeReplicaLinkSupport C) uv).1 -
      (nativeWilsonCMP116Observable q) (nativeLinksSwap
        (nativeReplicaLinkSupport C) uv).2) =
      ((nativeWilsonCMP116Observable q) uv.1 -
        (nativeWilsonCMP116Observable q) uv.2) := by
  have hpSub : nativePlaquetteSupport p ⊆ nativeReplicaLinkSupport C := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨p, hpC, he⟩
  have hp1 :
      (nativeWilsonCMP116Observable p)
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1 =
        (nativeWilsonCMP116Observable p) uv.2 := by
    apply native_wilson_plaquette_observable_congr_of_agree_on_support p
    intro x μ hxp
    have hm : (x, μ) ∈ nativeReplicaLinkSupport C :=
      Finset.mem_biUnion.mpr ⟨p, hpC, hxp⟩
    unfold nativeLinksSwap
    change (if (x, μ) ∈ nativeReplicaLinkSupport C then uv.2 x μ else uv.1 x μ) = uv.2 x μ
    rw [if_pos hm]
  have hp2 :
      (nativeWilsonCMP116Observable p)
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2 =
        (nativeWilsonCMP116Observable p) uv.1 := by
    apply native_wilson_plaquette_observable_congr_of_agree_on_support p
    intro x μ hxp
    have hm : (x, μ) ∈ nativeReplicaLinkSupport C :=
      Finset.mem_biUnion.mpr ⟨p, hpC, hxp⟩
    unfold nativeLinksSwap
    change (if (x, μ) ∈ nativeReplicaLinkSupport C then uv.1 x μ else uv.2 x μ) = uv.1 x μ
    rw [if_pos hm]
  have hq1 :
      (nativeWilsonCMP116Observable q)
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1 =
        (nativeWilsonCMP116Observable q) uv.1 := by
    apply native_wilson_plaquette_observable_congr_of_agree_on_support q
    intro x μ hq
    have hnot : (x, μ) ∉ nativeReplicaLinkSupport C := by
      intro hmem
      exact Finset.disjoint_left.mp hqd hq hmem
    unfold nativeLinksSwap
    change (if (x, μ) ∈ nativeReplicaLinkSupport C then uv.2 x μ else uv.1 x μ) = uv.1 x μ
    rw [if_neg hnot]
  have hq2 :
      (nativeWilsonCMP116Observable q)
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2 =
        (nativeWilsonCMP116Observable q) uv.2 := by
    apply native_wilson_plaquette_observable_congr_of_agree_on_support q
    intro x μ hq
    have hnot : (x, μ) ∉ nativeReplicaLinkSupport C := by
      intro hmem
      exact Finset.disjoint_left.mp hqd hq hmem
    unfold nativeLinksSwap
    change (if (x, μ) ∈ nativeReplicaLinkSupport C then uv.1 x μ else uv.2 x μ) = uv.2 x μ
    rw [if_neg hnot]
  constructor
  · rw [hp1, hp2]
    ring
  · rw [hq1, hq2]

theorem nativeReplica_mayer_product_swap
    {L : ℕ} [NeZero L] (β : ℝ)
    (Su Sv C : Finset (NativePlaquetteIndex L))
    (T : Finset (NativePlaquetteIndex L))
    (hSu : Su ⊆ T) (hSv : Sv ⊆ T) (hC : C ⊆ T)
    (hc : C.Nonempty)
    (hCcomponent : ∀ r ∈ T, r ∉ C →
      Disjoint (nativePlaquetteSupport r)
        (nativeReplicaLinkSupport C))
    (uv : NativeLinks L × NativeLinks L) :
    (∏ r ∈ (nativeReplicaComponentSwap Su Sv C).1,
        nativeWilsonMayerActivity L β r
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1) *
      (∏ r ∈ (nativeReplicaComponentSwap Su Sv C).2,
        nativeWilsonMayerActivity L β r
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2) =
    (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
      (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) := by
  classical
  have hpartS : ∀ S : Finset (NativePlaquetteIndex L),
      (S \ C) ∪ (S ∩ C) = S := by
    intro S
    ext r
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisjS : ∀ S : Finset (NativePlaquetteIndex L),
      Disjoint (S \ C) (S ∩ C) := by
    intro S
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_sdiff.mp hr1).2 (Finset.mem_inter.mp hr2).2
  have houtside : ∀ S : Finset (NativePlaquetteIndex L), S ⊆ T →
      (∏ r ∈ S \ C, nativeWilsonMayerActivity L β r
        (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1) =
      ∏ r ∈ S \ C, nativeWilsonMayerActivity L β r uv.1 := by
    intro S hS
    apply native_mayer_product_congr_of_agree_on_support β (S \ C)
    intro x μ hxm
    obtain ⟨r, hrS, hxr⟩ := Finset.mem_biUnion.mp hxm
    have hrT : r ∈ T := hS (Finset.mem_sdiff.mp hrS).1
    have hdis := hCcomponent r hrT (Finset.mem_sdiff.mp hrS).2
    have hnot : (x, μ) ∉ nativeReplicaLinkSupport C := by
      intro hmem
      exact Finset.disjoint_left.mp hdis hxr hmem
    unfold nativeLinksSwap
    change (if (x, μ) ∈ nativeReplicaLinkSupport C then uv.2 x μ else uv.1 x μ) = uv.1 x μ
    rw [if_neg hnot]
  have houtside' : ∀ S : Finset (NativePlaquetteIndex L), S ⊆ T →
      (∏ r ∈ S \ C, nativeWilsonMayerActivity L β r
        (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2) =
      ∏ r ∈ S \ C, nativeWilsonMayerActivity L β r uv.2 := by
    intro S hS
    apply native_mayer_product_congr_of_agree_on_support β (S \ C)
    intro x μ hxm
    obtain ⟨r, hrS, hxr⟩ := Finset.mem_biUnion.mp hxm
    have hrT : r ∈ T := hS (Finset.mem_sdiff.mp hrS).1
    have hdis := hCcomponent r hrT (Finset.mem_sdiff.mp hrS).2
    have hnot : (x, μ) ∉ nativeReplicaLinkSupport C := by
      intro hmem
      exact Finset.disjoint_left.mp hdis hxr hmem
    unfold nativeLinksSwap
    change (if (x, μ) ∈ nativeReplicaLinkSupport C then uv.1 x μ else uv.2 x μ) = uv.2 x μ
    rw [if_neg hnot]
  have hinswap : ∀ S : Finset (NativePlaquetteIndex L),
      (∏ r ∈ S ∩ C, nativeWilsonMayerActivity L β r
        (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1) =
      ∏ r ∈ S ∩ C, nativeWilsonMayerActivity L β r uv.2 := by
    intro S
    apply native_mayer_product_congr_of_agree_on_support β (S ∩ C)
    intro x μ hxm
    obtain ⟨r, hrS, hxr⟩ := Finset.mem_biUnion.mp hxm
    unfold nativeLinksSwap
    change (if (x, μ) ∈ nativeReplicaLinkSupport C then uv.2 x μ else uv.1 x μ) = uv.2 x μ
    have hm : (x, μ) ∈ nativeReplicaLinkSupport C :=
      Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hrS).2, hxr⟩
    rw [if_pos hm]
  have hinswap' : ∀ S : Finset (NativePlaquetteIndex L),
      (∏ r ∈ S ∩ C, nativeWilsonMayerActivity L β r
        (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2) =
      ∏ r ∈ S ∩ C, nativeWilsonMayerActivity L β r uv.1 := by
    intro S
    apply native_mayer_product_congr_of_agree_on_support β (S ∩ C)
    intro x μ hxm
    obtain ⟨r, hrS, hxr⟩ := Finset.mem_biUnion.mp hxm
    unfold nativeLinksSwap
    change (if (x, μ) ∈ nativeReplicaLinkSupport C then uv.1 x μ else uv.2 x μ) = uv.1 x μ
    have hm : (x, μ) ∈ nativeReplicaLinkSupport C :=
      Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hrS).2, hxr⟩
    rw [if_pos hm]
  rw [show (nativeReplicaComponentSwap Su Sv C).1 = (Su \ C) ∪ (Sv ∩ C) by rfl,
    show (nativeReplicaComponentSwap Su Sv C).2 = (Sv \ C) ∪ (Su ∩ C) by rfl]
  rw [Finset.prod_union (by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_sdiff.mp hr1).2 (Finset.mem_inter.mp hr2).2)]
  rw [Finset.prod_union (by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_sdiff.mp hr1).2 (Finset.mem_inter.mp hr2).2)]
  rw [houtside Su hSu, hinswap Sv, houtside' Sv hSv, hinswap' Su]
  have hSuProd :
      (∏ r ∈ Su \ C, nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r uv.1) =
      ∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1 := by
    rw [← Finset.prod_union (hdisjS Su), hpartS Su]
  have hSvProd :
      (∏ r ∈ Sv \ C, nativeWilsonMayerActivity L β r uv.2) *
        (∏ r ∈ Sv ∩ C, nativeWilsonMayerActivity L β r uv.2) =
      ∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2 := by
    rw [← Finset.prod_union (hdisjS Sv), hpartS Sv]
  calc
    ((∏ r ∈ Su \ C, nativeWilsonMayerActivity L β r uv.1) *
        ∏ r ∈ Sv ∩ C, nativeWilsonMayerActivity L β r uv.2) *
        ((∏ r ∈ Sv \ C, nativeWilsonMayerActivity L β r uv.2) *
        ∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r uv.1) =
      ((∏ r ∈ Su \ C, nativeWilsonMayerActivity L β r uv.1) *
        ∏ r ∈ Su ∩ C, nativeWilsonMayerActivity L β r uv.1) *
        ((∏ r ∈ Sv \ C, nativeWilsonMayerActivity L β r uv.2) *
        ∏ r ∈ Sv ∩ C, nativeWilsonMayerActivity L β r uv.2) := by ring
    _ = (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
        ∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2 := by
      rw [hSuProd, hSvProd]

noncomputable def nativeReplicaMayerIntegrand
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (uv : NativeLinks L × NativeLinks L) : ℝ :=
  ((nativeWilsonCMP116Observable p) uv.1 -
      (nativeWilsonCMP116Observable p) uv.2) *
    ((nativeWilsonCMP116Observable q) uv.1 -
      (nativeWilsonCMP116Observable q) uv.2) *
    (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1) *
    (∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2)

noncomputable def nativeReplicaHaarPairMeasure
    {L : ℕ} [NeZero L] : Measure (NativeLinks L × NativeLinks L) :=
  (((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
    Measure (NativeLinks L)).prod
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
    Measure (NativeLinks L)))

theorem nativeReplicaComponentSwap_union
    {L : ℕ} (Su Sv C : Finset (NativePlaquetteIndex L)) :
    (nativeReplicaComponentSwap Su Sv C).1 ∪
        (nativeReplicaComponentSwap Su Sv C).2 = Su ∪ Sv := by
  ext r
  simp [nativeReplicaComponentSwap]
  tauto

theorem nativeComponentFinset_eq_of_finset_eq
    {L : ℕ} {S T : Finset (NativePlaquetteIndex L)} (hST : S = T)
    (p : NativePlaquetteIndex L) (hpS : p ∈ S) (hpT : p ∈ T) :
    nativeComponentFinset S
        ((nativePlaquetteGraph S).connectedComponentMk ⟨p, hpS⟩) =
      nativeComponentFinset T
        ((nativePlaquetteGraph T).connectedComponentMk ⟨p, hpT⟩) := by
  subst T
  congr

theorem nativePlaquetteGraph_reachable_eq_of_finset_eq
    {L : ℕ} {S T : Finset (NativePlaquetteIndex L)} (hST : S = T)
    (p q : NativePlaquetteIndex L)
    (hpS : p ∈ S) (hqS : q ∈ S) (hpT : p ∈ T) (hqT : q ∈ T) :
    (nativePlaquetteGraph S).Reachable ⟨p, hpS⟩ ⟨q, hqS⟩ ↔
      (nativePlaquetteGraph T).Reachable ⟨p, hpT⟩ ⟨q, hqT⟩ := by
  subst T
  rfl

theorem nativeReplicaComponentSwap_markedComponent_eq
    {L : ℕ} (Su Sv C : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) :
    nativeReplicaMarkedComponent
        (nativeReplicaComponentSwap Su Sv C).1
        (nativeReplicaComponentSwap Su Sv C).2 p q =
      nativeReplicaMarkedComponent Su Sv p q := by
  have hunion :
      nativeReplicaPlaquetteUnion
          (nativeReplicaComponentSwap Su Sv C).1
          (nativeReplicaComponentSwap Su Sv C).2 p q =
        nativeReplicaPlaquetteUnion Su Sv p q := by
    simp only [nativeReplicaPlaquetteUnion]
    rw [nativeReplicaComponentSwap_union]
  unfold nativeReplicaMarkedComponent
  exact nativeComponentFinset_eq_of_finset_eq hunion p
    (by simp [nativeReplicaPlaquetteUnion])
    (by simp [nativeReplicaPlaquetteUnion])

theorem nativeReplicaComponentSwap_connected_iff
    {L : ℕ} (Su Sv C : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L) :
    nativeReplicaPairConnected
        (nativeReplicaComponentSwap Su Sv C).1
        (nativeReplicaComponentSwap Su Sv C).2 p q ↔
      nativeReplicaPairConnected Su Sv p q := by
  have hunion :
      nativeReplicaPlaquetteUnion
          (nativeReplicaComponentSwap Su Sv C).1
          (nativeReplicaComponentSwap Su Sv C).2 p q =
        nativeReplicaPlaquetteUnion Su Sv p q := by
    simp only [nativeReplicaPlaquetteUnion]
    rw [nativeReplicaComponentSwap_union]
  exact nativePlaquetteGraph_reachable_eq_of_finset_eq hunion p q
    (by simp [nativeReplicaPlaquetteUnion])
    (by simp [nativeReplicaPlaquetteUnion])
    (by simp [nativeReplicaPlaquetteUnion])
    (by simp [nativeReplicaPlaquetteUnion])

theorem nativeReplica_mayer_integrand_swap_neg
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hdisc : nativeReplicaPairDisconnected Su Sv p q)
    (uv : NativeLinks L × NativeLinks L) :
    nativeReplicaMayerIntegrand β p q
        (nativeReplicaComponentSwap Su Sv
          (nativeReplicaMarkedComponent Su Sv p q)).1
        (nativeReplicaComponentSwap Su Sv
          (nativeReplicaMarkedComponent Su Sv p q)).2 uv =
      -nativeReplicaMayerIntegrand β p q Su Sv
        (nativeLinksSwap
          (nativeReplicaLinkSupport
            (nativeReplicaMarkedComponent Su Sv p q)) uv) := by
  let C := nativeReplicaMarkedComponent Su Sv p q
  let T := nativeReplicaPlaquetteUnion Su Sv p q
  have hCsub : C ⊆ T := nativeReplicaMarkedComponent_subset_union Su Sv p q
  have hSu : Su ⊆ T := by
    intro r hr
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
  have hSv : Sv ⊆ T := by
    intro r hr
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
  have hCnonempty : C.Nonempty := by
    exact ⟨p, nativeReplicaMarkedComponent_mem Su Sv p q⟩
  have hCcomponent : ∀ r ∈ T, r ∉ C →
      Disjoint (nativePlaquetteSupport r)
        (nativeReplicaLinkSupport C) := by
    intro r hrT hrC
    exact nativeReplica_marked_component_support_disjoint_of_not_mem Su Sv p q r hrT hrC
  have hprod := nativeReplica_mayer_product_swap β Su Sv C T hSu hSv hCsub
    hCnonempty hCcomponent uv
  have hprod' := nativeReplica_mayer_product_swap β Su Sv C T hSu hSv hCsub
    hCnonempty hCcomponent (nativeLinksSwap (nativeReplicaLinkSupport C) uv)
  have hswapInv := nativeLinksSwap_involutive (nativeReplicaLinkSupport C) uv
  have hobs := nativeReplica_observable_swap p q C
    (nativeReplicaMarkedComponent_mem Su Sv p q)
    (nativeReplicaMarkedComponent_support_disjoint_q_of_disconnected Su Sv p q hdisc) uv
  rw [nativeReplicaLinkSupport] at hprod hprod' hswapInv hobs ⊢
  rw [hswapInv] at hprod'
  have hprod'' :
      (∏ r ∈ (nativeReplicaComponentSwap Su Sv C).1,
        nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ (nativeReplicaComponentSwap Su Sv C).2,
          nativeWilsonMayerActivity L β r uv.2) =
      (∏ r ∈ Su, nativeWilsonMayerActivity L β r
        (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2) := by
    exact hprod'
  have hf :
      (nativeWilsonCMP116Observable p) uv.1 -
        (nativeWilsonCMP116Observable p) uv.2 =
      -((nativeWilsonCMP116Observable p)
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1 -
        (nativeWilsonCMP116Observable p)
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2) := by
    have hb :
        (nativeWilsonCMP116Observable p)
            (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1 -
          (nativeWilsonCMP116Observable p)
            (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2 =
        -((nativeWilsonCMP116Observable p) uv.1 -
          (nativeWilsonCMP116Observable p) uv.2) := by
      simpa [nativeReplicaLinkSupport] using hobs.1
    calc
      _ = -(-((nativeWilsonCMP116Observable p)
          uv.1 - (nativeWilsonCMP116Observable p) uv.2)) := by ring
      _ = _ := by rw [hb]
  have hg :
      (nativeWilsonCMP116Observable q) uv.1 -
        (nativeWilsonCMP116Observable q) uv.2 =
      (nativeWilsonCMP116Observable q)
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).1 -
        (nativeWilsonCMP116Observable q)
          (nativeLinksSwap (nativeReplicaLinkSupport C) uv).2 := by
    exact hobs.2.symm
  have hprod''' :
      (∏ r ∈ (nativeReplicaComponentSwap Su Sv
          (nativeReplicaMarkedComponent Su Sv p q)).1,
        nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ (nativeReplicaComponentSwap Su Sv
          (nativeReplicaMarkedComponent Su Sv p q)).2,
          nativeWilsonMayerActivity L β r uv.2) =
      (∏ r ∈ Su, nativeWilsonMayerActivity L β r
        (nativeLinksSwap (nativeReplicaLinkSupport
          (nativeReplicaMarkedComponent Su Sv p q)) uv).1) *
        (∏ r ∈ Sv, nativeWilsonMayerActivity L β r
          (nativeLinksSwap (nativeReplicaLinkSupport
            (nativeReplicaMarkedComponent Su Sv p q)) uv).2) := by
    simpa [C, nativeReplicaLinkSupport] using hprod''
  have hf' := hf
  have hg' := hg
  have hf'' :
      (nativeWilsonCMP116Observable p) uv.1 -
        (nativeWilsonCMP116Observable p) uv.2 =
      -((nativeWilsonCMP116Observable p)
          (nativeLinksSwap (nativeReplicaLinkSupport
            (nativeReplicaMarkedComponent Su Sv p q)) uv).1 -
        (nativeWilsonCMP116Observable p)
          (nativeLinksSwap (nativeReplicaLinkSupport
            (nativeReplicaMarkedComponent Su Sv p q)) uv).2) := by
    simpa [C, nativeReplicaLinkSupport] using hf'
  have hg'' :
      (nativeWilsonCMP116Observable q) uv.1 -
        (nativeWilsonCMP116Observable q) uv.2 =
      (nativeWilsonCMP116Observable q)
          (nativeLinksSwap (nativeReplicaLinkSupport
            (nativeReplicaMarkedComponent Su Sv p q)) uv).1 -
        (nativeWilsonCMP116Observable q)
          (nativeLinksSwap (nativeReplicaLinkSupport
            (nativeReplicaMarkedComponent Su Sv p q)) uv).2 := by
    simpa [C, nativeReplicaLinkSupport] using hg'
  dsimp [nativeReplicaMayerIntegrand]
  calc
    _ = ((∏ r ∈ (nativeReplicaComponentSwap Su Sv
          (nativeReplicaMarkedComponent Su Sv p q)).1,
        nativeWilsonMayerActivity L β r uv.1) *
        (∏ r ∈ (nativeReplicaComponentSwap Su Sv
          (nativeReplicaMarkedComponent Su Sv p q)).2,
          nativeWilsonMayerActivity L β r uv.2)) *
        (((nativeWilsonCMP116Observable p) uv.1 -
            (nativeWilsonCMP116Observable p) uv.2) *
          ((nativeWilsonCMP116Observable q) uv.1 -
            (nativeWilsonCMP116Observable q) uv.2)) := by ring
    _ = _ := by
      rw [hprod''', hf'', hg'']
      simp only [nativeReplicaLinkSupport]
      ring

theorem nativeReplica_mayer_integral_swap_neg
    {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hdisc : nativeReplicaPairDisconnected Su Sv p q) :
    (∫ uv : NativeLinks L × NativeLinks L,
      nativeReplicaMayerIntegrand β p q
        (nativeReplicaComponentSwap Su Sv
          (nativeReplicaMarkedComponent Su Sv p q)).1
        (nativeReplicaComponentSwap Su Sv
          (nativeReplicaMarkedComponent Su Sv p q)).2 uv ∂
        nativeReplicaHaarPairMeasure) =
      -(∫ uv : NativeLinks L × NativeLinks L,
        nativeReplicaMayerIntegrand β p q Su Sv uv ∂
        nativeReplicaHaarPairMeasure) := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let C := nativeReplicaMarkedComponent Su Sv p q
  have hMP := nativeLinksSwap_measurePreserving (L := L)
    (nativeReplicaLinkSupport C)
  have hMP' : MeasurePreserving (nativeLinksSwapEquiv (nativeReplicaLinkSupport C))
      nativeReplicaHaarPairMeasure nativeReplicaHaarPairMeasure := hMP
  have hcomp := hMP'.integral_comp'
    (fun uv => nativeReplicaMayerIntegrand β p q
      (nativeReplicaComponentSwap Su Sv C).1
      (nativeReplicaComponentSwap Su Sv C).2 uv)
  calc
    (∫ uv, nativeReplicaMayerIntegrand β p q
        (nativeReplicaComponentSwap Su Sv C).1
        (nativeReplicaComponentSwap Su Sv C).2 uv ∂μ.prod μ) =
        ∫ uv, nativeReplicaMayerIntegrand β p q
          (nativeReplicaComponentSwap Su Sv C).1
          (nativeReplicaComponentSwap Su Sv C).2
            (nativeLinksSwap (C.biUnion nativePlaquetteSupport) uv) ∂μ.prod μ :=
      hcomp.symm
    _ = -(∫ uv, nativeReplicaMayerIntegrand β p q Su Sv uv ∂μ.prod μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with uv
      have hpt := nativeReplica_mayer_integrand_swap_neg β p q Su Sv hdisc
        (nativeLinksSwap (nativeReplicaLinkSupport C) uv)
      have hinv := nativeLinksSwap_involutive (nativeReplicaLinkSupport C) uv
      dsimp [C] at hpt hinv ⊢
      simp only [nativeReplicaLinkSupport] at hpt ⊢
      simp only [nativeReplicaLinkSupport] at hinv
      rw [hinv] at hpt
      simpa [C, nativeReplicaLinkSupport, hinv] using hpt

theorem native_wilson_two_replica_covariance_identity
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (NativeLinks L) ℝ) :
    2 * nativeWilsonProbabilityCovariance L β hβ f g =
      ∫ x : NativeLinks L × NativeLinks L,
        (f x.1 - f x.2) * (g x.1 - g x.2) ∂
          (((nativeWilsonGibbsProbability L β hβ : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L)).prod
              ((nativeWilsonGibbsProbability L β hβ : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))) := by
  let μ : Measure (NativeLinks L) :=
    ((nativeWilsonGibbsProbability L β hβ : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hf : Integrable (fun x : NativeLinks L => f x) μ :=
    Integrable.of_bound f.measurable.aestronglyMeasurable ‖f‖ <| by
      filter_upwards with x
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hg : Integrable (fun x : NativeLinks L => g x) μ :=
    Integrable.of_bound g.measurable.aestronglyMeasurable ‖g‖ <| by
      filter_upwards with x
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
  have hprod :
      (∫ x : NativeLinks L × NativeLinks L,
        (f x.1 - f x.2) * (g x.1 - g x.2) ∂μ.prod μ) =
      2 * ((∫ x : NativeLinks L, f x * g x ∂μ) -
        (∫ x : NativeLinks L, f x ∂μ) * (∫ x : NativeLinks L, g x ∂μ)) := by
    have hgBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ :=
      Filter.Eventually.of_forall (fun x => g.norm_coe_le_norm x)
    have hfg : Integrable (fun x : NativeLinks L => f x * g x) μ :=
      hf.mul_bdd g.measurable.aestronglyMeasurable hgBound
    have h11 : Integrable (fun x : NativeLinks L × NativeLinks L =>
        f x.1 * g x.1) (μ.prod μ) := hfg.comp_fst μ
    have h12 : Integrable (fun x : NativeLinks L × NativeLinks L =>
        f x.1 * g x.2) (μ.prod μ) := hf.mul_prod hg
    have h21 : Integrable (fun x : NativeLinks L × NativeLinks L =>
        f x.2 * g x.1) (μ.prod μ) := by
      simpa [mul_comm] using hg.mul_prod hf
    have h22 : Integrable (fun x : NativeLinks L × NativeLinks L =>
        f x.2 * g x.2) (μ.prod μ) := hfg.comp_snd μ
    have h1 :
        (∫ x : NativeLinks L × NativeLinks L, f x.1 * g x.1 ∂μ.prod μ) =
        ∫ x : NativeLinks L, f x * g x ∂μ := by
      simpa [hμ.measure_univ] using
        (integral_fun_fst (μ := μ) (ν := μ) (fun x : NativeLinks L => f x * g x))
    have h2 :
        (∫ x : NativeLinks L × NativeLinks L, f x.1 * g x.2 ∂μ.prod μ) =
        (∫ x : NativeLinks L, f x ∂μ) * (∫ x : NativeLinks L, g x ∂μ) := by
      exact integral_prod_mul f g
    have h3 :
        (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.1 ∂μ.prod μ) =
        (∫ x : NativeLinks L, g x ∂μ) * (∫ x : NativeLinks L, f x ∂μ) := by
      simpa [mul_comm] using
        (integral_prod_mul (μ := μ) (ν := μ) g f)
    have h4 :
        (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.2 ∂μ.prod μ) =
        ∫ x : NativeLinks L, f x * g x ∂μ := by
      simpa [hμ.measure_univ] using
        (integral_fun_snd (μ := μ) (ν := μ) (fun x : NativeLinks L => f x * g x))
    calc
      (∫ x : NativeLinks L × NativeLinks L,
          (f x.1 - f x.2) * (g x.1 - g x.2) ∂μ.prod μ) =
          (∫ x : NativeLinks L × NativeLinks L,
            (f x.1 * g x.1) - (f x.1 * g x.2) -
              (f x.2 * g x.1) + (f x.2 * g x.2) ∂μ.prod μ) := by
            congr 1
            funext x
            ring
      _ = ((∫ x : NativeLinks L × NativeLinks L, f x.1 * g x.1 ∂μ.prod μ) -
            (∫ x : NativeLinks L × NativeLinks L, f x.1 * g x.2 ∂μ.prod μ)) -
            (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.1 ∂μ.prod μ) +
            (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.2 ∂μ.prod μ) := by
          calc
            _ = (∫ x : NativeLinks L × NativeLinks L,
                (f x.1 * g x.1 - f x.1 * g x.2) - f x.2 * g x.1 ∂μ.prod μ) +
                (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.2 ∂μ.prod μ) := by
              simpa only [Pi.add_apply, Pi.sub_apply] using
                (integral_add (h11.sub h12 |>.sub h21) h22)
            _ = ((∫ x : NativeLinks L × NativeLinks L,
                f x.1 * g x.1 - f x.1 * g x.2 ∂μ.prod μ) -
                (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.1 ∂μ.prod μ)) +
                (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.2 ∂μ.prod μ) := by
              simpa only [Pi.sub_apply] using
                congrArg (fun z => z + (∫ x : NativeLinks L × NativeLinks L,
                  f x.2 * g x.2 ∂μ.prod μ))
                  (integral_sub (h11.sub h12) h21)
            _ = ((∫ x : NativeLinks L × NativeLinks L, f x.1 * g x.1 ∂μ.prod μ) -
                (∫ x : NativeLinks L × NativeLinks L, f x.1 * g x.2 ∂μ.prod μ)) -
                (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.1 ∂μ.prod μ) +
                (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.2 ∂μ.prod μ) := by
              simpa only [Pi.sub_apply] using
                congrArg (fun z => z - (∫ x : NativeLinks L × NativeLinks L,
                  f x.2 * g x.1 ∂μ.prod μ) +
                  (∫ x : NativeLinks L × NativeLinks L, f x.2 * g x.2 ∂μ.prod μ))
                  (integral_sub h11 h12)
      _ = 2 * ((∫ x : NativeLinks L, f x * g x ∂μ) -
          (∫ x : NativeLinks L, f x ∂μ) * (∫ x : NativeLinks L, g x ∂μ)) := by
        rw [h1, h2, h3, h4]
        ring
  change 2 * nativeWilsonProbabilityCovariance L β hβ f g = _
  unfold nativeWilsonProbabilityCovariance
  change 2 * ((∫ x : NativeLinks L, (f * g) x ∂μ) -
      (∫ x : NativeLinks L, f x ∂μ) * (∫ x : NativeLinks L, g x ∂μ)) = _
  rw [show (fun x : NativeLinks L => (f * g) x) = (fun x => f x * g x) by
    funext x; rfl]
  rw [← hprod]

theorem native_wilson_two_replica_mayer_expansion
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L) :
    2 * (nativeWilsonPartition L β)^2 *
        nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable p)
          (nativeWilsonCMP116Observable q) =
      ∑ Su ∈ (nativePlaquetteSet L).powerset,
        ∑ Sv ∈ (nativePlaquetteSet L).powerset,
          ∫ uv : NativeLinks L × NativeLinks L,
            nativeReplicaMayerIntegrand β p q Su Sv uv ∂
              nativeReplicaHaarPairMeasure := by
  classical
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let P : Finset (Finset (NativePlaquetteIndex L)) :=
    (nativePlaquetteSet L).powerset
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hW : Integrable (nativeWilsonWeight L β) μ := by
    simpa [μ] using native_wilson_weight_integrable L β hβ
  have hterm
      (S : Finset (NativePlaquetteIndex L))
      (mark : NativeLinks L → ℝ)
      (hmark : AEStronglyMeasurable mark μ)
      (C : ℝ) (hC : ∀ x, ‖mark x‖ ≤ C) :
      Integrable
        (fun links =>
          (∏ r ∈ S, nativeWilsonMayerActivity L β r links) * mark links) μ := by
    have hactivity (r : NativePlaquetteIndex L) :
        Measurable (fun links : NativeLinks L =>
          nativeWilsonMayerActivity L β r links) := by
      unfold nativeWilsonMayerActivity nativeWilsonPlaquetteActivity
      exact ((Real.continuous_exp.comp
        (continuous_const.mul (native_wilson_plaquette_observable_continuous r)).neg).sub
          continuous_const).measurable
    have hprod : Measurable (fun links : NativeLinks L =>
        ∏ r ∈ S, nativeWilsonMayerActivity L β r links) := by
      apply Finset.measurable_fun_prod
      intro r hr
      exact hactivity r
    have hmeas : AEStronglyMeasurable
        (fun links =>
          (∏ r ∈ S, nativeWilsonMayerActivity L β r links) * mark links) μ :=
      hprod.aestronglyMeasurable.mul hmark
    apply Integrable.of_bound hmeas
      ((Real.exp (|β| * 2) - 1) ^ S.card * C)
    filter_upwards with links
    have hprodBound := native_wilson_mayer_product_abs_le L β S links
    have harg : 0 ≤ |β| * 2 := mul_nonneg (abs_nonneg β) (by norm_num)
    have hexp : (1 : ℝ) ≤ Real.exp (|β| * 2) := by
      simpa using (Real.exp_le_exp.mpr harg)
    have hbase : 0 ≤ Real.exp (|β| * 2) - 1 :=
      sub_nonneg.mpr hexp
    have hnonneg : 0 ≤ (Real.exp (|β| * 2) - 1) ^ S.card :=
      pow_nonneg hbase _
    have hnorm :
        ‖∏ r ∈ S, nativeWilsonMayerActivity L β r links‖ ≤
          (Real.exp (|β| * 2) - 1) ^ S.card := by
      rw [Real.norm_eq_abs]
      exact hprodBound
    calc
      ‖(∏ r ∈ S, nativeWilsonMayerActivity L β r links) * mark links‖ =
          ‖∏ r ∈ S, nativeWilsonMayerActivity L β r links‖ * ‖mark links‖ :=
        norm_mul _ _
      _ ≤ (Real.exp (|β| * 2) - 1) ^ S.card * ‖mark links‖ := by
        exact mul_le_mul_of_nonneg_right
          hnorm (norm_nonneg _)
      _ ≤ (Real.exp (|β| * 2) - 1) ^ S.card * C := by
        exact mul_le_mul_of_nonneg_left (hC links) hnonneg
  have hone (S : Finset (NativePlaquetteIndex L)) :
      Integrable
        (fun links => ∏ r ∈ S, nativeWilsonMayerActivity L β r links) μ := by
    simpa using hterm S (fun _ => (1 : ℝ))
      measurable_const.aestronglyMeasurable 1 (by simp)
  let f : BoundedContinuousFunction (NativeLinks L) ℝ :=
    nativeWilsonCMP116Observable p
  let g : BoundedContinuousFunction (NativeLinks L) ℝ :=
    nativeWilsonCMP116Observable q
  have hfBound : ∀ x, ‖f x‖ ≤ ‖f‖ := fun x => f.norm_coe_le_norm x
  have hgBound : ∀ x, ‖g x‖ ≤ ‖g‖ := fun x => g.norm_coe_le_norm x
  have hfgBound : ∀ x, ‖f x * g x‖ ≤ ‖f‖ * ‖g‖ := by
    intro x
    calc
      ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
      _ ≤ ‖f‖ * ‖g x‖ :=
        mul_le_mul_of_nonneg_right (hfBound x) (norm_nonneg _)
      _ ≤ ‖f‖ * ‖g‖ :=
        mul_le_mul_of_nonneg_left (hgBound x) (norm_nonneg _)
  have hSfg (S : Finset (NativePlaquetteIndex L)) :
      Integrable
        (fun x => (∏ r ∈ S, nativeWilsonMayerActivity L β r x) * (f x * g x)) μ :=
    hterm S (fun x => f x * g x)
      ((f.measurable.mul g.measurable).aestronglyMeasurable)
      (‖f‖ * ‖g‖) hfgBound
  have hSf (S : Finset (NativePlaquetteIndex L)) :
      Integrable
        (fun x => (∏ r ∈ S, nativeWilsonMayerActivity L β r x) * f x) μ :=
    hterm S f f.measurable.aestronglyMeasurable ‖f‖ hfBound
  have hSg (S : Finset (NativePlaquetteIndex L)) :
      Integrable
        (fun x => (∏ r ∈ S, nativeWilsonMayerActivity L β r x) * g x) μ :=
    hterm S g g.measurable.aestronglyMeasurable ‖g‖ hgBound
  have hS1 (S : Finset (NativePlaquetteIndex L)) :
      Integrable
        (fun x => ∏ r ∈ S, nativeWilsonMayerActivity L β r x) μ :=
    hone S
  have hpair (S T : Finset (NativePlaquetteIndex L)) :
      Integrable
        (fun uv : NativeLinks L × NativeLinks L =>
          nativeReplicaMayerIntegrand β p q S T uv) (μ.prod μ) := by
    have h₁ := (hSfg S).mul_prod (hS1 T)
    have h₂ := (hSf S).mul_prod (hSg T)
    have h₃ := (hSg S).mul_prod (hSf T)
    have h₄ := (hS1 S).mul_prod (hSfg T)
    have hsum := ((h₁.sub h₂).sub h₃).add h₄
    convert hsum using 1
    funext uv
    dsimp [nativeReplicaMayerIntegrand]
    ring
  have hsum_integral :
      (∫ uv : NativeLinks L × NativeLinks L,
        ∑ Su ∈ P, ∑ Sv ∈ P,
          nativeReplicaMayerIntegrand β p q Su Sv uv ∂μ.prod μ) =
        ∑ Su ∈ P, ∑ Sv ∈ P,
          ∫ uv : NativeLinks L × NativeLinks L,
            nativeReplicaMayerIntegrand β p q Su Sv uv ∂μ.prod μ := by
    rw [MeasureTheory.integral_finset_sum P]
    · apply Finset.sum_congr rfl
      intro Su hSu
      rw [MeasureTheory.integral_finset_sum P]
      exact fun Sv hSv => hpair Su Sv
    · intro Su hSu
      exact integrable_finset_sum P (fun Sv hSv => hpair Su Sv)
  have hpoint (uv : NativeLinks L × NativeLinks L) :
      (∑ Su ∈ P, ∑ Sv ∈ P,
        nativeReplicaMayerIntegrand β p q Su Sv uv) =
        ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
          nativeWilsonWeight L β uv.1 * nativeWilsonWeight L β uv.2 := by
    calc
      (∑ Su ∈ P, ∑ Sv ∈ P,
        nativeReplicaMayerIntegrand β p q Su Sv uv) =
          ∑ Su ∈ P,
            ((f uv.1 - f uv.2) * (g uv.1 - g uv.2) *
              (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1)) *
              (∑ Sv ∈ P, ∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) := by
        apply Finset.sum_congr rfl
        intro Su hSu
        simp only [nativeReplicaMayerIntegrand]
        rw [← Finset.mul_sum]
      _ =
          (∑ Su ∈ P,
            ((f uv.1 - f uv.2) * (g uv.1 - g uv.2) *
              (∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1))) *
            (∑ Sv ∈ P, ∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) := by
        rw [Finset.sum_mul]
      _ =
          (((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
            (∑ Su ∈ P, ∏ r ∈ Su, nativeWilsonMayerActivity L β r uv.1)) *
            (∑ Sv ∈ P, ∏ r ∈ Sv, nativeWilsonMayerActivity L β r uv.2) := by
        congr 1
        rw [Finset.mul_sum]
      _ = ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
          nativeWilsonWeight L β uv.1 * nativeWilsonWeight L β uv.2 := by
        rw [native_wilson_weight_eq_mayer_subset_sum,
          native_wilson_weight_eq_mayer_subset_sum]
  have hRHS :
      (∑ Su ∈ P, ∑ Sv ∈ P,
        ∫ uv : NativeLinks L × NativeLinks L,
          nativeReplicaMayerIntegrand β p q Su Sv uv ∂μ.prod μ) =
      ∫ uv : NativeLinks L × NativeLinks L,
        ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
          nativeWilsonWeight L β uv.1 * nativeWilsonWeight L β uv.2 ∂μ.prod μ := by
    rw [← hsum_integral]
    apply integral_congr_ae
    filter_upwards with uv
    exact hpoint uv
  have hWf : Integrable (fun x => nativeWilsonWeight L β x * f x) μ := by
    exact hW.mul_bdd f.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  have hWg : Integrable (fun x => nativeWilsonWeight L β x * g x) μ := by
    exact hW.mul_bdd g.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall g.norm_coe_le_norm)
  have hWfg : Integrable
      (fun x => nativeWilsonWeight L β x * (f x * g x)) μ := by
    exact hW.mul_bdd (f.measurable.mul g.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall hfgBound)
  have hI :
      (∫ uv : NativeLinks L × NativeLinks L,
        ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
          nativeWilsonWeight L β uv.1 * nativeWilsonWeight L β uv.2 ∂μ.prod μ) =
        (∫ x, nativeWilsonWeight L β x * (f x * g x) ∂μ) *
            (∫ x, nativeWilsonWeight L β x ∂μ) -
          (∫ x, nativeWilsonWeight L β x * f x ∂μ) *
            (∫ x, nativeWilsonWeight L β x * g x ∂μ) -
          (∫ x, nativeWilsonWeight L β x * g x ∂μ) *
            (∫ x, nativeWilsonWeight L β x * f x ∂μ) +
          (∫ x, nativeWilsonWeight L β x ∂μ) *
            (∫ x, nativeWilsonWeight L β x * (f x * g x) ∂μ) := by
    have h₁ := hWfg.mul_prod hW
    have h₂ := hWf.mul_prod hWg
    have h₃ := hWg.mul_prod hWf
    have h₄ := hW.mul_prod hWfg
    calc
      _ = ∫ uv,
          ((nativeWilsonWeight L β uv.1 * (f uv.1 * g uv.1)) *
              (nativeWilsonWeight L β uv.2) -
            (nativeWilsonWeight L β uv.1 * f uv.1) *
              (nativeWilsonWeight L β uv.2 * g uv.2) -
            (nativeWilsonWeight L β uv.1 * g uv.1) *
              (nativeWilsonWeight L β uv.2 * f uv.2) +
            (nativeWilsonWeight L β uv.1) *
              (nativeWilsonWeight L β uv.2 * (f uv.2 * g uv.2))) ∂μ.prod μ := by
        congr 1
        funext uv
        ring
      _ = ((∫ uv, (nativeWilsonWeight L β uv.1 * (f uv.1 * g uv.1)) *
              nativeWilsonWeight L β uv.2 ∂μ.prod μ) -
            (∫ uv, (nativeWilsonWeight L β uv.1 * f uv.1) *
              (nativeWilsonWeight L β uv.2 * g uv.2) ∂μ.prod μ) -
            (∫ uv, (nativeWilsonWeight L β uv.1 * g uv.1) *
              (nativeWilsonWeight L β uv.2 * f uv.2) ∂μ.prod μ)) +
            (∫ uv, nativeWilsonWeight L β uv.1 *
              (nativeWilsonWeight L β uv.2 * (f uv.2 * g uv.2)) ∂μ.prod μ) := by
        calc
          _ = (∫ uv,
              (nativeWilsonWeight L β uv.1 * (f uv.1 * g uv.1)) *
                  nativeWilsonWeight L β uv.2 -
                (nativeWilsonWeight L β uv.1 * f uv.1) *
                  (nativeWilsonWeight L β uv.2 * g uv.2) -
                (nativeWilsonWeight L β uv.1 * g uv.1) *
                  (nativeWilsonWeight L β uv.2 * f uv.2) ∂μ.prod μ) +
              (∫ uv, nativeWilsonWeight L β uv.1 *
                (nativeWilsonWeight L β uv.2 * (f uv.2 * g uv.2)) ∂μ.prod μ) := by
            simpa only [Pi.add_apply, Pi.sub_apply] using
              (integral_add ((h₁.sub h₂).sub h₃) h₄)
          _ = ((∫ uv, (nativeWilsonWeight L β uv.1 * (f uv.1 * g uv.1)) *
                  nativeWilsonWeight L β uv.2 ∂μ.prod μ) -
                (∫ uv, (nativeWilsonWeight L β uv.1 * f uv.1) *
                  (nativeWilsonWeight L β uv.2 * g uv.2) ∂μ.prod μ) -
                (∫ uv, (nativeWilsonWeight L β uv.1 * g uv.1) *
                  (nativeWilsonWeight L β uv.2 * f uv.2) ∂μ.prod μ)) +
              (∫ uv, nativeWilsonWeight L β uv.1 *
                (nativeWilsonWeight L β uv.2 * (f uv.2 * g uv.2)) ∂μ.prod μ) := by
            have hsub1 :
                (∫ uv,
                  (nativeWilsonWeight L β uv.1 * (f uv.1 * g uv.1)) *
                      nativeWilsonWeight L β uv.2 -
                    (nativeWilsonWeight L β uv.1 * f uv.1) *
                      (nativeWilsonWeight L β uv.2 * g uv.2) -
                    (nativeWilsonWeight L β uv.1 * g uv.1) *
                      (nativeWilsonWeight L β uv.2 * f uv.2) ∂μ.prod μ) =
                  (∫ uv,
                    (nativeWilsonWeight L β uv.1 * (f uv.1 * g uv.1)) *
                        nativeWilsonWeight L β uv.2 -
                      (nativeWilsonWeight L β uv.1 * f uv.1) *
                        (nativeWilsonWeight L β uv.2 * g uv.2) ∂μ.prod μ) -
                    (∫ uv,
                      (nativeWilsonWeight L β uv.1 * g uv.1) *
                        (nativeWilsonWeight L β uv.2 * f uv.2) ∂μ.prod μ) := by
              simpa only [Pi.sub_apply] using (integral_sub (h₁.sub h₂) h₃)
            have hsub2 :
                (∫ uv,
                  (nativeWilsonWeight L β uv.1 * (f uv.1 * g uv.1)) *
                      nativeWilsonWeight L β uv.2 -
                    (nativeWilsonWeight L β uv.1 * f uv.1) *
                      (nativeWilsonWeight L β uv.2 * g uv.2) ∂μ.prod μ) =
                  (∫ uv,
                    (nativeWilsonWeight L β uv.1 * (f uv.1 * g uv.1)) *
                        nativeWilsonWeight L β uv.2 ∂μ.prod μ) -
                    (∫ uv,
                      (nativeWilsonWeight L β uv.1 * f uv.1) *
                        (nativeWilsonWeight L β uv.2 * g uv.2) ∂μ.prod μ) := by
              simpa only [Pi.sub_apply] using (integral_sub h₁ h₂)
            rw [hsub1, hsub2]
      _ = _ := by
        rw [MeasureTheory.integral_prod_mul
              (f := fun x => nativeWilsonWeight L β x * (f x * g x))
              (g := fun y => nativeWilsonWeight L β y),
            MeasureTheory.integral_prod_mul
              (f := fun x => nativeWilsonWeight L β x * f x)
              (g := fun y => nativeWilsonWeight L β y * g y),
            MeasureTheory.integral_prod_mul
              (f := fun x => nativeWilsonWeight L β x * g x)
              (g := fun y => nativeWilsonWeight L β y * f y),
            MeasureTheory.integral_prod_mul
              (f := fun x => nativeWilsonWeight L β x)
              (g := fun y => nativeWilsonWeight L β y * (f y * g y))]
  have hZ : nativeWilsonPartition L β ≠ 0 :=
    ne_of_gt (native_wilson_partition_pos L β hβ)
  have hZdef : nativeWilsonPartition L β = ∫ x, nativeWilsonWeight L β x ∂μ := rfl
  have hcov :
      2 * (nativeWilsonPartition L β)^2 *
          nativeWilsonProbabilityCovariance L β hβ f g =
        2 * ((∫ x, nativeWilsonWeight L β x * (f x * g x) ∂μ) *
              (∫ x, nativeWilsonWeight L β x ∂μ) -
            (∫ x, nativeWilsonWeight L β x * f x ∂μ) *
              (∫ x, nativeWilsonWeight L β x * g x ∂μ)) := by
    rw [native_wilson_probability_covariance_eq_normalized]
    unfold nativeWilsonNormalizedExpectation
    change 2 * (nativeWilsonPartition L β)^2 *
        ((∫ x, nativeWilsonWeight L β x * (f x * g x) ∂μ) /
            nativeWilsonPartition L β -
          ((∫ x, nativeWilsonWeight L β x * f x ∂μ) /
              nativeWilsonPartition L β) *
            ((∫ x, nativeWilsonWeight L β x * g x ∂μ) /
              nativeWilsonPartition L β)) = _
    rw [← hZdef]
    field_simp [hZ]
  calc
    2 * (nativeWilsonPartition L β)^2 *
        nativeWilsonProbabilityCovariance L β hβ f g
      = 2 * ((∫ x, nativeWilsonWeight L β x * (f x * g x) ∂μ) *
            (∫ x, nativeWilsonWeight L β x ∂μ) -
          (∫ x, nativeWilsonWeight L β x * f x ∂μ) *
            (∫ x, nativeWilsonWeight L β x * g x ∂μ)) := hcov
    _ = ∫ uv : NativeLinks L × NativeLinks L,
          ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
            nativeWilsonWeight L β uv.1 * nativeWilsonWeight L β uv.2 ∂μ.prod μ := by
        rw [hI]
        ring
    _ = ∑ Su ∈ P, ∑ Sv ∈ P,
          ∫ uv : NativeLinks L × NativeLinks L,
            nativeReplicaMayerIntegrand β p q Su Sv uv ∂μ.prod μ := hRHS.symm
    _ = ∑ Su ∈ (nativePlaquetteSet L).powerset,
        ∑ Sv ∈ (nativePlaquetteSet L).powerset,
          ∫ uv : NativeLinks L × NativeLinks L,
            nativeReplicaMayerIntegrand β p q Su Sv uv ∂nativeReplicaHaarPairMeasure := by
      rfl

theorem native_wilson_two_replica_disconnected_sum_eq_zero
    (L : ℕ) [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L) :
    ∑ x ∈ ((nativePlaquetteSet L).powerset ×ˢ
        (nativePlaquetteSet L).powerset).filter
          (fun x => nativeReplicaPairDisconnected x.1 x.2 p q),
      ∫ uv : NativeLinks L × NativeLinks L,
        nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂
          nativeReplicaHaarPairMeasure = 0 := by
  classical
  let P : Finset (Finset (NativePlaquetteIndex L)) :=
    (nativePlaquetteSet L).powerset
  let D : Finset (Finset (NativePlaquetteIndex L) ×
      Finset (NativePlaquetteIndex L)) :=
    (P ×ˢ P).filter (fun x => nativeReplicaPairDisconnected x.1 x.2 p q)
  let swapPair :
      Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) →
        Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) :=
    fun x => nativeReplicaComponentSwap x.1 x.2
      (nativeReplicaMarkedComponent x.1 x.2 p q)
  let F : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) → ℝ :=
    fun x => ∫ uv : NativeLinks L × NativeLinks L,
      nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂nativeReplicaHaarPairMeasure
  have hmem (x : Finset (NativePlaquetteIndex L) ×
      Finset (NativePlaquetteIndex L)) (hx : x ∈ D) : swapPair x ∈ D := by
    have hx' := Finset.mem_filter.mp hx
    have hSu : x.1 ⊆ nativePlaquetteSet L :=
      Finset.mem_powerset.mp (Finset.mem_product.mp hx'.1).1
    have hSv : x.2 ⊆ nativePlaquetteSet L :=
      Finset.mem_powerset.mp (Finset.mem_product.mp hx'.1).2
    have hsub₁ : (swapPair x).1 ⊆ x.1 ∪ x.2 := by
      intro r hr
      simp [swapPair, nativeReplicaComponentSwap] at hr ⊢
      tauto
    have hsub₂ : (swapPair x).2 ⊆ x.1 ∪ x.2 := by
      intro r hr
      simp [swapPair, nativeReplicaComponentSwap] at hr ⊢
      tauto
    have hunion : x.1 ∪ x.2 ⊆ nativePlaquetteSet L :=
      Finset.union_subset hSu hSv
    have hP₁ : (swapPair x).1 ∈ P := by
      exact Finset.mem_powerset.mpr (hsub₁.trans hunion)
    have hP₂ : (swapPair x).2 ∈ P := by
      exact Finset.mem_powerset.mpr (hsub₂.trans hunion)
    have hdisc : nativeReplicaPairDisconnected x.1 x.2 p q := hx'.2
    have hdisc' : nativeReplicaPairDisconnected (swapPair x).1 (swapPair x).2 p q := by
      exact (not_congr (nativeReplicaComponentSwap_connected_iff
        x.1 x.2 (nativeReplicaMarkedComponent x.1 x.2 p q) p q)).mpr hdisc
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP₁, hP₂⟩, hdisc'⟩
  have hinv (x : Finset (NativePlaquetteIndex L) ×
      Finset (NativePlaquetteIndex L)) (hx : x ∈ D) : swapPair (swapPair x) = x := by
    have hC := nativeReplicaComponentSwap_markedComponent_eq
      x.1 x.2 (nativeReplicaMarkedComponent x.1 x.2 p q) p q
    dsimp [swapPair]
    rw [hC]
    exact nativeReplicaComponentSwap_involutive x.1 x.2
      (nativeReplicaMarkedComponent x.1 x.2 p q)
  have hneg (x : Finset (NativePlaquetteIndex L) ×
      Finset (NativePlaquetteIndex L)) (hx : x ∈ D) :
      F (swapPair x) = -F x := by
    have hdisc : nativeReplicaPairDisconnected x.1 x.2 p q :=
      (Finset.mem_filter.mp hx).2
    exact nativeReplica_mayer_integral_swap_neg β p q x.1 x.2 hdisc
  have hsum : ∀ x ∈ D, F x + F (swapPair x) = 0 := by
    intro x hx
    rw [hneg x hx]
    ring
  have hne (x : Finset (NativePlaquetteIndex L) ×
      Finset (NativePlaquetteIndex L)) (hx : x ∈ D) (hFx : F x ≠ 0) :
      swapPair x ≠ x := by
    intro heq
    apply hFx
    have hz := hsum x hx
    rw [heq] at hz
    linarith
  have hzero : ∑ x ∈ D, F x = 0 := by
    exact Finset.sum_involution
      (fun x _ => swapPair x)
      (fun x hx => hsum x hx)
      (fun x hx => hne x hx)
      (fun x hx => hmem x hx)
      (fun x hx => hinv x hx)
  simpa [D, F, P] using hzero

theorem native_wilson_two_replica_connected_mayer_expansion
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L) :
    2 * (nativeWilsonPartition L β)^2 *
        nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable p)
          (nativeWilsonCMP116Observable q) =
      ∑ x ∈ ((nativePlaquetteSet L).powerset ×ˢ
          (nativePlaquetteSet L).powerset).filter
            (fun x => nativeReplicaPairConnected x.1 x.2 p q),
        ∫ uv : NativeLinks L × NativeLinks L,
          nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂
            nativeReplicaHaarPairMeasure := by
  classical
  let P : Finset (Finset (NativePlaquetteIndex L)) :=
    (nativePlaquetteSet L).powerset
  let F : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) → ℝ :=
    fun x => ∫ uv : NativeLinks L × NativeLinks L,
      nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂nativeReplicaHaarPairMeasure
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (P ×ˢ P) (fun x => nativeReplicaPairConnected x.1 x.2 p q) F
  have hExpansion := native_wilson_two_replica_mayer_expansion L β hβ p q
  have hDisconnected := native_wilson_two_replica_disconnected_sum_eq_zero
    L β p q
  calc
    2 * (nativeWilsonPartition L β)^2 *
        nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable p)
          (nativeWilsonCMP116Observable q) =
        ∑ Su ∈ P, ∑ Sv ∈ P,
          ∫ uv : NativeLinks L × NativeLinks L,
            nativeReplicaMayerIntegrand β p q Su Sv uv ∂
              nativeReplicaHaarPairMeasure := by
      simpa [P] using hExpansion
    _ = ∑ x ∈ P ×ˢ P, F x := by
      symm
      simpa [F] using
        (Finset.sum_product' P P (fun Su Sv =>
          ∫ uv : NativeLinks L × NativeLinks L,
            nativeReplicaMayerIntegrand β p q Su Sv uv ∂
              nativeReplicaHaarPairMeasure))
    _ = (∑ x ∈ (P ×ˢ P).filter
          (fun x => nativeReplicaPairConnected x.1 x.2 p q), F x) +
        ∑ x ∈ (P ×ˢ P).filter
          (fun x => ¬nativeReplicaPairConnected x.1 x.2 p q), F x := by
      exact hsplit.symm
    _ = ∑ x ∈ (P ×ˢ P).filter
          (fun x => nativeReplicaPairConnected x.1 x.2 p q), F x := by
      have hzero : ∑ x ∈ (P ×ˢ P).filter
          (fun x => ¬nativeReplicaPairConnected x.1 x.2 p q), F x = 0 := by
        convert hDisconnected using 2
        ext x
        simp [nativeReplicaPairDisconnected, P]
      rw [hzero, add_zero]
    _ = ∑ x ∈ ((nativePlaquetteSet L).powerset ×ˢ
          (nativePlaquetteSet L).powerset).filter
            (fun x => nativeReplicaPairConnected x.1 x.2 p q),
        ∫ uv : NativeLinks L × NativeLinks L,
          nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂
            nativeReplicaHaarPairMeasure := by
      rfl

theorem native_wilson_periodic_half_rate_of_connected_cluster_expansion
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p : NativePlaquetteIndex L) (time : ℕ)
    (hsmall : (257 : ℝ) ^ 2 * (Real.exp (β * 2) - 1) ≤ 1 / 5)
    (hCluster :
      nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable p)
          (nativeWilsonCMP116TimeTranslate p time) =
        ∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex p time),
          nativeConnectedPolymerActivity L β γ) :
    |nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable p)
        (nativeWilsonCMP116TimeTranslate p time)| ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L time := by
  have ha : Real.exp (|β| * 2) - 1 ≤ Real.exp (β * 2) - 1 := by
    rw [abs_of_nonneg hβ]
  have htail := native_connected_marked_activity_sum_half_rate_le
    L β (Real.exp (β * 2) - 1) ha hsmall p time
  rw [hCluster]
  calc
    |∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex p time),
        nativeConnectedPolymerActivity L β γ| ≤
        ∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex p time),
          |nativeConnectedPolymerActivity L β γ| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L time := htail

theorem native_wilson_periodic_half_rate_fixed_separation_of_connected_cluster_expansion
    (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativeInfinitePlaquetteIndex) (time : ℕ)
    (covInf : ℝ)
    (hsmall : (257 : ℝ) ^ 2 * (Real.exp (β * 2) - 1) ≤ 1 / 5)
    (hq : q = p)
    (hCluster : ∀ L : ℕ, [NeZero L] →
      nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable
            (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
          (nativeWilsonCMP116TimeTranslate
            (nativePeriodicSiteProj L p.1, p.2.1, p.2.2) time) =
        ∑ γ ∈ nativeConnectedMarkedPolymers L
            (nativePeriodicSiteProj L p.1, p.2.1, p.2.2)
            (nativeTimeTranslateIndex
              (nativePeriodicSiteProj L p.1, p.2.1, p.2.2) time),
          nativeConnectedPolymerActivity L β γ)
    (hTendsto : Filter.Tendsto
      (fun L : ℕ =>
        if hL : 0 < L then
          @nativeWilsonInfinitePushforwardCovariance L ⟨Nat.ne_of_gt hL⟩ β hβ
            (nativeInfinitePlaquetteObservable p)
            (nativeInfinitePlaquetteObservable
              (nativeInfiniteTimeTranslateIndex q time))
        else 0)
      Filter.atTop (nhds covInf)) :
    |covInf| ≤ (1 / 4 : ℝ) * Real.exp (-Real.log 2 * (time : ℝ)) := by
  apply native_wilson_periodic_half_rate_fixed_separation_clustering
    β hβ p q time covInf (fun L hL => ?_) hTendsto
  subst q
  exact native_wilson_periodic_half_rate_of_connected_cluster_expansion
    L β hβ
      (nativePeriodicSiteProj L p.1, p.2.1, p.2.2) time hsmall (hCluster L)

end

end RequestProject.YangMills
