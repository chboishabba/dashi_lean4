import Mathlib
import YangMills.NativeSU2WilsonHaarResponse

/-!
# Native Wilson polymer support geometry

This module records the first carrier-specific geometric estimate needed by a
connected-animal/KP route: a polymer with `k` plaquettes has link support of
cardinality at most `4k`.  It is purely finite geometry on the native torus;
it does not assert an entropy bound or a clustering estimate.

Source calibration is inherited from the Wilson/Balaban native foundation
(DOIs 10.1103/PhysRevD.10.2445 and 10.1007/BF01217741).  The support estimate
is a new DASHI theorem.
-/

namespace RequestProject.YangMills

def nativePlaquetteSupportEntry
    {L : ℕ} (p : NativePlaquetteIndex L) (k : Fin 4) :
    NativeTorusSite L × Fin 4 :=
  ![(p.1, p.2.1),
    (Function.update p.1 p.2.1 (p.1 p.2.1 + 1), p.2.2),
    (Function.update p.1 p.2.2 (p.1 p.2.2 + 1), p.2.1),
    (p.1, p.2.2)] k

theorem nativePlaquetteSupport_mem_iff_entry
    {L : ℕ} (p : NativePlaquetteIndex L)
    (e : NativeTorusSite L × Fin 4) :
    e ∈ nativePlaquetteSupport p ↔
      ∃ k : Fin 4, nativePlaquetteSupportEntry p k = e := by
  simp only [nativePlaquetteSupport, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0, by rfl⟩
    · exact ⟨1, by rfl⟩
    · exact ⟨2, by rfl⟩
    · exact ⟨3, by rfl⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk.symm
    · exact Or.inr (Or.inl hk.symm)
    · exact Or.inr (Or.inr (Or.inl hk.symm))
    · exact Or.inr (Or.inr (Or.inr hk.symm))

private theorem native_update_add_one_injective
    {L : ℕ} {i : Fin 4} {x y : NativeTorusSite L}
    (h : Function.update x i (x i + 1) =
      Function.update y i (y i + 1)) : x = y := by
  funext j
  by_cases hj : j = i
  · subst j
    have h' := congrFun h i
    have h'' : x i + 1 = y i + 1 := by
      simpa [Function.update] using h'
    exact add_right_cancel h''
  · have h' := congrFun h j
    simpa [Function.update, hj] using h'

theorem nativePlaquetteSupportEntry_injective_of_same_directions
    {L : ℕ} {p q : NativePlaquetteIndex L} {k : Fin 4}
    (hdir : p.2 = q.2)
    (hentry : nativePlaquetteSupportEntry p k =
      nativePlaquetteSupportEntry q k) : p = q := by
  rcases p with ⟨pSite, pμ, pν⟩
  rcases q with ⟨qSite, qμ, qν⟩
  simp only [Prod.mk.injEq] at hdir
  rcases hdir with ⟨rfl, rfl⟩
  fin_cases k
  · change (pSite, pμ) = (qSite, pμ) at hentry
    have hs : pSite = qSite := congrArg Prod.fst hentry
    subst qSite
    rfl
  · change (Function.update pSite pμ (pSite pμ + 1), pν) =
      (Function.update qSite pμ (qSite pμ + 1), pν) at hentry
    have hs := congrArg (fun z => (z : NativeTorusSite L × Fin 4).1) hentry
    exact congrArg (fun s => (s, pμ, pν))
      (native_update_add_one_injective hs)
  · change (Function.update pSite pν (pSite pν + 1), pμ) =
      (Function.update qSite pν (qSite pν + 1), pμ) at hentry
    have hs := congrArg (fun z => (z : NativeTorusSite L × Fin 4).1) hentry
    exact congrArg (fun s => (s, pμ, pν))
      (native_update_add_one_injective hs)
  · change (pSite, pν) = (qSite, pν) at hentry
    have hs : pSite = qSite := congrArg Prod.fst hentry
    subst qSite
    rfl

theorem nativePlaquettes_containing_link_card_le
    {L : ℕ} [NeZero L] (e : NativeTorusSite L × Fin 4) :
    ((Finset.univ : Finset (NativePlaquetteIndex L)).filter
      (fun p => e ∈ nativePlaquetteSupport p)).card ≤ 64 := by
  classical
  let T : Finset (NativePlaquetteIndex L) :=
    (Finset.univ : Finset (NativePlaquetteIndex L)).filter
      (fun p => e ∈ nativePlaquetteSupport p)
  have hmem : ∀ p : {p // p ∈ T}, e ∈ nativePlaquetteSupport p.1 := by
    intro p
    have hp : p.1 ∈
        (Finset.univ : Finset (NativePlaquetteIndex L)).filter
          (fun p => e ∈ nativePlaquetteSupport p) := by
      exact p.2
    exact (Finset.mem_filter.mp hp).2
  let K : {p // p ∈ T} → Fin 4 := fun p =>
    Classical.choose (nativePlaquetteSupport_mem_iff_entry p.1 e |>.mp
      (hmem p))
  have hK : ∀ p : {p // p ∈ T},
      nativePlaquetteSupportEntry p.1 (K p) = e := by
    intro p
    exact Classical.choose_spec
      (nativePlaquetteSupport_mem_iff_entry p.1 e |>.mp
        (hmem p))
  let F : {p // p ∈ T} → Fin 4 × Fin 4 × Fin 4 := fun p =>
    (K p, p.1.2.1, p.1.2.2)
  have hF : Function.Injective F := by
    intro p q hpq
    have hk : K p = K q := congrArg Prod.fst hpq
    have hdir : p.1.2 = q.1.2 := by
      exact Prod.ext
        (congrArg (fun z : Fin 4 × Fin 4 × Fin 4 => z.2.1) hpq)
        (congrArg (fun z : Fin 4 × Fin 4 × Fin 4 => z.2.2) hpq)
    have heq : nativePlaquetteSupportEntry p.1 (K p) =
        nativePlaquetteSupportEntry q.1 (K p) := by
      have hbase := (hK p).trans (hK q).symm
      simpa [hk] using hbase
    have hpqval : p.1 = q.1 :=
      nativePlaquetteSupportEntry_injective_of_same_directions hdir heq
    exact Subtype.ext hpqval
  have hc := Fintype.card_le_of_injective F hF
  have hcardT : Fintype.card {p // p ∈ T} = T.card := by
    exact Fintype.card_coe T
  calc
    T.card = Fintype.card {p // p ∈ T} := hcardT.symm
    _ ≤ Fintype.card (Fin 4 × Fin 4 × Fin 4) := hc
    _ = 64 := by simp

noncomputable def nativeTouchingPlaquettes
    {L : ℕ} [NeZero L] (q : NativePlaquetteIndex L) :
    Finset (NativePlaquetteIndex L) := by
  classical
  exact (Finset.univ : Finset (NativePlaquetteIndex L)).filter
    (fun p => nativePlaquetteIncompatible q p)

theorem nativePlaquettes_touching_card_le
    {L : ℕ} [NeZero L] (q : NativePlaquetteIndex L) :
    (nativeTouchingPlaquettes q).card ≤ 256 := by
  classical
  let T : Finset (NativePlaquetteIndex L) := nativeTouchingPlaquettes q
  let U : (NativeTorusSite L × Fin 4) → Finset (NativePlaquetteIndex L) :=
    fun e => (Finset.univ : Finset (NativePlaquetteIndex L)).filter
      (fun p => e ∈ nativePlaquetteSupport p)
  let W : Finset (NativePlaquetteIndex L) :=
    (nativePlaquetteSupport q).biUnion U
  have hsub : T ⊆ W := by
    intro p hp
    have hpT : nativePlaquetteIncompatible q p := by
      simpa [T, nativeTouchingPlaquettes] using hp
    change (nativePlaquetteSupport q ∩ nativePlaquetteSupport p).Nonempty at hpT
    obtain ⟨e, he⟩ := hpT
    refine Finset.mem_biUnion.mpr ⟨e, (Finset.mem_inter.mp he).1, ?_⟩
    change p ∈ (Finset.univ : Finset (NativePlaquetteIndex L)).filter
      (fun p => e ∈ nativePlaquetteSupport p)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp he).2⟩
  have hcard : T.card ≤ W.card := Finset.card_le_card hsub
  have hbi : W.card ≤ ∑ e ∈ nativePlaquetteSupport q, (U e).card := by
    exact Finset.card_biUnion_le
  have hsum : (∑ e ∈ nativePlaquetteSupport q, (U e).card) ≤
      ∑ _e ∈ nativePlaquetteSupport q, 64 := by
    apply Finset.sum_le_sum
    intro e he
    exact nativePlaquettes_containing_link_card_le e
  calc
    T.card ≤ W.card := hcard
    _ ≤ ∑ e ∈ nativePlaquetteSupport q, (U e).card := hbi
    _ ≤ ∑ _e ∈ nativePlaquetteSupport q, 64 := hsum
    _ = 64 * (nativePlaquetteSupport q).card := by simp [mul_comm]
    _ ≤ 64 * 4 := Nat.mul_le_mul_left 64 (by
      unfold nativePlaquetteSupport
      exact Finset.card_le_four)
    _ = 256 := by norm_num

theorem nativePlaquetteSupport_card_le_four
    {L : ℕ} (p : NativePlaquetteIndex L) :
    (nativePlaquetteSupport p).card ≤ 4 := by
  unfold nativePlaquetteSupport
  exact Finset.card_le_four

theorem nativePolymerSupport_card_le_four_mul
    {L : ℕ} (S : Finset (NativePlaquetteIndex L)) :
    (S.biUnion nativePlaquetteSupport).card ≤ 4 * S.card := by
  calc
    (S.biUnion nativePlaquetteSupport).card ≤
        ∑ p ∈ S, (nativePlaquetteSupport p).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, 4 := by
      apply Finset.sum_le_sum
      intro p hp
      exact nativePlaquetteSupport_card_le_four p
    _ = 4 * S.card := by
      simp [mul_comm]

theorem nativeConnectedPolymerSupport_card_le_four_mul
    {L : ℕ} [NeZero L]
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedPolymers L) :
    (γ.biUnion nativePlaquetteSupport).card ≤ 4 * γ.card := by
  exact nativePolymerSupport_card_le_four_mul γ

end RequestProject.YangMills
