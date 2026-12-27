import Mathlib
import YangMills.NativeSU2WilsonPolymerGeometry

/-!
# Native rooted connected-walk encoding

This module ports the finite lazy-walk counting engine to the native plaquette
carrier.  It is combinatorial only: no Wilson activity, Gibbs ratio, or
clustering estimate is assumed here.
-/

namespace RequestProject.YangMills.NativeWalk

open RequestProject.YangMills

theorem card_relWalks_le {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (Δ : ℕ)
    (hdeg : ∀ v, ((Finset.univ : Finset V).filter (fun w => R v w)).card ≤ Δ)
    (v₀ : V) (L : ℕ) :
    ((Finset.univ : Finset (Fin (L + 1) → V)).filter
      (fun w => w 0 = v₀ ∧ ∀ k : Fin L, R (w k.castSucc) (w k.succ))).card
      ≤ Δ ^ L := by
  induction L with
  | zero =>
      rw [pow_zero]
      refine Finset.card_le_one.mpr ?_
      intro w hw w' hw'
      rw [Finset.mem_filter] at hw hw'
      funext k
      have hk : k = 0 := by omega
      rw [hk, hw.2.1, hw'.2.1]
  | succ n ih =>
      set s := ((Finset.univ : Finset (Fin (n + 2) → V)).filter
        (fun w => w 0 = v₀ ∧
          ∀ k : Fin (n + 1), R (w k.castSucc) (w k.succ))) with hs
      set f : (Fin (n + 2) → V) → (Fin (n + 1) → V) :=
        (fun w => w ∘ Fin.castSucc) with hf
      have himage : s.image f ⊆
          ((Finset.univ : Finset (Fin (n + 1) → V)).filter
            (fun w => w 0 = v₀ ∧
              ∀ k : Fin n, R (w k.castSucc) (w k.succ))) := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        rw [hs, Finset.mem_filter] at hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · show w (Fin.castSucc 0) = v₀
          rw [show (Fin.castSucc 0 : Fin (n + 2)) = 0 from rfl]
          exact hw.2.1
        · intro k
          have h := hw.2.2 k.castSucc
          show R (w k.castSucc.castSucc) (w k.succ.castSucc)
          rwa [← Fin.succ_castSucc]
      have hfiber : ∀ y ∈ s.image f,
          (s.filter (fun w => f w = y)).card ≤ Δ := by
        intro y _
        have hmaps : ∀ w ∈ s.filter (fun w => f w = y),
            w (Fin.last (n + 1)) ∈
              (Finset.univ : Finset V).filter
                (fun v => R (y (Fin.last n)) v) := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hws, hwf⟩ := hw
          rw [hs, Finset.mem_filter] at hws
          rw [Finset.mem_filter]
          have hstep := hws.2.2 (Fin.last n)
          rw [Fin.succ_last] at hstep
          have hpen : w (Fin.last n).castSucc = y (Fin.last n) := by
            rw [← hwf]
            rfl
          exact ⟨Finset.mem_univ _, hpen ▸ hstep⟩
        have hinj : Set.InjOn (fun w : Fin (n + 2) → V => w (Fin.last (n + 1)))
            ↑(s.filter (fun w => f w = y)) := by
          intro w hw w' hw' hlast
          rw [Finset.mem_coe, Finset.mem_filter] at hw hw'
          funext k
          refine Fin.lastCases ?_ ?_ k
          · exact hlast
          · intro j
            have h1 : f w j = f w' j := by rw [hw.2, hw'.2]
            exact h1
        calc
          (s.filter (fun w => f w = y)).card ≤
              ((Finset.univ : Finset V).filter
                (fun v => R (y (Fin.last n)) v)).card :=
            Finset.card_le_card_of_injOn _ hmaps hinj
          _ ≤ Δ := hdeg _
      calc
        s.card ≤ Δ * (s.image f).card :=
          Finset.card_le_mul_card_image s Δ hfiber
        _ ≤ Δ * Δ ^ n := Nat.mul_le_mul_left Δ
          (le_trans (Finset.card_le_card himage) ih)
        _ = Δ ^ (n + 1) := by ring

private lemma exists_adj_crossing_of_walk
    {α : Type*} {G : SimpleGraph α} {S : Set α} :
    ∀ {a b : α}, G.Walk a b → a ∈ S → b ∉ S →
      ∃ u v, G.Adj u v ∧ u ∈ S ∧ v ∉ S := by
  intro a b p
  induction p with
  | nil => intro ha hb; exact absurd ha hb
  | @cons u v w h q ih =>
      intro ha hb
      by_cases hv : v ∈ S
      · exact ih hv hb
      · exact ⟨u, v, h, ha, hv⟩

theorem nativeConnectedPolymer_boundary_crossing
    {L : ℕ} [NeZero L]
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedPolymers L)
    {root : NativePlaquetteIndex L} (hroot : root ∈ γ) :
    ∀ s : Finset (NativePlaquetteIndex L), root ∈ s → s ⊆ γ → s ≠ γ →
      ∃ y ∈ s, ∃ x ∈ γ, x ∉ s ∧ nativePlaquetteIncompatible y x := by
  classical
  rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset] at hγ
  have hconn := hγ.2
  rw [nativePlaquetteConnected] at hconn
  intro s hsroot hss hne
  have hss' : s ⊂ γ := ⟨hss, fun h => hne (Finset.Subset.antisymm hss h)⟩
  obtain ⟨x₀, hx₀γ, hx₀s⟩ := Finset.exists_of_ssubset hss'
  have hwalk : (nativePlaquetteGraph γ).Reachable
      ⟨root, hroot⟩ ⟨x₀, hx₀γ⟩ :=
    hconn.2 ⟨root, hroot⟩ ⟨x₀, hx₀γ⟩
  obtain ⟨w⟩ := hwalk
  let S : Set ↥γ := {z | z.1 ∈ s}
  obtain ⟨u, v, huv, hus, hvs⟩ :=
    exists_adj_crossing_of_walk (S := S) w (by simpa [S] using hsroot)
      (by simpa [S] using hx₀s)
  exact ⟨u.1, (by simpa [S] using hus), v.1, v.2,
    (by simpa [S] using hvs), huv.2⟩

def IsLazyClosedWalk (R : V → V → Prop) (v₀ : V) {L : ℕ}
    (w : Fin (L + 1) → V) : Prop :=
  w 0 = v₀ ∧ w (Fin.last L) = v₀ ∧
    ∀ k : Fin L, R (w k.castSucc) (w k.succ) ∨ w k.castSucc = w k.succ

lemma card_lazy_neighbors_le [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (Δ : ℕ)
    (hdeg : ∀ v, ((Finset.univ : Finset V).filter (fun u => R v u)).card ≤ Δ)
    (v : V) :
    ((Finset.univ : Finset V).filter (fun u => R v u ∨ v = u)).card ≤ Δ + 1 := by
  classical
  have hsub : (Finset.univ : Finset V).filter (fun u => R v u ∨ v = u)
      ⊆ ((Finset.univ : Finset V).filter (fun u => R v u)) ∪ {v} := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu.1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h.symm)
  calc
    _ ≤ (((Finset.univ : Finset V).filter (fun u => R v u)) ∪ {v}).card :=
      Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset V).filter (fun u => R v u)).card + ({v} : Finset V).card :=
      Finset.card_union_le _ _
    _ ≤ Δ + 1 := by
      have h := hdeg v
      simp only [Finset.card_singleton]
      omega

lemma IsLazyClosedWalk.extend [DecidableEq V] {R : V → V → Prop}
    (hsym : ∀ a b, R a b → R b a) {v₀ : V} {L : ℕ} {w : Fin (L + 1) → V}
    (hw : IsLazyClosedWalk R v₀ w) (k : Fin (L + 1)) {x : V}
    (hx : R (w k) x) :
    ∃ w' : Fin (L + 3) → V, IsLazyClosedWalk R v₀ w' ∧
      Finset.image w' Finset.univ = insert x (Finset.image w Finset.univ) := by
  obtain ⟨hw0, hwlast, hwstep⟩ := hw
  refine ⟨fun i => if h : (i : ℕ) ≤ (k : ℕ) then w ⟨i, by omega⟩
    else if (i : ℕ) = (k : ℕ) + 1 then x
    else w ⟨(i : ℕ) - 2, by omega⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    have h0 : ((0 : Fin (L + 3)) : ℕ) ≤ (k : ℕ) := Nat.zero_le _
    rw [dif_pos h0]
    have : (⟨((0 : Fin (L + 3)) : ℕ), by omega⟩ : Fin (L + 1)) = 0 := rfl
    rw [this, hw0]
  · dsimp only
    have hkL : (k : ℕ) ≤ L := by omega
    have h1 : ¬ ((Fin.last (L + 2) : ℕ) ≤ (k : ℕ)) := by
      simp only [Fin.val_last]; omega
    have h2 : ¬ ((Fin.last (L + 2) : ℕ) = (k : ℕ) + 1) := by
      simp only [Fin.val_last]; omega
    rw [dif_neg h1, if_neg h2]
    have : (⟨(Fin.last (L + 2) : ℕ) - 2, by omega⟩ : Fin (L + 1)) = Fin.last L := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    rw [this, hwlast]
  · intro j
    dsimp only
    have hjcast : ((j.castSucc : Fin (L + 3)) : ℕ) = (j : ℕ) := rfl
    have hjsucc : ((j.succ : Fin (L + 3)) : ℕ) = (j : ℕ) + 1 := rfl
    by_cases hc1 : (j : ℕ) + 1 ≤ (k : ℕ)
    · rw [dif_pos (by omega : ((j.castSucc : Fin (L + 3)) : ℕ) ≤ (k : ℕ)),
        dif_pos (by rw [hjsucc]; omega)]
      have hjL : (j : ℕ) < L := by omega
      have hcs : (⟨((j.castSucc : Fin (L + 3)) : ℕ), by omega⟩ : Fin (L + 1))
          = (⟨(j : ℕ), hjL⟩ : Fin L).castSucc := by
        apply Fin.ext; simp [hjcast]
      have hsc : (⟨((j.succ : Fin (L + 3)) : ℕ), by omega⟩ : Fin (L + 1))
          = (⟨(j : ℕ), hjL⟩ : Fin L).succ := by
        apply Fin.ext; simp [hjsucc]
      rw [hcs, hsc]
      exact hwstep _
    · by_cases hc2 : (j : ℕ) = (k : ℕ)
      · rw [dif_pos (by omega : ((j.castSucc : Fin (L + 3)) : ℕ) ≤ (k : ℕ)),
          dif_neg (by rw [hjsucc]; omega), if_pos (by rw [hjsucc]; omega)]
        have : (⟨((j.castSucc : Fin (L + 3)) : ℕ), by omega⟩ : Fin (L + 1)) = k := by
          apply Fin.ext; simp [hjcast, hc2]
        rw [this]
        exact Or.inl hx
      · by_cases hc3 : (j : ℕ) = (k : ℕ) + 1
        · rw [dif_neg (by rw [hjcast]; omega), if_pos (by rw [hjcast]; omega),
            dif_neg (by rw [hjsucc]; omega), if_neg (by rw [hjsucc]; omega)]
          have : (⟨((j.succ : Fin (L + 3)) : ℕ) - 2, by omega⟩ : Fin (L + 1)) = k := by
            apply Fin.ext
            simp only [hjsucc]
            omega
          rw [this]
          exact Or.inl (hsym _ _ hx)
        · have hge : (k : ℕ) + 2 ≤ (j : ℕ) := by omega
          rw [dif_neg (by rw [hjcast]; omega), if_neg (by rw [hjcast]; omega),
            dif_neg (by rw [hjsucc]; omega), if_neg (by rw [hjsucc]; omega)]
          have hjL : (j : ℕ) - 2 < L := by omega
          have hcs : (⟨((j.castSucc : Fin (L + 3)) : ℕ) - 2, by omega⟩ : Fin (L + 1))
              = (⟨(j : ℕ) - 2, hjL⟩ : Fin L).castSucc := by
            apply Fin.ext; simp [hjcast]
          have hsc : (⟨((j.succ : Fin (L + 3)) : ℕ) - 2, by omega⟩ : Fin (L + 1))
              = (⟨(j : ℕ) - 2, hjL⟩ : Fin L).succ := by
            apply Fin.ext
            simp only [hjsucc, Fin.succ_mk]
            omega
          rw [hcs, hsc]
          exact hwstep _
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h1 : (i : ℕ) ≤ (k : ℕ)
      · rw [dif_pos h1]
        exact Or.inr ⟨_, rfl⟩
      · by_cases h2 : (i : ℕ) = (k : ℕ) + 1
        · rw [dif_neg h1, if_pos h2]
          exact Or.inl rfl
        · rw [dif_neg h1, if_neg h2]
          exact Or.inr ⟨_, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · refine ⟨⟨(k : ℕ) + 1, by omega⟩, ?_⟩
        rw [dif_neg (by simp), if_pos (by simp)]
      · by_cases h1 : (j : ℕ) ≤ (k : ℕ)
        · refine ⟨⟨(j : ℕ), by omega⟩, ?_⟩
          rw [dif_pos (by simpa using h1)]
        · refine ⟨⟨(j : ℕ) + 2, by omega⟩, ?_⟩
          rw [dif_neg (by simp; omega), if_neg (by simp; omega)]
          congr 1

/- The covering theorem itself remains the next native graph construction. -/

private lemma covering_aux {V : Type*} [DecidableEq V] {R : V → V → Prop}
    (hsym : ∀ a b, R a b → R b a) {c : Finset V} {v₀ : V}
    (hcross : ∀ s : Finset V, v₀ ∈ s → s ⊆ c → s ≠ c →
      ∃ y ∈ s, ∃ x ∈ c, x ∉ s ∧ R y x) :
    ∀ (m : ℕ) (s : Finset V), v₀ ∈ s → s ⊆ c → c.card - s.card = m →
      ∀ (L : ℕ) (w : Fin (L + 1) → V), IsLazyClosedWalk R v₀ w →
        Finset.image w Finset.univ = s →
        ∃ (L' : ℕ) (w' : Fin (L' + 1) → V), L' = L + 2 * m ∧
          IsLazyClosedWalk R v₀ w' ∧ Finset.image w' Finset.univ = c := by
  intro m
  induction m with
  | zero =>
      intro s hv hsub hcard L w hw himg
      have hle : c.card ≤ s.card := by have := Finset.card_le_card hsub; omega
      have hsc : s = c := Finset.eq_of_subset_of_card_le hsub hle
      exact ⟨L, w, by omega, hw, hsc ▸ himg⟩
  | succ m ih =>
      intro s hv hsub hcard L w hw himg
      have hne : s ≠ c := by intro h; rw [h] at hcard; omega
      obtain ⟨y, hy, x, hxc, hxs, hxy⟩ := hcross s hv hsub hne
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (himg ▸ hy)
      obtain ⟨w₂, hw₂, himg₂⟩ := hw.extend hsym k (hk ▸ hxy)
      have himg₂' : Finset.image w₂ Finset.univ = insert x s := by rw [himg₂, himg]
      obtain ⟨L', w', hL', hw', himgc⟩ := ih (insert x s)
        (Finset.mem_insert_of_mem hv) (Finset.insert_subset hxc hsub)
        (by rw [Finset.card_insert_of_notMem hxs]; omega) (L + 2) w₂ hw₂ himg₂'
      exact ⟨L', w', by omega, hw', himgc⟩

theorem exists_covering_lazyWalk {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (hsym : ∀ a b, R a b → R b a)
    (c : Finset V) (v₀ : V) (hv₀ : v₀ ∈ c)
    (hcross : ∀ s : Finset V, v₀ ∈ s → s ⊆ c → s ≠ c →
      ∃ y ∈ s, ∃ x ∈ c, x ∉ s ∧ R y x) :
    ∃ w : Fin (2 * (c.card - 1) + 1) → V,
      IsLazyClosedWalk R v₀ w ∧ Finset.image w Finset.univ = c := by
  have hbase : IsLazyClosedWalk R v₀ (fun _ : Fin 1 => v₀) :=
    ⟨rfl, rfl, fun k => k.elim0⟩
  have hbimg : Finset.image (fun _ : Fin 1 => v₀) Finset.univ = {v₀} := by simp
  obtain ⟨L', w', hL', hw', himg⟩ := covering_aux hsym hcross (c.card - 1)
    {v₀} (Finset.mem_singleton_self v₀)
    (Finset.singleton_subset_iff.mpr hv₀) (by rw [Finset.card_singleton])
    0 (fun _ => v₀) hbase hbimg
  have hL : L' = 2 * (c.card - 1) := by omega
  subst hL
  exact ⟨w', hw', himg⟩

theorem nativeConnectedPolymer_covering_walk
    {L : ℕ} [NeZero L]
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedPolymers L)
    {root : NativePlaquetteIndex L} (hroot : root ∈ γ) :
    ∃ w : Fin (2 * (γ.card - 1) + 1) → NativePlaquetteIndex L,
      IsLazyClosedWalk (fun a b => nativePlaquetteIncompatible a b) root w ∧
        Finset.image w Finset.univ = γ := by
  apply exists_covering_lazyWalk
    (R := fun a b => nativePlaquetteIncompatible a b)
    (c := γ) (v₀ := root)
  · intro a b hab
    exact (native_plaquette_incompatible_symmetric).mp hab
  · exact hroot
  · exact nativeConnectedPolymer_boundary_crossing hγ hroot

theorem nativeConnectedPolymer_card_through_le
    {L : ℕ} [NeZero L]
    (root : NativePlaquetteIndex L) (n : ℕ) :
    ((Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
      (fun γ => root ∈ γ ∧ γ ∈ nativeConnectedPolymers L ∧ γ.card = n + 1)).card
      ≤ 257 ^ (2 * n) := by
  classical
  let Rlazy : NativePlaquetteIndex L → NativePlaquetteIndex L → Prop :=
    fun a b => nativePlaquetteIncompatible a b ∨ a = b
  let W : Finset (Fin (2 * n + 1) → NativePlaquetteIndex L) :=
    (Finset.univ : Finset (Fin (2 * n + 1) → NativePlaquetteIndex L)).filter
      (fun w => w 0 = root ∧ ∀ k : Fin (2 * n),
        Rlazy (w k.castSucc) (w k.succ))
  let C : Finset (Finset (NativePlaquetteIndex L)) :=
    (Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
      (fun γ => root ∈ γ ∧ γ ∈ nativeConnectedPolymers L ∧ γ.card = n + 1)
  let f : (Fin (2 * n + 1) → NativePlaquetteIndex L) →
      Finset (NativePlaquetteIndex L) := fun w => Finset.image w Finset.univ
  have hSurj : Set.SurjOn f (↑W) (↑C) := by
    intro γ hγC
    have hγC' : root ∈ γ ∧ γ ∈ nativeConnectedPolymers L ∧ γ.card = n + 1 := by
      simpa [C] using hγC
    obtain ⟨hroot, hγ, hcard⟩ := hγC'
    have hcover := nativeConnectedPolymer_covering_walk hγ hroot
    rw [hcard] at hcover
    obtain ⟨w, hw, himg⟩ := hcover
    have hwlen : 2 * ((n + 1) - 1) + 1 = 2 * n + 1 := by omega
    refine ⟨w, ?_, ?_⟩
    · change w ∈ (Finset.univ : Finset (Fin (2 * n + 1) → NativePlaquetteIndex L)).filter
        (fun w => w 0 = root ∧ ∀ k : Fin (2 * n),
          Rlazy (w k.castSucc) (w k.succ))
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change w 0 = root
        simpa [hwlen] using hw.1
      · intro k
        change Rlazy (w k.castSucc) (w k.succ)
        have hstep := hw.2.2 k
        simpa [Rlazy] using hstep
    · change f w = γ
      simpa [f, hwlen] using himg
  have hcardC : C.card ≤ W.card := Finset.card_le_card_of_surjOn _ hSurj
  have hwalkdeg : ∀ v : NativePlaquetteIndex L,
      ((Finset.univ : Finset (NativePlaquetteIndex L)).filter
        (fun u => Rlazy v u)).card ≤ 257 := by
    intro v
    apply card_lazy_neighbors_le
    intro u
    simpa [Rlazy, nativeTouchingPlaquettes] using nativePlaquettes_touching_card_le u
  have hwalkcount := card_relWalks_le Rlazy 257 hwalkdeg root (2 * n)
  calc
    ((Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
        (fun γ => root ∈ γ ∧ γ ∈ nativeConnectedPolymers L ∧ γ.card = n + 1)).card = C.card := by
      rfl
    _ ≤ W.card := hcardC
    _ ≤ 257 ^ (2 * n) := by
      exact hwalkcount

end RequestProject.YangMills.NativeWalk
