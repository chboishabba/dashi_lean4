import Mathlib
import YangMills.NativeSU2WilsonConnectedActivity

/-!
# Native marked-support localization

This module isolates the first geometric localization obligation for the
native Wilson expansion: a connected polymer containing both marked
plaquettes has a path between them in the polymer's incompatibility graph.
The resulting distance bound is carrier-native and finite-volume exact.  It
does not yet identify graph distance with periodic time distance or prove a
covariance tail.

The Wilson/Haar calibration is inherited from K. Wilson, *Confinement of
quarks*, Phys. Rev. D 10 (1974), DOI: 10.1103/PhysRevD.10.2445.  The
localization statement itself is a DASHI reconstruction.
-/

namespace RequestProject.YangMills

theorem native_connected_polymer_dist_lt_card
    {L : ℕ} [NeZero L]
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedPolymers L)
    {p q : NativePlaquetteIndex L} (hp : p ∈ γ) (hq : q ∈ γ) :
    (nativePlaquetteGraph γ).dist ⟨p, hp⟩ ⟨q, hq⟩ < γ.card := by
  classical
  rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset] at hγ
  obtain ⟨w, hw⟩ :=
    (hγ.2.2 ⟨p, hp⟩ ⟨q, hq⟩).exists_walk_length_eq_dist
  have hdist : (nativePlaquetteGraph γ).dist ⟨p, hp⟩ ⟨q, hq⟩ ≤
      w.bypass.length := SimpleGraph.dist_le _
  have hlt : w.bypass.length < Fintype.card (↥γ) :=
    (SimpleGraph.Walk.bypass_isPath w).length_lt
  rw [Fintype.card_coe] at hlt
  omega

theorem native_connected_polymer_exists_walk_between_marks
    {L : ℕ} [NeZero L]
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedPolymers L)
    {p q : NativePlaquetteIndex L} (hp : p ∈ γ) (hq : q ∈ γ) :
    ∃ w : (nativePlaquetteGraph γ).Walk ⟨p, hp⟩ ⟨q, hq⟩,
      w.length < γ.card := by
  classical
  obtain ⟨w, hw⟩ :=
    ((by
      rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset] at hγ
      exact hγ.2.2 ⟨p, hp⟩ ⟨q, hq⟩) :
      (nativePlaquetteGraph γ).Reachable ⟨p, hp⟩ ⟨q, hq⟩).exists_walk_length_eq_dist
  refine ⟨w, ?_⟩
  rw [hw]
  exact native_connected_polymer_dist_lt_card hγ hp hq

noncomputable def nativeConnectedMarkedPolymers
    (L : ℕ) [NeZero L]
    (p q : NativePlaquetteIndex L) :
    Finset (Finset (NativePlaquetteIndex L)) :=
  (nativeConnectedRootedPolymers L p).filter (fun γ => q ∈ γ)

theorem native_marked_polymer_card_gt_graph_distance
    (L : ℕ) [NeZero L]
    (p q : NativePlaquetteIndex L)
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedMarkedPolymers L p q) :
    ∃ hp : p ∈ γ, ∃ hq : q ∈ γ,
      (nativePlaquetteGraph γ).dist ⟨p, hp⟩ ⟨q, hq⟩ < γ.card := by
  have hmarked : γ ∈ nativeConnectedRootedPolymers L p ∧ q ∈ γ := by
    simpa [nativeConnectedMarkedPolymers] using hγ
  have hroot : γ ∈ nativeConnectedPolymers L ∧ p ∈ γ := by
    simpa [nativeConnectedRootedPolymers] using hmarked.1
  exact ⟨hroot.2, hmarked.2,
    native_connected_polymer_dist_lt_card hroot.1 hroot.2 hmarked.2⟩

theorem native_connected_marked_activity_sum_geometric_le
    (L : ℕ) [NeZero L] (β a : ℝ)
    (ha : Real.exp (|β| * 2) - 1 ≤ a)
    (hsmall : (257 : ℝ) ^ 2 * a < 1)
    (p q : NativePlaquetteIndex L) :
    (∑ γ ∈ nativeConnectedMarkedPolymers L p q,
      |nativeConnectedPolymerActivity L β γ|) ≤
      1 / (1 - (257 : ℝ) ^ 2 * a) := by
  apply le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (f := fun γ =>
      |nativeConnectedPolymerActivity L β γ|) ?_ ?_)
    (native_connected_rooted_activity_geometric_le L β a ha hsmall p)
  · intro γ hγ
    exact (Finset.mem_filter.mp hγ).1
  · intro γ hγ hγnot
    exact abs_nonneg _

theorem nativePlaquetteSupport_time_coord
    {L : ℕ} (p : NativePlaquetteIndex L) {e : NativeTorusSite L × Fin 4}
    (he : e ∈ nativePlaquetteSupport p) :
    e.1 0 = p.1 0 ∨ e.1 0 = p.1 0 + 1 := by
  classical
  unfold nativePlaquetteSupport at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · by_cases h0 : p.2.1 = 0
    · right
      simp [Function.update, h0]
    · left
      simp [Function.update, Ne.symm h0]
  · by_cases h0 : p.2.2 = 0
    · right
      simp [Function.update, h0]
    · left
      simp [Function.update, Ne.symm h0]
  · exact Or.inl rfl

theorem nativePeriodicTimeDistance_zmod_add_le
    {L : ℕ} [NeZero L] (a b : ZMod L) :
    nativePeriodicTimeDistance L (ZMod.val (a + b)) ≤
      nativePeriodicTimeDistance L (ZMod.val a) +
        nativePeriodicTimeDistance L (ZMod.val b) := by
  have hL : 0 < L := NeZero.pos L
  have ha : ZMod.val a < L := ZMod.val_lt a
  have hb : ZMod.val b < L := ZMod.val_lt b
  have hab : ZMod.val (a + b) < L := ZMod.val_lt (a + b)
  have hval : ZMod.val (a + b) = (ZMod.val a + ZMod.val b) % L := ZMod.val_add a b
  unfold nativePeriodicTimeDistance
  rw [Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hsum : ZMod.val a + ZMod.val b < L
  · rw [Nat.mod_eq_of_lt hsum] at hval
    omega
  · have hsub : (ZMod.val a + ZMod.val b) % L = ZMod.val a + ZMod.val b - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hval
    omega

theorem nativePeriodicTimeDistance_zmod_sub_le_one_of_incompatible
    {L : ℕ} [NeZero L] {p q : NativePlaquetteIndex L}
    (hincomp : nativePlaquetteIncompatible p q) :
    nativePeriodicTimeDistance L (ZMod.val (q.1 0 - p.1 0)) ≤ 1 := by
  obtain ⟨e, he⟩ := hincomp
  rw [Finset.mem_inter] at he
  have hp := nativePlaquetteSupport_time_coord p he.1
  have hq := nativePlaquetteSupport_time_coord q he.2
  have hcases : q.1 0 - p.1 0 = 0 ∨ q.1 0 - p.1 0 = 1 ∨ q.1 0 - p.1 0 = -1 := by
    rcases hp with hp0 | hp1 <;> rcases hq with hq0 | hq1
    · left; rw [← hp0, ← hq0, sub_self]
    · right; right; rw [eq_sub_iff_add_eq.mpr hq1.symm, ← hp0]; ring
    · right; left; rw [← hq0, hp1]; ring
    · left; have : q.1 0 = p.1 0 := add_right_cancel (hq1.symm.trans hp1); rw [this, sub_self]
  rcases hcases with h0 | h1 | hm1
  · rw [h0, ZMod.val_zero]
    unfold nativePeriodicTimeDistance
    simp
  · rw [h1]
    have hL : 0 < L := NeZero.pos L
    have h1_le : ZMod.val (1 : ZMod L) ≤ 1 := by
      by_cases hL1 : L = 1
      · subst hL1
        rw [Subsingleton.elim (1 : ZMod 1) 0, ZMod.val_zero]
        decide
      · haveI : Fact (1 < L) := ⟨by omega⟩
        rw [ZMod.val_one L]
    unfold nativePeriodicTimeDistance
    exact le_trans (min_le_left _ _) (le_trans (Nat.mod_le (ZMod.val (1 : ZMod L)) L) h1_le)
  · rw [hm1]
    have hL : 0 < L := NeZero.pos L
    by_cases hL1 : L = 1
    · subst hL1
      have : (-1 : ZMod 1) = 0 := Subsingleton.elim _ _
      rw [this, ZMod.val_zero]
      unfold nativePeriodicTimeDistance
      simp
    · have hL2 : 2 ≤ L := by omega
      haveI : Fact (1 < L) := ⟨by omega⟩
      have hm1_val : ZMod.val (-1 : ZMod L) = L - 1 := by
        rw [ZMod.neg_val]
        simp [ZMod.val_one]
      rw [hm1_val]
      unfold nativePeriodicTimeDistance
      rw [Nat.mod_eq_of_lt (by omega)]
      exact le_trans (min_le_right _ _) (by omega)

theorem nativePeriodicTimeDistance_zmod_sub_le_walk_length
    {L : ℕ} [NeZero L] {γ : Finset (NativePlaquetteIndex L)}
    {u v : ↥γ} (w : (nativePlaquetteGraph γ).Walk u v) :
    nativePeriodicTimeDistance L (ZMod.val (v.1.1 0 - u.1.1 0)) ≤ w.length := by
  induction w with
  | nil =>
    simp [nativePeriodicTimeDistance]
  | @cons u x v hadj w' ih =>
    have hsplit : v.1.1 0 - u.1.1 0 = (x.1.1 0 - u.1.1 0) + (v.1.1 0 - x.1.1 0) := by ring
    rw [hsplit]
    have htri := nativePeriodicTimeDistance_zmod_add_le (x.1.1 0 - u.1.1 0) (v.1.1 0 - x.1.1 0)
    have hstep := nativePeriodicTimeDistance_zmod_sub_le_one_of_incompatible hadj.2
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem native_marked_polymer_time_dist_le_graph_dist
    (L : ℕ) [NeZero L]
    (p : NativePlaquetteIndex L) (time : ℕ)
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex p time)) :
    ∃ hp : p ∈ γ, ∃ hq : nativeTimeTranslateIndex p time ∈ γ,
      nativePeriodicTimeDistance L time ≤
        (nativePlaquetteGraph γ).dist ⟨p, hp⟩ ⟨nativeTimeTranslateIndex p time, hq⟩ := by
  classical
  have hmarked : γ ∈ nativeConnectedRootedPolymers L p ∧
      nativeTimeTranslateIndex p time ∈ γ := by
    simpa [nativeConnectedMarkedPolymers] using hγ
  have hroot : γ ∈ nativeConnectedPolymers L ∧ p ∈ γ := by
    simpa [nativeConnectedRootedPolymers] using hmarked.1
  refine ⟨hroot.2, hmarked.2, ?_⟩
  have hconn : (nativePlaquetteGraph γ).Reachable
      ⟨p, hroot.2⟩ ⟨nativeTimeTranslateIndex p time, hmarked.2⟩ := by
    rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset] at hroot
    exact hroot.1.2.2 ⟨p, hroot.2⟩ ⟨nativeTimeTranslateIndex p time, hmarked.2⟩
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
  rw [← hw]
  have hwalk := nativePeriodicTimeDistance_zmod_sub_le_walk_length w
  have hdiff : (nativeTimeTranslateIndex p time).1 0 - p.1 0 = (time : ZMod L) := by
    simp [nativeTimeTranslateIndex, nativeTimeTranslateSite, Function.update]
  rw [hdiff, ZMod.val_natCast] at hwalk
  simpa [nativePeriodicTimeDistance] using hwalk

theorem native_marked_polymer_time_dist_lt_card
    (L : ℕ) [NeZero L]
    (p : NativePlaquetteIndex L) (time : ℕ)
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex p time)) :
    nativePeriodicTimeDistance L time < γ.card := by
  obtain ⟨hp, hq, hdist⟩ := native_marked_polymer_time_dist_le_graph_dist L p time hγ
  have hmarked : γ ∈ nativeConnectedRootedPolymers L p ∧
      nativeTimeTranslateIndex p time ∈ γ := by
    simpa [nativeConnectedMarkedPolymers] using hγ
  have hroot : γ ∈ nativeConnectedPolymers L ∧ p ∈ γ := by
    simpa [nativeConnectedRootedPolymers] using hmarked.1
  exact lt_of_le_of_lt hdist (native_connected_polymer_dist_lt_card hroot.1 hp hq)

theorem native_connected_marked_activity_sum_tail_le
    (L : ℕ) [NeZero L] (β a : ℝ)
    (ha : Real.exp (|β| * 2) - 1 ≤ a)
    (hsmall : (257 : ℝ) ^ 2 * a < 1)
    (p : NativePlaquetteIndex L) (time : ℕ) :
    (∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex p time),
      |nativeConnectedPolymerActivity L β γ|) ≤
      ((257 : ℝ) ^ 2 * a) ^ (nativePeriodicTimeDistance L time + 1) /
        (1 - (257 : ℝ) ^ 2 * a) := by
  classical
  let q : NativePlaquetteIndex L := nativeTimeTranslateIndex p time
  let d : ℕ := nativePeriodicTimeDistance L time
  let S : Finset (Finset (NativePlaquetteIndex L)) := nativeConnectedMarkedPolymers L p q
  let M : ℕ := Fintype.card (NativePlaquetteIndex L) + 1
  let r : ℝ := (257 : ℝ) ^ 2 * a
  have ha_nonneg : 0 ≤ a :=
    le_trans (sub_nonneg.mpr (Real.one_le_exp (by positivity))) ha
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr_lt_one : r < 1 := by simpa [r] using hsmall
  have hden : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hact_le :
      (∑ γ ∈ S, |nativeConnectedPolymerActivity L β γ|) ≤ ∑ γ ∈ S, a ^ γ.card := by
    apply Finset.sum_le_sum
    intro γ hγ
    have hact := native_connected_polymer_activity_abs_le L β γ
    have hbase : 0 ≤ Real.exp (|β| * 2) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    exact hact.trans (pow_le_pow_left₀ hbase ha γ.card)
  let T : Finset ℕ := Finset.Ico (d + 1) M
  let g : Finset (NativePlaquetteIndex L) → ℕ := fun γ => γ.card
  have hmaps : ∀ γ ∈ S, g γ ∈ T := by
    intro γ hγ
    simp only [g, T, Finset.mem_Ico]
    have hlt : d < γ.card := native_marked_polymer_time_dist_lt_card L p time hγ
    have hle : γ.card ≤ Fintype.card (NativePlaquetteIndex L) := Finset.card_le_univ γ
    exact ⟨hlt, by omega⟩
  have hfiber :
      (∑ γ ∈ S, a ^ γ.card) ≤ ∑ j ∈ T, (257 : ℝ) ^ (2 * j) * a ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro j hj
    let Sj : Finset (Finset (NativePlaquetteIndex L)) := S.filter (fun γ => g γ = j)
    have hj_ge : d + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hSj_sub :
        Sj ⊆ (Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
          (fun γ => p ∈ γ ∧ γ ∈ nativeConnectedPolymers L ∧ γ.card = n + 1) := by
      intro γ hγ
      have hmem := Finset.mem_filter.mp hγ
      have hSγ : γ ∈ S := hmem.1
      have hmarked : γ ∈ nativeConnectedRootedPolymers L p ∧ q ∈ γ := by
        simpa [S, nativeConnectedMarkedPolymers] using hSγ
      have hroot : γ ∈ nativeConnectedPolymers L ∧ p ∈ γ := by
        simpa [nativeConnectedRootedPolymers] using hmarked.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot.2, hroot.1, hmem.2⟩
    have hcardSj : Sj.card ≤ 257 ^ (2 * (n + 1)) := by
      have h1 := Finset.card_le_card hSj_sub
      have h2 := NativeWalk.nativeConnectedPolymer_card_through_le p n
      have h3 : 257 ^ (2 * n) ≤ 257 ^ (2 * (n + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact h1.trans (h2.trans h3)
    change (Finset.sum Sj (fun x => a ^ x.card)) ≤
      (257 : ℝ) ^ (2 * (n + 1)) * a ^ (n + 1)
    calc
      (Finset.sum Sj (fun x => a ^ x.card)) = (Sj.card : ℝ) * a ^ (n + 1) := by
        calc
          (Finset.sum Sj (fun x => a ^ x.card)) = Finset.sum Sj (fun _ => a ^ (n + 1)) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxj : g x = n + 1 := (Finset.mem_filter.mp hx).2
            simpa [g] using congrArg (fun m : ℕ => a ^ m) hxj
          _ = Sj.card • a ^ (n + 1) := by simp [Finset.sum_const]
          _ = (Sj.card : ℝ) * a ^ (n + 1) := by simp [nsmul_eq_mul]
      _ ≤ (257 : ℝ) ^ (2 * (n + 1)) * a ^ (n + 1) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardSj) (pow_nonneg ha_nonneg _)
  have hrewrite :
      (∑ j ∈ T, (257 : ℝ) ^ (2 * j) * a ^ j) = ∑ j ∈ T, r ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [r]
    rw [mul_pow, ← pow_mul]
  have hgeom : (∑ j ∈ T, r ^ j) ≤ r ^ (d + 1) / (1 - r) := by
    dsimp [T]
    by_cases hM : d + 1 ≤ M
    · rw [Finset.sum_Ico_eq_sum_range]
      have hfactor :
          (∑ k ∈ Finset.range (M - (d + 1)), r ^ (d + 1 + k)) =
            r ^ (d + 1) * ∑ k ∈ Finset.range (M - (d + 1)), r ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add]
      rw [hfactor]
      have hsum : (∑ k ∈ Finset.range (M - (d + 1)), r ^ k) ≤ 1 / (1 - r) := by
        rw [geom_sum_eq hr_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg hr_nonneg _)) hden.le
      calc
        r ^ (d + 1) * ∑ k ∈ Finset.range (M - (d + 1)), r ^ k
            ≤ r ^ (d + 1) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg hr_nonneg _)
        _ = r ^ (d + 1) / (1 - r) := by rw [mul_one_div]
    · have hMT : Finset.Ico (d + 1) M = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hMT, Finset.sum_empty]
      exact div_nonneg (pow_nonneg hr_nonneg _) hden.le
  exact hact_le.trans (hfiber.trans (hrewrite.symm ▸ hgeom))

theorem native_connected_marked_activity_sum_half_rate_le
    (L : ℕ) [NeZero L] (β a : ℝ)
    (ha : Real.exp (|β| * 2) - 1 ≤ a)
    (hsmall : (257 : ℝ) ^ 2 * a ≤ 1 / 5)
    (p : NativePlaquetteIndex L) (time : ℕ) :
    (∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex p time),
      |nativeConnectedPolymerActivity L β γ|) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L time := by
  let r : ℝ := (257 : ℝ) ^ 2 * a
  let d : ℕ := nativePeriodicTimeDistance L time
  have ha_nonneg : 0 ≤ a :=
    le_trans (sub_nonneg.mpr (Real.one_le_exp (by positivity))) ha
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr_lt_one : r < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have htail := native_connected_marked_activity_sum_tail_le L β a ha hr_lt_one p time
  have hden : (4 / 5 : ℝ) ≤ 1 - r := by
    dsimp [r]
    linarith
  have hcoeff : r / (1 - r) ≤ 1 / 4 := by
    rw [div_le_iff₀ (sub_pos.mpr hr_lt_one)]
    have h1 : r ≤ 1 / 5 := hsmall
    linarith
  have hr_half : r ≤ 1 / 2 := le_trans hsmall (by norm_num)
  have hpow : r ^ d ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ hr_nonneg hr_half d
  calc
    (∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex p time),
        |nativeConnectedPolymerActivity L β γ|)
        ≤ r ^ (d + 1) / (1 - r) := htail
    _ = (r / (1 - r)) * r ^ d := by
      rw [pow_succ']
      ring
    _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d := by
      exact mul_le_mul hcoeff hpow (pow_nonneg hr_nonneg d) (by norm_num)

theorem native_marked_polymer_mixed_time_dist_le_graph_dist
    (L : ℕ) [NeZero L]
    (p q : NativePlaquetteIndex L) (hpq : p.1 0 = q.1 0) (time : ℕ)
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex q time)) :
    ∃ hp : p ∈ γ, ∃ hq : nativeTimeTranslateIndex q time ∈ γ,
      nativePeriodicTimeDistance L time ≤
        (nativePlaquetteGraph γ).dist ⟨p, hp⟩ ⟨nativeTimeTranslateIndex q time, hq⟩ := by
  classical
  have hmarked : γ ∈ nativeConnectedRootedPolymers L p ∧
      nativeTimeTranslateIndex q time ∈ γ := by
    simpa [nativeConnectedMarkedPolymers] using hγ
  have hroot : γ ∈ nativeConnectedPolymers L ∧ p ∈ γ := by
    simpa [nativeConnectedRootedPolymers] using hmarked.1
  refine ⟨hroot.2, hmarked.2, ?_⟩
  have hconn : (nativePlaquetteGraph γ).Reachable
      ⟨p, hroot.2⟩ ⟨nativeTimeTranslateIndex q time, hmarked.2⟩ := by
    rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset] at hroot
    exact hroot.1.2.2 ⟨p, hroot.2⟩ ⟨nativeTimeTranslateIndex q time, hmarked.2⟩
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
  rw [← hw]
  have hwalk := nativePeriodicTimeDistance_zmod_sub_le_walk_length w
  have hdiff : (nativeTimeTranslateIndex q time).1 0 - p.1 0 = (time : ZMod L) := by
    simp [nativeTimeTranslateIndex, nativeTimeTranslateSite, Function.update, hpq]
  rw [hdiff, ZMod.val_natCast] at hwalk
  simpa [nativePeriodicTimeDistance] using hwalk

theorem native_marked_polymer_mixed_time_dist_lt_card
    (L : ℕ) [NeZero L]
    (p q : NativePlaquetteIndex L) (hpq : p.1 0 = q.1 0) (time : ℕ)
    {γ : Finset (NativePlaquetteIndex L)}
    (hγ : γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex q time)) :
    nativePeriodicTimeDistance L time < γ.card := by
  obtain ⟨hp, hq, hdist⟩ := native_marked_polymer_mixed_time_dist_le_graph_dist L p q hpq time hγ
  have hmarked : γ ∈ nativeConnectedRootedPolymers L p ∧
      nativeTimeTranslateIndex q time ∈ γ := by
    simpa [nativeConnectedMarkedPolymers] using hγ
  have hroot : γ ∈ nativeConnectedPolymers L ∧ p ∈ γ := by
    simpa [nativeConnectedRootedPolymers] using hmarked.1
  exact lt_of_le_of_lt hdist (native_connected_polymer_dist_lt_card hroot.1 hp hq)

theorem native_connected_marked_mixed_activity_sum_tail_le
    (L : ℕ) [NeZero L] (β a : ℝ)
    (ha : Real.exp (|β| * 2) - 1 ≤ a)
    (hsmall : (257 : ℝ) ^ 2 * a < 1)
    (p q : NativePlaquetteIndex L) (hpq : p.1 0 = q.1 0) (time : ℕ) :
    (∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex q time),
      |nativeConnectedPolymerActivity L β γ|) ≤
      ((257 : ℝ) ^ 2 * a) ^ (nativePeriodicTimeDistance L time + 1) /
        (1 - (257 : ℝ) ^ 2 * a) := by
  classical
  let q' : NativePlaquetteIndex L := nativeTimeTranslateIndex q time
  let d : ℕ := nativePeriodicTimeDistance L time
  let S : Finset (Finset (NativePlaquetteIndex L)) := nativeConnectedMarkedPolymers L p q'
  let M : ℕ := Fintype.card (NativePlaquetteIndex L) + 1
  let r : ℝ := (257 : ℝ) ^ 2 * a
  have ha_nonneg : 0 ≤ a :=
    le_trans (sub_nonneg.mpr (Real.one_le_exp (by positivity))) ha
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr_lt_one : r < 1 := by simpa [r] using hsmall
  have hden : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hact_le :
      (∑ γ ∈ S, |nativeConnectedPolymerActivity L β γ|) ≤ ∑ γ ∈ S, a ^ γ.card := by
    apply Finset.sum_le_sum
    intro γ hγ
    have hact := native_connected_polymer_activity_abs_le L β γ
    have hbase : 0 ≤ Real.exp (|β| * 2) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    exact hact.trans (pow_le_pow_left₀ hbase ha γ.card)
  let T : Finset ℕ := Finset.Ico (d + 1) M
  let g : Finset (NativePlaquetteIndex L) → ℕ := fun γ => γ.card
  have hmaps : ∀ γ ∈ S, g γ ∈ T := by
    intro γ hγ
    simp only [g, T, Finset.mem_Ico]
    have hlt : d < γ.card := native_marked_polymer_mixed_time_dist_lt_card L p q hpq time hγ
    have hle : γ.card ≤ Fintype.card (NativePlaquetteIndex L) := Finset.card_le_univ γ
    exact ⟨hlt, by omega⟩
  have hfiber :
      (∑ γ ∈ S, a ^ γ.card) ≤ ∑ j ∈ T, (257 : ℝ) ^ (2 * j) * a ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro j hj
    let Sj : Finset (Finset (NativePlaquetteIndex L)) := S.filter (fun γ => g γ = j)
    have hj_ge : d + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hSj_sub :
        Sj ⊆ (Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
          (fun γ => p ∈ γ ∧ γ ∈ nativeConnectedPolymers L ∧ γ.card = n + 1) := by
      intro γ hγ
      have hmem := Finset.mem_filter.mp hγ
      have hSγ : γ ∈ S := hmem.1
      have hmarked : γ ∈ nativeConnectedRootedPolymers L p ∧ q' ∈ γ := by
        simpa [S, nativeConnectedMarkedPolymers] using hSγ
      have hroot : γ ∈ nativeConnectedPolymers L ∧ p ∈ γ := by
        simpa [nativeConnectedRootedPolymers] using hmarked.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot.2, hroot.1, hmem.2⟩
    have hcardSj : Sj.card ≤ 257 ^ (2 * (n + 1)) := by
      have h1 := Finset.card_le_card hSj_sub
      have h2 := NativeWalk.nativeConnectedPolymer_card_through_le p n
      have h3 : 257 ^ (2 * n) ≤ 257 ^ (2 * (n + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact h1.trans (h2.trans h3)
    change (Finset.sum Sj (fun x => a ^ x.card)) ≤
      (257 : ℝ) ^ (2 * (n + 1)) * a ^ (n + 1)
    calc
      (Finset.sum Sj (fun x => a ^ x.card)) = (Sj.card : ℝ) * a ^ (n + 1) := by
        calc
          (Finset.sum Sj (fun x => a ^ x.card)) = Finset.sum Sj (fun _ => a ^ (n + 1)) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxj : g x = n + 1 := (Finset.mem_filter.mp hx).2
            simpa [g] using congrArg (fun m : ℕ => a ^ m) hxj
          _ = Sj.card • a ^ (n + 1) := by simp [Finset.sum_const]
          _ = (Sj.card : ℝ) * a ^ (n + 1) := by simp [nsmul_eq_mul]
      _ ≤ (257 : ℝ) ^ (2 * (n + 1)) * a ^ (n + 1) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardSj) (pow_nonneg ha_nonneg _)
  have hrewrite :
      (∑ j ∈ T, (257 : ℝ) ^ (2 * j) * a ^ j) = ∑ j ∈ T, r ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [r]
    rw [mul_pow, ← pow_mul]
  have hgeom : (∑ j ∈ T, r ^ j) ≤ r ^ (d + 1) / (1 - r) := by
    dsimp [T]
    by_cases hM : d + 1 ≤ M
    · rw [Finset.sum_Ico_eq_sum_range]
      have hfactor :
          (∑ k ∈ Finset.range (M - (d + 1)), r ^ (d + 1 + k)) =
            r ^ (d + 1) * ∑ k ∈ Finset.range (M - (d + 1)), r ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add]
      rw [hfactor]
      have hsum : (∑ k ∈ Finset.range (M - (d + 1)), r ^ k) ≤ 1 / (1 - r) := by
        rw [geom_sum_eq hr_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg hr_nonneg _)) hden.le
      calc
        r ^ (d + 1) * ∑ k ∈ Finset.range (M - (d + 1)), r ^ k
            ≤ r ^ (d + 1) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg hr_nonneg _)
        _ = r ^ (d + 1) / (1 - r) := by rw [mul_one_div]
    · have hMT : Finset.Ico (d + 1) M = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hMT, Finset.sum_empty]
      exact div_nonneg (pow_nonneg hr_nonneg _) hden.le
  exact hact_le.trans (hfiber.trans (hrewrite.symm ▸ hgeom))

theorem native_connected_marked_mixed_activity_sum_half_rate_le
    (L : ℕ) [NeZero L] (β a : ℝ)
    (ha : Real.exp (|β| * 2) - 1 ≤ a)
    (hsmall : (257 : ℝ) ^ 2 * a ≤ 1 / 5)
    (p q : NativePlaquetteIndex L) (hpq : p.1 0 = q.1 0) (time : ℕ) :
    (∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex q time),
      |nativeConnectedPolymerActivity L β γ|) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L time := by
  let r : ℝ := (257 : ℝ) ^ 2 * a
  let d : ℕ := nativePeriodicTimeDistance L time
  have ha_nonneg : 0 ≤ a :=
    le_trans (sub_nonneg.mpr (Real.one_le_exp (by positivity))) ha
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr_lt_one : r < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have htail := native_connected_marked_mixed_activity_sum_tail_le L β a ha hr_lt_one p q hpq time
  have hcoeff : r / (1 - r) ≤ 1 / 4 := by
    rw [div_le_iff₀ (sub_pos.mpr hr_lt_one)]
    have h1 : r ≤ 1 / 5 := hsmall
    linarith
  have hr_half : r ≤ 1 / 2 := le_trans hsmall (by norm_num)
  have hpow : r ^ d ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ hr_nonneg hr_half d
  calc
    (∑ γ ∈ nativeConnectedMarkedPolymers L p (nativeTimeTranslateIndex q time),
        |nativeConnectedPolymerActivity L β γ|)
        ≤ r ^ (d + 1) / (1 - r) := htail
    _ = (r / (1 - r)) * r ^ d := by
      rw [pow_succ']
      ring
    _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d := by
      exact mul_le_mul hcoeff hpow (pow_nonneg hr_nonneg d) (by norm_num)

end RequestProject.YangMills
