import Mathlib
import YangMills.NativeSU2WilsonConnectedWalk
import YangMills.NativeSU2WilsonMayerWeakCoupling

/-!
# Native connected-polymer activity bound

This module turns the pointwise native Mayer-product bound into an activity
bound for a connected plaquette polymer.  It is the analytic input paired with
the rooted connected-animal count; no KP theorem or covariance decay is
asserted here.

The Wilson action/Haar calibration is inherited from K. Wilson, *Confinement
of quarks*, Phys. Rev. D 10 (1974), DOI: 10.1103/PhysRevD.10.2445.  All
activity and rooted-sum statements below are DASHI formal reconstructions on
the native carrier, not claims attributed to that source.
-/

namespace RequestProject.YangMills

open MeasureTheory

noncomputable def nativeConnectedPolymerActivity
    (L : ℕ) [NeZero L] (β : ℝ)
    (γ : Finset (NativePlaquetteIndex L)) : ℝ :=
  ∫ links : NativeLinks L,
    (∏ p ∈ γ, nativeWilsonMayerActivity L β p links) ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))

theorem native_connected_polymer_activity_abs_le
    (L : ℕ) [NeZero L] (β : ℝ)
    (γ : Finset (NativePlaquetteIndex L)) :
    |nativeConnectedPolymerActivity L β γ| ≤
      (Real.exp (|β| * 2) - 1) ^ γ.card := by
  unfold nativeConnectedPolymerActivity
  have hbound := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L)))
    (f := fun links : NativeLinks L =>
      ∏ p ∈ γ, nativeWilsonMayerActivity L β p links)
    (C := (Real.exp (|β| * 2) - 1) ^ γ.card) ?_
  · simpa [measure_univ] using hbound
  · refine MeasureTheory.ae_of_all _ fun links => ?_
    exact native_wilson_mayer_product_abs_le L β γ links

/-! The next lemma is the finite-volume KP reduction: once a scalar majorant
`a` dominates the single-polymer activity, the rooted activity sum is bounded
by the corresponding purely combinatorial sum.  The connected-animal count is
kept separate in `NativeSU2WilsonConnectedWalk` so that the analytic and
geometric inputs remain independently reusable. -/

noncomputable def nativeConnectedRootedPolymers
    (L : ℕ) [NeZero L] (root : NativePlaquetteIndex L) :
    Finset (Finset (NativePlaquetteIndex L)) :=
  (Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
    (fun γ => γ ∈ nativeConnectedPolymers L ∧ root ∈ γ)

theorem native_connected_rooted_activity_sum_le
    (L : ℕ) [NeZero L] (β a : ℝ)
    (ha : Real.exp (|β| * 2) - 1 ≤ a)
    (root : NativePlaquetteIndex L) :
    (∑ γ ∈ nativeConnectedRootedPolymers L root,
      |nativeConnectedPolymerActivity L β γ|) ≤
      ∑ γ ∈ nativeConnectedRootedPolymers L root, a ^ γ.card := by
  apply Finset.sum_le_sum
  intro γ hγ
  have hact := native_connected_polymer_activity_abs_le L β γ
  have hbase : 0 ≤ Real.exp (|β| * 2) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hpow : (Real.exp (|β| * 2) - 1) ^ γ.card ≤ a ^ γ.card := by
    exact pow_le_pow_left₀ hbase ha γ.card
  exact hact.trans hpow

theorem native_connected_rooted_power_sum_le
    (L : ℕ) [NeZero L] (a : ℝ) (ha : 0 ≤ a)
    (root : NativePlaquetteIndex L) :
    (∑ γ ∈ nativeConnectedRootedPolymers L root, a ^ γ.card) ≤
      ∑ j ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1),
        (257 : ℝ) ^ (2 * j) * a ^ j := by
  classical
  let S : Finset (Finset (NativePlaquetteIndex L)) :=
    nativeConnectedRootedPolymers L root
  let T : Finset ℕ := Finset.range (Fintype.card (NativePlaquetteIndex L) + 1)
  let g : Finset (NativePlaquetteIndex L) → ℕ := fun γ => γ.card
  have hmaps : ∀ γ ∈ S, g γ ∈ T := by
    intro γ hγ
    simp only [g, T, Finset.mem_range]
    have hcard : γ.card ≤ Fintype.card (NativePlaquetteIndex L) := by
      exact Finset.card_le_univ γ
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro j hj
  let Sj : Finset (Finset (NativePlaquetteIndex L)) := S.filter (fun γ => g γ = j)
  have hcardSj : Sj.card ≤ 257 ^ (2 * j) := by
    by_cases hj0 : j = 0
    · subst j
      have hempty : Sj = ∅ := by
        apply Finset.subset_empty.mp
        intro γ hγ
        have hroot : root ∈ γ := by
          have hSγ : γ ∈ S := (Finset.mem_filter.mp hγ).1
          have hSroot : γ ∈ nativeConnectedPolymers L ∧ root ∈ γ := by
            simpa [S, nativeConnectedRootedPolymers] using hSγ
          exact hSroot.2
        have hcard0 : γ.card = 0 := by
          simpa [Sj, g] using (Finset.mem_filter.mp hγ).2
        have hγempty : γ = ∅ := Finset.card_eq_zero.mp hcard0
        simpa [hγempty] using hroot
      simp [hempty]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hSj_eq : Sj =
          ((Finset.univ : Finset (Finset (NativePlaquetteIndex L))).filter
            (fun γ => root ∈ γ ∧ γ ∈ nativeConnectedPolymers L ∧ γ.card = n + 1)) := by
        ext γ
        simp [Sj, S, nativeConnectedRootedPolymers, g, Nat.succ_eq_add_one, and_assoc,
          and_left_comm, and_comm]
      rw [hSj_eq]
      have hcount := NativeWalk.nativeConnectedPolymer_card_through_le root n
      have hpow : 257 ^ (2 * n) ≤ 257 ^ (2 * (n + 1)) := by
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hcount.trans hpow
  change (Finset.sum Sj (fun x => a ^ x.card)) ≤
    (257 : ℝ) ^ (2 * j) * a ^ j
  calc
    (Finset.sum Sj (fun x => a ^ x.card)) = (Sj.card : ℝ) * a ^ j := by
      calc
        (Finset.sum Sj (fun x => a ^ x.card)) = (Finset.sum Sj (fun _ => a ^ j)) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxj : g x = j := (Finset.mem_filter.mp hx).2
          simpa [g] using congrArg (fun n : ℕ => a ^ n) hxj
        _ = Sj.card • a ^ j := by simp [Finset.sum_const]
        _ = (Sj.card : ℝ) * a ^ j := by simp [nsmul_eq_mul]
    _ ≤ (257 : ℝ) ^ (2 * j) * a ^ j := by
      have hterm : 0 ≤ a ^ j := pow_nonneg ha _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardSj) hterm

theorem native_connected_rooted_power_sum_geometric_le
    (L : ℕ) [NeZero L] (a : ℝ) (ha : 0 ≤ a)
    (hsmall : (257 : ℝ) ^ 2 * a < 1)
    (root : NativePlaquetteIndex L) :
    (∑ γ ∈ nativeConnectedRootedPolymers L root, a ^ γ.card) ≤
      1 / (1 - (257 : ℝ) ^ 2 * a) := by
  have hpower := native_connected_rooted_power_sum_le L a ha root
  let r : ℝ := (257 : ℝ) ^ 2 * a
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr_lt_one : r < 1 := by simpa [r] using hsmall
  have hden : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hrewrite :
      (∑ j ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1),
        (257 : ℝ) ^ (2 * j) * a ^ j) =
      ∑ j ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1), r ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [r]
    rw [mul_pow, ← pow_mul]
  have hgeom :
      (∑ j ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1), r ^ j) ≤
        1 / (1 - r) := by
    rw [geom_sum_eq hr_lt_one.ne]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right
      (sub_le_self 1 (pow_nonneg hr_nonneg _)) hden.le
  calc
    (∑ γ ∈ nativeConnectedRootedPolymers L root, a ^ γ.card) ≤
        ∑ j ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1),
          (257 : ℝ) ^ (2 * j) * a ^ j := hpower
    _ = ∑ j ∈ Finset.range (Fintype.card (NativePlaquetteIndex L) + 1), r ^ j := hrewrite
    _ ≤ 1 / (1 - r) := hgeom
    _ = 1 / (1 - (257 : ℝ) ^ 2 * a) := by rfl

theorem native_connected_rooted_activity_geometric_le
    (L : ℕ) [NeZero L] (β a : ℝ)
    (ha : Real.exp (|β| * 2) - 1 ≤ a)
    (hsmall : (257 : ℝ) ^ 2 * a < 1)
    (root : NativePlaquetteIndex L) :
    (∑ γ ∈ nativeConnectedRootedPolymers L root,
      |nativeConnectedPolymerActivity L β γ|) ≤
      1 / (1 - (257 : ℝ) ^ 2 * a) := by
  exact (native_connected_rooted_activity_sum_le L β a ha root).trans
    (native_connected_rooted_power_sum_geometric_le L a (by
      exact le_trans (sub_nonneg.mpr (Real.one_le_exp (by positivity))) ha) hsmall root)

end RequestProject.YangMills
