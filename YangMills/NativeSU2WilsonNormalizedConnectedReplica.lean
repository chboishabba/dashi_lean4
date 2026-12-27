import YangMills.NativeSU2WilsonClusterDecay

/-!
# Normalized marked connected replica clusters

Wilson/Haar calibration follows K. Wilson, *Confinement of quarks*, Phys. Rev.
D 10 (1974), DOI: 10.1103/PhysRevD.10.2445.  These are DASHI constructions on
the literal finite native carrier.  The cluster weight below retains both
observable marks and the Gibbs normalization; it is not the unmarked
one-replica activity used by the rejected bridge.
-/

namespace RequestProject.YangMills

open MeasureTheory
noncomputable section
open Classical

abbrev NativeConnectedReplicaCluster (L : ℕ) :=
  Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L)

noncomputable def nativeConnectedReplicaClusters
    {L : ℕ} [NeZero L]
    (p q : NativePlaquetteIndex L) :
    Finset (NativeConnectedReplicaCluster L) :=
  ((nativePlaquetteSet L).powerset ×ˢ (nativePlaquetteSet L).powerset).filter
    (fun x => nativeReplicaPairConnected x.1 x.2 p q)

noncomputable def nativeNormalizedConnectedReplicaClusterWeight
    {L : ℕ} [NeZero L]
    (β : ℝ) (p q : NativePlaquetteIndex L)
    (x : NativeConnectedReplicaCluster L) : ℝ :=
  (∫ uv : NativeLinks L × NativeLinks L,
      nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂
        nativeReplicaHaarPairMeasure) /
    (2 * (nativeWilsonPartition L β)^2)

theorem native_replica_pair_time_dist_lt_card_add_two
    (L : ℕ) [NeZero L]
    (p : NativePlaquetteIndex L) (time : ℕ)
    {x : NativeConnectedReplicaCluster L}
    (hx : x ∈ nativeConnectedReplicaClusters p
      (nativeTimeTranslateIndex p time)) :
    nativePeriodicTimeDistance L time < x.1.card + x.2.card + 2 := by
  classical
  let q : NativePlaquetteIndex L := nativeTimeTranslateIndex p time
  let T : Finset (NativePlaquetteIndex L) :=
    nativeReplicaPlaquetteUnion x.1 x.2 p q
  have hconn : (nativePlaquetteGraph T).Reachable
      ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩
      ⟨q, by simp [T, nativeReplicaPlaquetteUnion]⟩ := by
    exact (Finset.mem_filter.mp hx).2
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
  have hdist : nativePeriodicTimeDistance L time ≤
      (nativePlaquetteGraph T).dist
        ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩
        ⟨q, by simp [T, nativeReplicaPlaquetteUnion]⟩ := by
    rw [← hw]
    have hwalk := nativePeriodicTimeDistance_zmod_sub_le_walk_length w
    have hdiff : q.1 0 - p.1 0 = (time : ZMod L) := by
      simp [q, nativeTimeTranslateIndex, nativeTimeTranslateSite,
        Function.update]
    rw [hdiff, ZMod.val_natCast] at hwalk
    simpa [nativePeriodicTimeDistance] using hwalk
  have hdist_le : (nativePlaquetteGraph T).dist
        ⟨p, by simp [T, nativeReplicaPlaquetteUnion]⟩
        ⟨q, by simp [T, nativeReplicaPlaquetteUnion]⟩ ≤ w.bypass.length :=
    SimpleGraph.dist_le _
  have hpath : w.bypass.length < Fintype.card (↥T) :=
    (SimpleGraph.Walk.bypass_isPath w).length_lt
  have hcard : Fintype.card (↥T) = T.card := by
    simp
  have hTcard : T.card ≤ x.1.card + x.2.card + 2 := by
    dsimp [T, nativeReplicaPlaquetteUnion]
    calc
      (x.1 ∪ x.2 ∪ {p, q}).card ≤
          (x.1 ∪ x.2).card + ({p, q} : Finset (NativePlaquetteIndex L)).card :=
        Finset.card_union_le _ _
      _ ≤ x.1.card + x.2.card + 2 := by
        have hu := Finset.card_union_le x.1 x.2
        have hpair : ({p, q} : Finset (NativePlaquetteIndex L)).card ≤ 2 := by
          exact Finset.card_le_two
        omega
  omega

theorem native_replica_marked_component_q_mem_of_connected
    {L : ℕ} (Su Sv : Finset (NativePlaquetteIndex L))
    (p q : NativePlaquetteIndex L)
    (hconn : nativeReplicaPairConnected Su Sv p q) :
    q ∈ nativeReplicaMarkedComponent Su Sv p q := by
  apply mem_nativeComponentFinset_iff.mpr
  refine ⟨by simp [nativeReplicaPlaquetteUnion], ?_⟩
  exact (SimpleGraph.ConnectedComponent.eq.mpr hconn).symm

theorem native_normalized_connected_replica_cluster_weight_sum_eq_covariance
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L) :
    nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable p)
        (nativeWilsonCMP116Observable q) =
      ∑ x ∈ nativeConnectedReplicaClusters p q,
        nativeNormalizedConnectedReplicaClusterWeight β p q x := by
  have hZ : 0 < 2 * (nativeWilsonPartition L β)^2 := by
    have hpart := native_wilson_partition_pos L β hβ
    positivity
  have hmain := native_wilson_two_replica_connected_mayer_expansion
    L β hβ p q
  let D : ℝ := 2 * (nativeWilsonPartition L β)^2
  have hD : D ≠ 0 := by
    dsimp [D]
    exact hZ.ne'
  calc
    nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable p)
        (nativeWilsonCMP116Observable q) =
        (D * nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable p)
          (nativeWilsonCMP116Observable q)) / D := by
      field_simp [hD]
    _ = (∑ x ∈ nativeConnectedReplicaClusters p q,
        ∫ uv : NativeLinks L × NativeLinks L,
          nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂
            nativeReplicaHaarPairMeasure) / D := by
      rw [show D = 2 * (nativeWilsonPartition L β)^2 by rfl, hmain,
        show nativeConnectedReplicaClusters p q =
          ((nativePlaquetteSet L).powerset ×ˢ
            (nativePlaquetteSet L).powerset).filter
            (fun x => nativeReplicaPairConnected x.1 x.2 p q) by rfl]
    _ = ∑ x ∈ nativeConnectedReplicaClusters p q,
        nativeNormalizedConnectedReplicaClusterWeight β p q x := by
      rw [show nativeConnectedReplicaClusters p q =
          ((nativePlaquetteSet L).powerset ×ˢ
            (nativePlaquetteSet L).powerset).filter
            (fun x => nativeReplicaPairConnected x.1 x.2 p q) by rfl]
      simp only [nativeNormalizedConnectedReplicaClusterWeight]
      change (∑ x ∈ ((nativePlaquetteSet L).powerset ×ˢ
          (nativePlaquetteSet L).powerset).filter
            (fun x => nativeReplicaPairConnected x.1 x.2 p q),
          ∫ uv : NativeLinks L × NativeLinks L,
            nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂
              nativeReplicaHaarPairMeasure) /
          (2 * (nativeWilsonPartition L β)^2) = _
      rw [Finset.sum_div]

theorem native_normalized_connected_replica_cluster_weight_denominator_pos
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    0 < 2 * (nativeWilsonPartition L β)^2 := by
  have hpart := native_wilson_partition_pos L β hβ
  positivity

theorem native_normalized_connected_replica_cluster_weight_abs_le
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L)
    (x : NativeConnectedReplicaCluster L) :
    |nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
      4 * (Real.exp (|β| * 2) - 1) ^ (x.1.card + x.2.card) /
        (2 * (nativeWilsonPartition L β)^2) := by
  let a : ℝ := Real.exp (|β| * 2) - 1
  have ha : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hbound :
      |∫ uv : NativeLinks L × NativeLinks L,
        nativeReplicaMayerIntegrand β p q x.1 x.2 uv ∂
          nativeReplicaHaarPairMeasure| ≤
        4 * a ^ (x.1.card + x.2.card) := by
    let μ : Measure (NativeLinks L × NativeLinks L) :=
      nativeReplicaHaarPairMeasure
    letI : IsProbabilityMeasure μ := by
      dsimp [μ, nativeReplicaHaarPairMeasure]
      infer_instance
    have hconst := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := μ)
      (f := fun uv : NativeLinks L × NativeLinks L =>
        nativeReplicaMayerIntegrand β p q x.1 x.2 uv)
      (C := 4 * a ^ (x.1.card + x.2.card)) ?_
    · simpa [μ, Real.norm_eq_abs, measure_univ] using hconst
    · refine Filter.Eventually.of_forall (fun uv => ?_)
      have hp₁ := native_wilson_plaquette_observable_bounds p uv.1
      have hp₂ := native_wilson_plaquette_observable_bounds p uv.2
      have hq₁ := native_wilson_plaquette_observable_bounds q uv.1
      have hq₂ := native_wilson_plaquette_observable_bounds q uv.2
      have hdp :
          |(nativeWilsonCMP116Observable p) uv.1 -
              (nativeWilsonCMP116Observable p) uv.2| ≤ 2 := by
        change |nativeWilsonPlaquetteObservable p uv.1 -
          nativeWilsonPlaquetteObservable p uv.2| ≤ 2
        rw [abs_le]
        constructor <;> linarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
      have hdq :
          |(nativeWilsonCMP116Observable q) uv.1 -
              (nativeWilsonCMP116Observable q) uv.2| ≤ 2 := by
        change |nativeWilsonPlaquetteObservable q uv.1 -
          nativeWilsonPlaquetteObservable q uv.2| ≤ 2
        rw [abs_le]
        constructor <;> linarith [hq₁.1, hq₁.2, hq₂.1, hq₂.2]
      have hprod₁ := native_wilson_mayer_product_abs_le L β x.1 uv.1
      have hprod₂ := native_wilson_mayer_product_abs_le L β x.2 uv.2
      dsimp [nativeReplicaMayerIntegrand]
      rw [abs_mul, abs_mul, abs_mul]
      calc
        |(nativeWilsonCMP116Observable p) uv.1 -
              (nativeWilsonCMP116Observable p) uv.2| *
            |(nativeWilsonCMP116Observable q) uv.1 -
              (nativeWilsonCMP116Observable q) uv.2| *
            |∏ r ∈ x.1, nativeWilsonMayerActivity L β r uv.1| *
            |∏ r ∈ x.2, nativeWilsonMayerActivity L β r uv.2| ≤
          2 * 2 * (a ^ x.1.card) * (a ^ x.2.card) := by
            gcongr
        _ = 4 * a ^ (x.1.card + x.2.card) := by
          calc
            2 * 2 * (a ^ x.1.card) * (a ^ x.2.card) =
                4 * ((a ^ x.1.card) * (a ^ x.2.card)) := by ring
            _ = 4 * a ^ (x.1.card + x.2.card) := by
              rw [← pow_add]
  have hden : 0 < 2 * (nativeWilsonPartition L β)^2 :=
    native_normalized_connected_replica_cluster_weight_denominator_pos L β hβ
  unfold nativeNormalizedConnectedReplicaClusterWeight
  rw [abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (by simpa [a] using hbound) hden.le

theorem native_wilson_periodic_half_rate_of_normalized_connected_replica_localization
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p : NativePlaquetteIndex L) (time : ℕ)
    (shellCharge : NativeConnectedReplicaCluster L → ℝ)
    (hpoint : ∀ x ∈ nativeConnectedReplicaClusters p
        (nativeTimeTranslateIndex p time),
      |nativeNormalizedConnectedReplicaClusterWeight β p
          (nativeTimeTranslateIndex p time) x| ≤ shellCharge x)
    (hshell : (∑ x ∈ nativeConnectedReplicaClusters p
        (nativeTimeTranslateIndex p time), shellCharge x) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L time) :
    |nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable p)
        (nativeWilsonCMP116TimeTranslate p time)| ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L time := by
  let q : NativePlaquetteIndex L := nativeTimeTranslateIndex p time
  have hobs : nativeWilsonCMP116TimeTranslate p time =
      nativeWilsonCMP116Observable q := by
    unfold nativeWilsonCMP116TimeTranslate nativeWilsonTimeTranslateFamily
      nativeWilsonCMP116Observable q
    rfl
  rw [hobs]
  rw [native_normalized_connected_replica_cluster_weight_sum_eq_covariance
    L β hβ p q]
  calc
    |∑ x ∈ nativeConnectedReplicaClusters p q,
        nativeNormalizedConnectedReplicaClusterWeight β p q x| ≤
        ∑ x ∈ nativeConnectedReplicaClusters p q,
          |nativeNormalizedConnectedReplicaClusterWeight β p q x| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ nativeConnectedReplicaClusters p q, shellCharge x := by
      exact Finset.sum_le_sum hpoint
    _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L time := by
      exact hshell

end
end RequestProject.YangMills
