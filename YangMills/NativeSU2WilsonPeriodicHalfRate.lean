import YangMills.NativeSU2WilsonHaarResponse

/-!
# Native periodic Wilson half-rate consumer

This is a DASHI source-facing consumer for the CMP116 half-rate.  It keeps the
finite torus distance, the volume-uniform constant, and the lattice exponent
`log 2` explicit, then reuses the checked fixed-separation limit theorem.  It
does not construct the half-rate estimate itself.

The physical conversion of the lattice exponent is owned by
`HalfRatePhysicalTimeNormalization` and the Agda
`BalabanClayPhysicalScaleExponentExact` surface.
-/

namespace RequestProject.YangMills

/-! Native W1/W3 aggregation: a connected-cluster covariance identity plus
pointwise localization and a shell-charge sum produces the finite half-rate.
The three inputs remain explicit source obligations. -/
theorem native_wilson_periodic_half_rate_of_pointwise_localization
    {Cluster : Type*} [DecidableEq Cluster]
    (L t : ℕ) (covariance : ℝ) (clusters : Finset Cluster)
    (weight shellCharge : Cluster → ℝ)
    (hCov : covariance = ∑ c ∈ clusters, weight c)
    (hPoint : ∀ c ∈ clusters, |weight c| ≤ shellCharge c)
    (hShell : (∑ c ∈ clusters, shellCharge c) ≤ 1 / 4 *
      (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L t) :
    |covariance| ≤ 1 / 4 * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L t := by
  rw [hCov]
  calc
    |∑ c ∈ clusters, weight c| ≤ ∑ c ∈ clusters, |weight c| := by
      exact Finset.abs_sum_le_sum_abs weight clusters
    _ ≤ ∑ c ∈ clusters, shellCharge c := by
      exact Finset.sum_le_sum hPoint
    _ ≤ 1 / 4 * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L t := hShell

theorem native_wilson_periodic_half_rate_of_native_pointwise_localization
    {Cluster : Type*} [DecidableEq Cluster]
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativeInfinitePlaquetteIndex) (t : ℕ)
    (clusters : Finset Cluster) (weight shellCharge : Cluster → ℝ)
    (hCov : nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
        (nativeWilsonCMP116TimeTranslate
          (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t) =
      ∑ c ∈ clusters, weight c)
    (hPoint : ∀ c ∈ clusters, |weight c| ≤ shellCharge c)
    (hShell : (∑ c ∈ clusters, shellCharge c) ≤ 1 / 4 *
      (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L t) :
    |nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
        (nativeWilsonCMP116TimeTranslate
          (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t)| ≤
      1 / 4 * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L t := by
  exact native_wilson_periodic_half_rate_of_pointwise_localization
    L t _ clusters weight shellCharge hCov hPoint hShell

theorem native_wilson_periodic_half_rate_fixed_separation_clustering
    (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativeInfinitePlaquetteIndex) (t : ℕ)
    (covInf : ℝ)
    (hPeriodicHalf : ∀ L : ℕ, [NeZero L] →
      |nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
          (nativeWilsonCMP116TimeTranslate (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t)| ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ nativePeriodicTimeDistance L t)
    (hTendsto : Filter.Tendsto
      (fun L : ℕ =>
        if hL : 0 < L then
          @nativeWilsonInfinitePushforwardCovariance L ⟨Nat.ne_of_gt hL⟩ β hβ
            (nativeInfinitePlaquetteObservable p)
            (nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t))
        else 0)
      Filter.atTop (nhds covInf)) :
    |covInf| ≤ (1 / 4 : ℝ) * Real.exp (-Real.log 2 * (t : ℝ)) := by
  apply native_wilson_periodic_distance_fixed_separation_clustering
    β hβ p q t (1 / 4 : ℝ) (Real.log 2) covInf
    (fun L hL => ?_) hTendsto
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h := hPeriodicHalf L
  rw [hhalf, ← Real.exp_nat_mul] at h
  convert h using 1 <;> ring

end RequestProject.YangMills
