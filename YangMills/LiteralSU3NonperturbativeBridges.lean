import Mathlib
import YangMills.LiteralSU3CoarsePlaquetteExtractionAdapter

/-!
# Nonperturbative bridge lemmas

These are source-independent transport results used by the Yang--Mills
roadmap.  They prove the finite scalar, asymptotic, and functional-analytic
parts without asserting the missing Wilson-family infrared or continuum
estimates.
-/

noncomputable section

namespace RequestProject.YangMills

open Filter Set

theorem realLinearMap_eq_mul_one
    (f : ℝ →ₗ[ℝ] ℝ) (x : ℝ) :
    f x = f 1 * x := by
  simpa [smul_eq_mul, mul_comm] using f.map_smul x 1

theorem realLinearMap_abs_bound
    (f : ℝ →ₗ[ℝ] ℝ) (x : ℝ) :
    |f x| ≤ |f 1| * |x| := by
  rw [realLinearMap_eq_mul_one, abs_mul]

theorem so4_rotational_defect_tendsto_zero
    (C : ℝ) :
    Tendsto
      (fun a : ℝ => C * a ^ 2 * Real.log (1 / a))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hratio :
      Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using
      (Real.tendsto_pow_log_div_mul_add_atTop
        1 0 1 (by norm_num : (1 : ℝ) ≠ 0))
  have hinv :
      Tendsto
        (fun a : ℝ => Real.log (1 / a) / (1 / a))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    by
      simpa [one_div] using hratio.comp tendsto_inv_nhdsGT_zero
  have hmul :
      Tendsto
        (fun a : ℝ => a * Real.log (1 / a))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp [ha0]
  have ha :
      Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod :
      Tendsto
        (fun a : ℝ => (a * Real.log (1 / a)) * a)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hmul.mul ha
  have hscaled :
      Tendsto
        (fun a : ℝ => C * ((a * Real.log (1 / a)) * a))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hprod.const_mul C
  convert hscaled using 1 <;> ring

theorem rg_pinned_fourPoint_lower_bound
    {κ Uphys Ua : ℝ}
    (hκ : 0 ≤ κ)
    (hphys : 2 * κ ≤ |Uphys|)
    (herr : |Ua - Uphys| ≤ κ) :
    κ ≤ |Ua| := by
  have htri : |Uphys| ≤ |Ua| + |Ua - Uphys| := by
    calc
      |Uphys| = |(Uphys - Ua) + Ua| := by
        congr 1
        ring
      _ ≤ |Uphys - Ua| + |Ua| := abs_add_le _ _
      _ = |Ua - Uphys| + |Ua| := by rw [abs_sub_comm]
      _ = |Ua| + |Ua - Uphys| := by ring
  linarith

theorem rg_pinned_fourPoint_lower_bound_eventually
    {U : ℝ → ℝ} {κ Uphys : ℝ}
    (hκ : 0 < κ)
    (hphys : 2 * κ ≤ |Uphys|)
    (hU : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 Uphys)) :
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), κ ≤ |U a| := by
  have hball :
      {x : ℝ | |x - Uphys| < κ} ∈ 𝓝 Uphys := by
    have hκ' : 0 < κ := hκ
    simpa [Metric.mem_ball, dist_eq] using
      (Metric.ball_mem_nhds Uphys hκ')
  filter_upwards [hU.eventually hball] with a ha
  apply rg_pinned_fourPoint_lower_bound (le_of_lt hκ) hphys
  exact le_of_lt ha

theorem os4_clustering_implies_unique_vacuum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : H} {U : ℕ → H → H}
    (hcluster : ∀ ψ : H, ⟪ψ, Ω⟫_ℝ = 0 →
      Tendsto (fun n : ℕ => ⟪ψ, U n ψ⟫_ℝ) atTop (𝓝 0))
    {ψ : H} (horth : ⟪ψ, Ω⟫_ℝ = 0)
    (hfixed : ∀ n : ℕ, U n ψ = ψ) :
    ψ = 0 := by
  have hcl := hcluster ψ horth
  have heq :
      (fun n : ℕ => ⟪ψ, U n ψ⟫_ℝ) =
        (fun _ : ℕ => ⟪ψ, ψ⟫_ℝ) := by
    funext n
    rw [hfixed n]
  rw [heq] at hcl
  have hinner : ⟪ψ, ψ⟫_ℝ = 0 :=
    tendsto_nhds_unique hcl tendsto_const_nhds
  have hnorm : ‖ψ‖ ^ 2 = 0 := by
    simpa [real_inner_self_eq_norm_sq] using hinner
  nlinarith [sq_nonneg ‖ψ‖]

theorem semigroup_gap_of_discrete_power_decay
    {φ : ℝ → ℝ} {m₀ N q : ℝ}
    (hzero : φ 0 = N)
    (hderiv : HasDerivAt φ (-q) 0)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      φ t ≤ Real.exp (-m₀ * t) * N) :
    m₀ * N ≤ q := by
  have hslope :
      Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 (-q)) :=
    hderiv.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (by
        intro t ht htzero
        exact (ne_of_gt ht) htzero))
  have hexp : HasDerivAt
      (fun t : ℝ => Real.exp (-m₀ * t)) (-m₀) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-m₀)).exp)
  have hright :
      Tendsto
        (fun t : ℝ => N * slope (fun s : ℝ => Real.exp (-m₀ * s)) 0 t)
        (𝓝[>] (0 : ℝ)) (𝓝 (N * (-m₀))) :=
    hexp.tendsto_slope_zero.const_mul N
  have hpoint :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        slope φ 0 t ≤
          N * slope (fun s : ℝ => Real.exp (-m₀ * s)) 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hφ := hdecay t htpos.le
    have hnum :
        φ t - φ 0 ≤ Real.exp (-m₀ * t) * N - N := by
      rw [hzero]
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum htpos.le
    simpa [slope, Real.exp_zero, hzero, sub_eq_add_neg,
      mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using hdiv
  have hlim := le_of_tendsto_of_tendsto' hslope hright hpoint
  linarith

end RequestProject.YangMills
