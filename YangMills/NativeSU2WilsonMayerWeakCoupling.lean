import YangMills.NativeSU2WilsonHaarResponse

/-!
The native Wilson bare Mayer singleton does not vanish at weak coupling.
The Wilson action and Haar construction are attributed in the imported source:
K. Wilson, Phys. Rev. D 10 (1974), DOI: 10.1103/PhysRevD.10.2445.
The lower-bound argument is a DASHI reconstruction on that same carrier.
It does not claim failure of a specified KP condition or a clustering theorem.
-/
open Filter MeasureTheory
open scoped Topology
namespace RequestProject.YangMills

private lemma native_abs_exp_sub_one_le_exp_abs (t : ℝ) :
    |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg
      (by linarith [Real.one_le_exp ht] : (0 : ℝ) ≤ Real.exp t - 1)]
  · rw [abs_of_neg ht, abs_of_nonpos
      (by linarith [Real.exp_lt_one_iff.mpr ht] : Real.exp t - 1 ≤ 0)]
    have h1 := Real.add_one_le_exp t
    have h2 := Real.add_one_le_exp (-t)
    linarith

/-! Native activity input for a future KP specialization. -/
theorem native_wilson_mayer_activity_abs_le
    (L : ℕ) [NeZero L] (β : ℝ) (p : NativePlaquetteIndex L)
    (links : NativeLinks L) :
    |nativeWilsonMayerActivity L β p links| ≤ Real.exp (|β| * 2) - 1 := by
  unfold nativeWilsonMayerActivity nativeWilsonPlaquetteActivity
  change |Real.exp (-(β * nativeWilsonCost
      (nativePlaquette links p.1 p.2.1 p.2.2))) - 1| ≤
    Real.exp (|β| * 2) - 1
  refine le_trans (native_abs_exp_sub_one_le_exp_abs _) ?_
  have hc := native_wilson_cost_bounds
    (nativePlaquette links p.1 p.2.1 p.2.2)
  have harg : |-(β * nativeWilsonCost
      (nativePlaquette links p.1 p.2.1 p.2.2))| ≤ |β| * 2 := by
    rw [abs_neg, abs_mul]
    rw [abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_left hc.2 (abs_nonneg β)
  have he := Real.exp_le_exp.mpr harg
  linarith

theorem native_wilson_mayer_product_abs_le
    (L : ℕ) [NeZero L] (β : ℝ)
    (S : Finset (NativePlaquetteIndex L)) (links : NativeLinks L) :
    |∏ p ∈ S, nativeWilsonMayerActivity L β p links| ≤
      (Real.exp (|β| * 2) - 1) ^ S.card := by
  rw [Finset.abs_prod]
  calc
    ∏ p ∈ S, |nativeWilsonMayerActivity L β p links| ≤
        ∏ _p ∈ S, (Real.exp (|β| * 2) - 1) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact abs_nonneg _
      · intro p hp
        exact native_wilson_mayer_activity_abs_le L β p links
    _ = (Real.exp (|β| * 2) - 1) ^ S.card := by
      rw [Finset.prod_const]
theorem native_L2_positive_plaquette_cost_exists : ∃ links : NativeLinks 2, 0 < nativeWilsonPlaquetteObservable (0, 0, 1) links := by
  by_contra h
  push_neg at h
  have hz : ∀ links : NativeLinks 2, nativeWilsonPlaquetteObservable (0, 0, 1) links = 0 := by
    intro links
    have hnonneg := (native_wilson_plaquette_observable_bounds (0, 0, 1) links).1
    exact le_antisymm (h links) hnonneg
  have hf : @nativeWilsonCMP116Observable 2 (0, 0, 1) = 0 := by
    ext links
    exact hz links
  have hp := native_wilson_L2_plaquette_self_covariance_pos 0 (le_refl 0)
  rw [hf] at hp
  simp [nativeWilsonProbabilityCovariance] at hp
theorem native_L2_mayer_reference_integral_pos : 0 < ∫ links : NativeLinks 2,
    (1 - Real.exp (-nativeWilsonPlaquetteObservable (0, 0, 1) links))
    ∂((nativeProductLinkHaar 2 : ProbabilityMeasure (NativeLinks 2)) : Measure (NativeLinks 2)) := by
  let f : NativeLinks 2 → ℝ := fun links => 1 - Real.exp (-nativeWilsonPlaquetteObservable (0, 0, 1) links)
  let μ : Measure (NativeLinks 2) := nativeProductLinkHaar 2
  have hc : Continuous f := by
    dsimp [f]
    exact continuous_const.sub (Real.continuous_exp.comp (native_wilson_plaquette_observable_continuous (0, 0, 1)).neg)
  have hi : Integrable f μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : ∀ links, 0 ≤ f links := by
    intro links
    dsimp [f]
    have h := (native_wilson_plaquette_observable_bounds (0, 0, 1) links).1
    have : Real.exp (-nativeWilsonPlaquetteObservable (0, 0, 1) links) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr h)
    linarith
  have hsup : 0 < μ (Function.support f) := by
    have hopen : IsOpen (Function.support f) := isOpen_ne_fun hc continuous_const
    obtain ⟨links, hlinks⟩ := native_L2_positive_plaquette_cost_exists
    have hne : (Function.support f).Nonempty := by
      refine ⟨links, ?_⟩
      change 1 - Real.exp (-nativeWilsonPlaquetteObservable (0, 0, 1) links) ≠ 0
      have : Real.exp (-nativeWilsonPlaquetteObservable (0, 0, 1) links) < 1 := by
        simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hlinks)
      linarith
    exact native_product_link_haar_open_pos 2 hopen hne
  exact (integral_pos_iff_support_of_nonneg hn hi).2 hsup
theorem native_L2_mayer_singleton_uniform_lower_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 1 ≤ β →
    δ ≤ ∫ links : NativeLinks 2, -nativeWilsonMayerActivity 2 β (0, 0, 1) links
      ∂((nativeProductLinkHaar 2 : ProbabilityMeasure (NativeLinks 2)) : Measure (NativeLinks 2)) := by
  let μ : Measure (NativeLinks 2) := nativeProductLinkHaar 2
  let f : ℝ → NativeLinks 2 → ℝ := fun β links => 1 - Real.exp (-(β * nativeWilsonPlaquetteObservable (0, 0, 1) links))
  refine ⟨∫ links, f 1 links ∂μ, ?_, ?_⟩
  · simpa [f, μ] using native_L2_mayer_reference_integral_pos
  · intro β hβ
    have hc : ∀ b : ℝ, Continuous (f b) := by
      intro b
      exact continuous_const.sub (Real.continuous_exp.comp
        ((continuous_const.mul (native_wilson_plaquette_observable_continuous (0, 0, 1))).neg))
    have hi : ∀ b : ℝ, Integrable (f b) μ := fun b =>
      (hc b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle : ∀ links, f 1 links ≤ f β links := by
      intro links
      have hp := (native_wilson_plaquette_observable_bounds (0, 0, 1) links).1
      have hm : -(β * nativeWilsonPlaquetteObservable (0, 0, 1) links) ≤
          -(1 * nativeWilsonPlaquetteObservable (0, 0, 1) links) := by nlinarith
      have he := Real.exp_le_exp.mpr hm
      dsimp [f]
      linarith
    have h := integral_mono (hi 1) (hi β) hle
    simpa [f, μ, nativeWilsonMayerActivity, nativeWilsonPlaquetteActivity] using h
end RequestProject.YangMills
