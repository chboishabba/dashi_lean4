import Mathlib
import YangMills.PreGapOSSemigroup
import YangMills.LiteralSU3WilsonSmallBetaClustering

/-!
# Fractional UV and generator-domain bridges

This file records the algebraic bridges with their real source hypotheses
visible.  It does not manufacture the missing Wilson comparison estimate,
the continuum semigroup, or an SU(3) character expansion.
-/

namespace RequestProject.YangMills

open Filter
open scoped Topology InnerProductSpace

/-! ## Fractional logarithmic rate -/

theorem log_rpow_three_halves_le_of_log_bound
    {β : ℝ} (hβ : 1 ≤ β)
    (hlog : Real.log β ≤ 6 * β ^ ((1 : ℝ) / 6)) :
    (Real.log β) ^ ((3 : ℝ) / 2) ≤
      (6 : ℝ) ^ ((3 : ℝ) / 2) * β ^ ((1 : ℝ) / 4) := by
  have hβ0 : 0 ≤ β := hβ.trans' (by norm_num)
  have hlog0 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hpow := Real.rpow_le_rpow hlog0 hlog (by norm_num : (0 : ℝ) ≤ 3 / 2)
  calc
    (Real.log β) ^ ((3 : ℝ) / 2) ≤
        (6 * β ^ ((1 : ℝ) / 6)) ^ ((3 : ℝ) / 2) := hpow
    _ = (6 : ℝ) ^ ((3 : ℝ) / 2) *
          (β ^ ((1 : ℝ) / 6)) ^ ((3 : ℝ) / 2) := by
      have h6 : (0 : ℝ) ≤ 6 := by norm_num
      have hβpow : 0 ≤ β ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hβ0 _
      exact Real.mul_rpow h6 hβpow
    _ = (6 : ℝ) ^ ((3 : ℝ) / 2) * β ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_mul hβ0]
      congr 1
      norm_num

theorem log_rpow_three_halves_le
    {β : ℝ} (hβ : 1 ≤ β) :
    (Real.log β) ^ ((3 : ℝ) / 2) ≤
      (6 : ℝ) ^ ((3 : ℝ) / 2) * β ^ ((1 : ℝ) / 4) := by
  apply log_rpow_three_halves_le_of_log_bound hβ
  have h := Real.log_le_rpow_div (show 0 ≤ β by linarith)
    (show (0 : ℝ) < 1 / 6 by norm_num)
  convert h using 1 <;> ring_nf

theorem fractional_log_sqrt_remainder_le
    {β K : ℝ} (hβ : 1 ≤ β) (hK : 0 ≤ K)
    (hraw : 0 ≤ K * (Real.log β) ^ ((3 : ℝ) / 2) / Real.sqrt β)
    (hsqrt : Real.sqrt β = β ^ ((1 : ℝ) / 4) * β ^ ((1 : ℝ) / 4)) :
    K * (Real.log β) ^ ((3 : ℝ) / 2) / Real.sqrt β ≤
      (6 : ℝ) ^ ((3 : ℝ) / 2) * K / β ^ ((1 : ℝ) / 4) := by
  have hq : 0 < β ^ ((1 : ℝ) / 4) := by positivity
  have hlog := log_rpow_three_halves_le hβ
  calc
    K * (Real.log β) ^ ((3 : ℝ) / 2) / Real.sqrt β ≤
        K * ((6 : ℝ) ^ ((3 : ℝ) / 2) * β ^ ((1 : ℝ) / 4)) /
          Real.sqrt β := by
      gcongr
    _ = (6 : ℝ) ^ ((3 : ℝ) / 2) * K / β ^ ((1 : ℝ) / 4) := by
      rw [hsqrt]
      field_simp [ne_of_gt hq]

/-! The actual collar carrier must supply `hraw`; this record keeps that
same-object obligation explicit rather than replacing it with an axiom. -/

structure LiteralSU3FractionalUVComparisonSource where
  betaStar : ℝ
  K : ℝ
  error : ℝ → ℝ
  betaStar_pos : 0 < betaStar
  K_nonneg : 0 ≤ K
  raw_bound : ∀ β, max 1 betaStar ≤ β →
    error β ≤ K * (Real.log β) ^ ((3 : ℝ) / 2) / Real.sqrt β
  sqrt_factor : ∀ β, max 1 betaStar ≤ β →
    Real.sqrt β = β ^ ((1 : ℝ) / 4) * β ^ ((1 : ℝ) / 4)

theorem LiteralSU3FractionalUVComparisonSource.quarter_bound
    (source : LiteralSU3FractionalUVComparisonSource)
    {β : ℝ} (hβ : max 1 source.betaStar ≤ β) :
    source.error β ≤
      (6 : ℝ) ^ ((3 : ℝ) / 2) * source.K /
        β ^ ((1 : ℝ) / 4) := by
  have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hlog : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hsqrtpos : 0 < Real.sqrt β := Real.sqrt_pos.2 (by linarith)
  exact (source.raw_bound β hβ).trans
    (fractional_log_sqrt_remainder_le hβ1 source.K_nonneg
      (by
        exact div_nonneg
          (mul_nonneg source.K_nonneg (Real.rpow_nonneg hlog _))
          hsqrtpos.le)
      (source.sqrt_factor β hβ))

/-! ## Vacuum-orthogonal recovery -/

theorem vacuum_orthogonal_recovery_orthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ω φ : H) (hΩ : ⟪Ω, Ω⟫_ℝ = 1) :
    ⟪Ω, osCenteredWilsonVector Ω φ⟫_ℝ = 0 :=
  os_centered_wilson_orthogonal Ω φ hΩ

theorem vacuum_orthogonal_recovery_close
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {l : Filter ι} (Ω φ : ι → H)
    (hΩ : ∀ i, ‖Ω i‖ = 1)
    (hinner : Tendsto (fun i => |⟪Ω i, φ i⟫_ℝ|) l (𝓝 0)) :
    Tendsto (fun i => ‖osCenteredWilsonVector (Ω i) (φ i) - φ i‖)
      l (𝓝 0) := by
  have heq : (fun i => ‖osCenteredWilsonVector (Ω i) (φ i) - φ i‖) =
      (fun i => |⟪Ω i, φ i⟫_ℝ|) := by
    funext i
    simp [osCenteredWilsonVector, norm_smul, hΩ i, Real.norm_eq_abs]
  rw [heq]
  exact hinner

/-! ## Generator-domain gap bridge -/

theorem generator_gap_of_hasDerivAt_slope
    {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (f (0 + t) - f 0) ≤ t⁻¹ * (g (0 + t) - g 0)) :
    a ≤ b := by
  exact le_of_tendsto_of_tendsto
    hf.tendsto_slope_zero_right hg.tendsto_slope_zero_right hslope

theorem generator_gap_of_hasDerivAt_semigroup
    {m H n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    {f : ℝ → ℝ}
    (hderiv : HasDerivAt f (-H) 0)
    (hexp : HasDerivAt (fun t : ℝ => Real.exp (-m * t) * n)
      (-m * n) 0)
    (hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (f (0 + t) - f 0) ≤
        t⁻¹ * ((Real.exp (-m * (0 + t)) * n) -
          (Real.exp (-m * 0) * n))) :
    m * n ≤ H := by
  have hderiv_le : -H ≤ -m * n :=
    generator_gap_of_hasDerivAt_slope hderiv hexp hslope
  linarith

/-! ## Small-β character/polymer source boundary

The repository already contains a literal SU(3) small-β clustering theorem.
The character coefficients and polymer combinatorics are a separate source
interface, so the following record exposes exactly those inputs and derives
the advertised decay/KP consumers without pretending to compute coefficients
that are not present. -/

structure LiteralSU3SmallBetaCharacterSource where
  betaSC : ℝ
  sigmaRate : ℝ
  sigmaBase : ℝ
  cIR : ℝ
  betaSC_nonneg : 0 ≤ betaSC
  sigma_pos : 0 < sigmaRate
  sigma0_pos : 0 < sigmaBase
  sigma_gt_sigma0 : sigmaBase < sigmaRate
  characterWeight : ℕ → ℝ → ℝ
  character_bound : ∀ (lam : ℕ) (β : ℝ), 0 ≤ β → β ≤ betaSC →
    |characterWeight lam β| ≤ Real.exp (-sigmaRate * (lam : ℝ))
  polymerActivity : ℝ → Finset ℕ → ℝ
  polymer_bound : ∀ (β : ℝ) (X : Finset ℕ), 0 ≤ β → β ≤ betaSC →
    |polymerActivity β X| ≤ Real.exp (-cIR * (X.card : ℝ))
  kpBound : ℝ
  kp_nonneg : 0 ≤ kpBound
  kp_lt_one : kpBound < 1
  kp_sum_bound : ∀ (β : ℝ), 0 ≤ β → β ≤ betaSC → kpBound ≤ 1

theorem LiteralSU3SmallBetaCharacterSource.polymer_decay
    (source : LiteralSU3SmallBetaCharacterSource)
    {β : ℝ} {X : Finset ℕ} (hβ : 0 ≤ β) (hβsc : β ≤ source.betaSC) :
    |source.polymerActivity β X| ≤
      Real.exp (-source.cIR * (X.card : ℝ)) :=
  source.polymer_bound β X hβ hβsc

theorem LiteralSU3SmallBetaCharacterSource.kp_summable
    (source : LiteralSU3SmallBetaCharacterSource)
    {β : ℝ} (hβ : 0 ≤ β) (hβsc : β ≤ source.betaSC) :
    source.kpBound ≤ 1 :=
  source.kp_sum_bound β hβ hβsc

end RequestProject.YangMills
