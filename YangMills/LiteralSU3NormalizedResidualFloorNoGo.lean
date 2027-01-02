import Mathlib

/-!
# No uniform positive residual floor at zero coupling

## Source attribution

The literal lattice Wilson action and product Haar measure follow
K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974), 2445-2459,
DOI `10.1103/PhysRevD.10.2445`, and K. Osterwalder and E. Seiler,
*Gauge field theories on a lattice*, Ann. Phys. 110 (1978), 440-471,
DOI `10.1016/0003-4916(78)90039-8`.

## Corrected scope

At `533b7903f`, `LiteralSU3NormalizedResidualFloor` in
`YangMills.LiteralSU3CollarSourceNativeStep` was a DASHI source-native L5
interface whose `residual : ℕ → ℝ → ℝ` was an unconstrained parameter and
whose `uniform` field demanded one `δG > 0` with
`∀ (L : ℕ) (β : ℝ), 0 < β → δG ≤ residual L β`. The current branch head
corrects that scope: it defines `su3NormalizedWilsonResidual`,
ties `residual` to it via `residual_is_wilson`, and restricts `uniform` to
`su3PhysicalLattice L` and `beta₀ ≤ β` with `0 < beta₀`, plus the explicit
`su3_no_uniform_floor_for_zero_observable` counterexample.

The declarations below are a DASHI negative-control reconstruction, not a
physical residual construction. They prove that any residual with a
zero-coupling right limit `Tendsto (residual L) (𝓝[>] 0) (𝓝 0)` for a single
lattice size `L` is incompatible with the old `∀ L β, 0 < β → δG ≤ residual L β`
quantifier, and hence explain the positive threshold `beta₀ > 0` in the
corrected `uniform` field. They do not assert that the actual
`su3NormalizedWilsonResidual` tends to zero at `β → 0⁺`, nor do they construct
a floor inhabitant. The closest proved positive lower bound remains
`YangMills.NativeSU2WilsonMayerWeakCoupling.native_L2_mayer_singleton_uniform_lower_bound`
(`1 ≤ β`, SU(2), `L = 2`, unnormalized Mayer singleton).

This module imports only `Mathlib` so that the negative control does not depend
on the currently uncompilable imported YangMills chain on the pinned
`v4.28.0` toolchain; the hypothesis `huniform` below is verbatim the
`uniform` field of `LiteralSU3NormalizedResidualFloor`.
-/

open Filter Topology

namespace RequestProject.YangMills

/-- A real function with right limit zero at the origin has no strictly
positive lower bound on all positive arguments. -/
theorem no_pos_lower_bound_of_tendsto_zero_within_pos
    (f : ℝ → ℝ) (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → δ ≤ f β := by
  rintro ⟨δ, hδ, hfloor⟩
  have hsmall : ∀ᶠ β in 𝓝[>] (0 : ℝ), f β < δ / 2 :=
    hf.eventually (Iio_mem_nhds (half_pos hδ))
  have hpos : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β := self_mem_nhdsWithin
  rcases (hsmall.and hpos).exists with ⟨β, hβsmall, hβpos⟩
  have hδle : δ ≤ f β := hfloor β hβpos
  linarith

/-- No `LiteralSU3NormalizedResidualFloor`-style uniform floor
(`0 < δG` and `∀ L β, 0 < β → δG ≤ residual L β`) can hold for a residual
whose restriction to some lattice size `L` tends to `0` as `β → 0⁺`. -/
theorem no_uniform_pos_residual_floor_of_tendsto_zero
    (residual : ℕ → ℝ → ℝ) (δG : ℝ) (hδG : 0 < δG)
    (huniform : ∀ (L : ℕ) (β : ℝ), 0 < β → δG ≤ residual L β)
    (L : ℕ) (hlim : Tendsto (residual L) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    False :=
  (no_pos_lower_bound_of_tendsto_zero_within_pos (residual L) hlim)
    ⟨δG, hδG, fun β hβ => huniform L β hβ⟩

end RequestProject.YangMills
