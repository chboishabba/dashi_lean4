import Synthesis.NavierStokesOriginalSelectedPressureIntegralLimitExact
import Synthesis.NavierStokesOriginalModalRawPressureSplitExact

/-! Original periodic Fourier momentum in raw coordinates with its
actual longitudinal pressure. This is a coefficient-level integral
equation, not a physical-space Fourier reconstruction or regularity. -/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open Set MeasureTheory
open scoped BigOperators
noncomputable section

def originalRawMomentumRHS (k : Lattice) (U : Lattice → CVec3)
    (i : Fin 3) : ℂ :=
  (∑' p : Lattice,
    -rawConvection (embedMode k) (U p) (U (k-p)) i) -
  Complex.I * (embedMode k i : ℂ) * originalPressureSeries k U

theorem original_raw_momentum_eq_projected
    (k : Lattice) (hk : k ≠ 0) (U : Lattice → CVec3)
    (B : ℝ)
    (hE : ∀ S : Finset Lattice, ∑ p ∈ S, phaseMass (U p) ≤ B)
    (i : Fin 3) :
    originalRawMomentumRHS k U i = modeForceSeries k U i := by
  exact (original_modal_raw_pressure_split k hk U B hE i).symm

theorem original_raw_momentum_primitive_eq
    (T B : ℝ) (hT : 0 ≤ T)
    (V : Lattice → ℝ → CVec3)
    (hE : ∀ t ∈ Icc (0:ℝ) T, ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (V p t) ≤ B)
    (k : Lattice) (hk : k ≠ 0) (i : Fin 3) :
    (∫ t in 0..T,
      originalRawMomentumRHS k (fun p => V p t) i) =
    (∫ t in 0..T,
      modeForceSeries k (fun p => V p t) i) := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) T := by
    rw [uIcc_of_le hT] at ht
    exact ht
  exact original_raw_momentum_eq_projected k hk
    (fun p => V p t) B (hE t ht') i

theorem original_raw_momentum_integral_equation
    (ν B T : ℝ) (hT : 0 ≤ T)
    (u₀ : Lattice → CVec3)
    (V : Lattice → ℝ → CVec3)
    (hE : ∀ t ∈ Icc (0:ℝ) T, ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (V p t) ≤ B)
    (hmodal : ∀ k ≠ 0, ∀ i, ∀ t ∈ Icc (0:ℝ) T,
      V k t i =
        u₀ k i +
        (-((ν * massSq (embedMode k) : ℝ) : ℂ)) *
          (∫ s in 0..t, V k s i) +
        ∫ s in 0..t,
          modeForceSeries k (fun p => V p s) i)
    (k : Lattice) (hk : k ≠ 0) (i : Fin 3)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    V k t i =
      u₀ k i +
      (-((ν * massSq (embedMode k) : ℝ) : ℂ)) *
        (∫ s in 0..t, V k s i) +
      ∫ s in 0..t,
        originalRawMomentumRHS k (fun p => V p s) i := by
  rw [original_raw_momentum_primitive_eq t B ht.1 V
    (fun s hs => hE s ⟨hs.1, hs.2.trans ht.2⟩) k hk i]
  exact hmodal k hk i t ht

/-- Existential original Galerkin-selected velocity, with both the
same energy bound and the unprojected nonlinear/pressure integral
equation. It is obtained directly from original_periodic_modal_integral_limit
and does not postulate a pressure field or a new velocity. -/
theorem original_selected_raw_momentum_integral_witness
    (ν B T : ℝ) (hν : 0 < ν) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (u₀ : Lattice → CVec3) (hmean : u₀ 0 = 0)
    (hr : ∀ k i, u₀ (-k) i = star (u₀ k i))
    (ht : ∀ k, outputDot (embedMode k) (u₀ k) = 0)
    (hE : ∀ S : Finset Lattice,
      ∑ k ∈ S, phaseMass (u₀ k) ≤ B) :
    ∃ V : Lattice → ℝ → CVec3,
      (∀ t ∈ Icc (0:ℝ) T, ∀ S : Finset Lattice,
        ∑ k ∈ S, phaseMass (V k t) ≤ B) ∧
      (∀ k ≠ 0, ∀ i, ∀ t ∈ Icc (0:ℝ) T,
        V k t i = u₀ k i +
          (-((ν * massSq (embedMode k) : ℝ) : ℂ)) *
            (∫ s in 0..t, V k s i) +
          ∫ s in 0..t,
            originalRawMomentumRHS k (fun p => V p s) i) := by
  obtain ⟨X, σ, hσ, V, hx, hd, hv, hinit, hEV, hconv,
      hzero, htr, hreal, hs, hsmall, hmodal⟩ :=
    original_periodic_modal_integral_limit ν B T hν hB hT
      u₀ hmean hr ht hE
  refine ⟨V, hEV, ?_⟩
  intro k hk i t ht'
  exact original_raw_momentum_integral_equation
    ν B T hT u₀ V hEV hmodal k hk i t ht'

end
end DASHI.NavierStokes.PhysicalMixed
