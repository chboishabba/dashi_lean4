import Synthesis.NavierStokesOriginalIntegratedPressureDifferenceExact
import Synthesis.NavierStokesIntegratedModalStrongLimitExact

/-! Directly consume the SAME original selected strong modal limit.
No pressure convergence hypothesis, no new velocity, no cutoff
frequency constant. The limit exists because E_n → 0 and the original
fixed-energy envelope makes the two-input pressure uniformly stable.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open DASHI.NavierStokes.RealContinuation
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem original_pressure_integral_limit_of_modal_error
    (T B : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (U : ℕ → Lattice → ℝ → CVec3)
    (V : Lattice → ℝ → CVec3)
    (hcU : ∀ n k, ContinuousOn (U n k) (Icc 0 T))
    (hcV : ∀ k, ContinuousOn (V k) (Icc 0 T))
    (hEU : ∀ n t, t ∈ Icc 0 T → ∀ S : Finset Lattice,
       ∑ p ∈ S, phaseMass (U n p t) ≤ B)
    (hEV : ∀ t, t ∈ Icc 0 T → ∀ S : Finset Lattice,
       ∑ p ∈ S, phaseMass (V p t) ≤ B)
    (herrors : ∀ n, Summable (fun p : Lattice =>
       ∫ t in 0..T, phaseMass (U n p t - V p t)))
    (hsmall : Tendsto (fun n =>
       ∑' p : Lattice, ∫ t in 0..T, phaseMass (U n p t - V p t))
       atTop (𝓝 0))
    (k : Lattice) :
    Tendsto (fun n =>
      ∫ t in 0..T, originalPressureSeries k (fun p => U n p t))
      atTop (𝓝 (∫ t in 0..T,
         originalPressureSeries k (fun p => V p t))) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hBT : 0 ≤ B*T := mul_nonneg hB hT
  let ε := δ/(4*(B*T+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεBT : ε*(B*T) ≤ δ/4 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 4*(B*T+1))).2
    nlinarith
  have hεδ : 0 < ε*δ/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hsmall (ε*δ/2) hεδ] with n hn
  have he0 :
      0 ≤ ∑' p : Lattice,
        ∫ t in 0..T, phaseMass (U n p t - V p t) := by
    apply tsum_nonneg
    intro p
    exact intervalIntegral.integral_nonneg_of_forall hT
      (fun t => phaseMass_nonneg _)
  have herr :
      (∑' p : Lattice, ∫ t in 0..T,
        phaseMass (U n p t - V p t)) < ε*δ/2 := by
    simpa [Real.dist_eq, abs_of_nonneg he0] using hn
  have hp := integrated_original_pressure_difference T B hT
    (U n) V (hcU n) hcV (hEU n) hEV
    (herrors n) k ε hε
  rw [dist_eq_norm]
  apply lt_of_le_of_lt hp
  have hediv : (∑' p : Lattice, ∫ t in 0..T,
      phaseMass (U n p t - V p t))/ε < δ/2 :=
    (div_lt_iff₀ hε).mpr (by nlinarith [herr])
  linarith

/-- Final direct bridge: selected original Galerkin energy+weighted
dissipation+pointwise modal convergence ALREADY imply integrated
strong error convergence. Consume it to obtain convergence of the
ORIGINAL longitudinal pressure coefficient primitives at every k. -/
theorem original_selected_modal_pressure_integral_limit
    (T B D : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (U : ℕ → Lattice → ℝ → CVec3)
    (V : Lattice → ℝ → CVec3)
    (hc : ∀ n k, ContinuousOn (U n k) (Icc 0 T))
    (hv : ∀ k, ContinuousOn (V k) (Icc 0 T))
    (hconv : ∀ k t, t ∈ Icc 0 T →
       Tendsto (fun n => U n k t) atTop (𝓝 (V k t)))
    (hE : ∀ n t, t ∈ Icc 0 T → ∀ S : Finset Lattice,
       ∑ p ∈ S, phaseMass (U n p t) ≤ B)
    (hIntD : ∀ n (S : Finset Lattice),
       ∑ p ∈ S, (∫ t in 0..T,
         massSq (embedMode p)*phaseMass (U n p t)) ≤ D)
    (k : Lattice) :
    Tendsto (fun n =>
      ∫ t in 0..T, originalPressureSeries k (fun p => U n p t))
      atTop (𝓝 (∫ t in 0..T,
         originalPressureSeries k (fun p => V p t))) := by
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) (S : Finset Lattice) :
      ∑ p ∈ S, phaseMass (V p t) ≤ B := by
    apply finite_mass_limit
      (fun n p => phaseMass (U n p t))
      (fun p => phaseMass (V p t))
      (fun p => phaseMass_continuous.continuousAt.tendsto.comp
        (hconv p t ht)) B (fun n S => hE n t ht S) S
  obtain ⟨hs, hsmall⟩ := integrated_modal_strong_limit
    T B D hT hB hD U V hc hv hconv hE hIntD
  exact original_pressure_integral_limit_of_modal_error
    T B hT hB U V hc hv hE hV hs hsmall k

end
end DASHI.NavierStokes.PhysicalMixed
