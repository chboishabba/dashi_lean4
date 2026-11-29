import Synthesis.NavierStokesOriginalPressureFourierDistributionExact

/-!
Section61. The physically correct distributional pressure GRADIENT on
the original lattice, not a falsely assumed square-integrable
pressure Fourier series. A smooth periodic test supplies weighted
ℓ¹ Fourier coefficients; identifying those test coefficients with
actual torus smooth functions is the next analytic ownership step.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

/-- Each component of the original distributional pressure gradient,
retaining the actual Fourier phase and physical lattice index. -/
def originalPressureGradientCoefficient
    (k : Lattice) (U : Lattice → CVec3) (i : Fin 3) : ℂ :=
  Complex.I * (embedMode k i : ℂ) * originalPressureSeries k U

/-- The correct analytic premise is the weighted ℓ¹ norm of the
Fourier test coefficients, not an unrelated pressure L² premise. -/
theorem original_pressure_gradient_test_summable
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (i : Fin 3)
    (htest : Summable (fun k : Lattice =>
      ‖test k * (Complex.I * (embedMode k i : ℂ))‖)) :
    Summable (fun k : Lattice =>
      test k * originalPressureGradientCoefficient k U i) := by
  have hs := original_pressure_fourier_test_summable
    U B hE (fun k => test k * (Complex.I * (embedMode k i : ℂ))) htest
  simpa only [originalPressureGradientCoefficient, mul_assoc] using hs

/-- Original physical-phase pressure-gradient distribution pairing,
bounded by the original velocity energy times the correct
frequency-weighted test seminorm. -/
theorem original_pressure_gradient_test_bound
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (i : Fin 3)
    (htest : Summable (fun k : Lattice =>
      ‖test k * (Complex.I * (embedMode k i : ℂ))‖)) :
    ‖∑' k : Lattice,
      test k * originalPressureGradientCoefficient k U i‖ ≤
      B * ∑' k : Lattice,
        ‖test k * (Complex.I * (embedMode k i : ℂ))‖ := by
  have hb := original_pressure_fourier_test_bound
    U B hE (fun k => test k * (Complex.I * (embedMode k i : ℂ))) htest
  simpa only [originalPressureGradientCoefficient, mul_assoc] using hb

/-- No mean-mode pressure gradient can silently reappear. -/
theorem original_pressure_gradient_zero_mode
    (U : Lattice → CVec3) (i : Fin 3) :
    originalPressureGradientCoefficient 0 U i = 0 := by
  unfold originalPressureGradientCoefficient
  rw [original_pressure_zero_mode]
  ring

end
end DASHI.NavierStokes.PhysicalMixed
