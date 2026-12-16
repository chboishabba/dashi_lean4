import Synthesis.NavierStokesOriginalRawFourierDistributionExact
import Synthesis.NavierStokesOriginalPressureGradientDistributionExact

/-!
Section63: source-level completion of the ORIGINAL physical Fourier
momentum distribution against all tests with the two genuine
first-order seminorms. It reuses the exact raw Fourier coefficient
and the canonical pressure gradient on one common k.

The original NS velocity, output index and signed complex phases
remain unchanged. We do not assert that every arbitrarily supplied
lattice sequence is a smooth torus test. The spatial Fourier transform
and distributional pairing against C∞(T³) remain a separate analytic
identification proof.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

/-- A single first-order Fourier test controls both original nonlinear
convection and original pressure gradient. This is not an assumed
source forcing or a new pressure function. -/
theorem original_raw_momentum_fourier_test_summable
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (i : Fin 3)
    (hraw : Summable (fun k : Lattice =>
      ‖test k‖ * Real.sqrt (massSq (embedMode k))))
    (hpressure : Summable (fun k : Lattice =>
      ‖test k * (Complex.I * (embedMode k i : ℂ))‖)) :
    Summable (fun k : Lattice =>
      test k * originalRawMomentumRHS k U i) := by
  have hr := original_raw_fourier_test_summable U B hE test i hraw
  have hp := original_pressure_gradient_test_summable
    U B hE test i hpressure
  have hs : Summable (fun k : Lattice =>
      test k * originalRawCoefficient k U i -
      test k * originalPressureGradientCoefficient k U i) :=
    hr.sub hp
  convert hs using 1
  funext k
  rw [original_raw_momentum_source_eq]
  unfold originalPressureGradientCoefficient
  ring

/-- This is the exact finite test identity transported to every
absolutely convergent test sequence, by summing the same original
pointwise coefficients. No limiting argument is concealed in the
result: both infinite sums are independently proved summable. -/
theorem original_raw_momentum_fourier_test_split
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (i : Fin 3)
    (hraw : Summable (fun k : Lattice =>
      ‖test k‖ * Real.sqrt (massSq (embedMode k))))
    (hpressure : Summable (fun k : Lattice =>
      ‖test k * (Complex.I * (embedMode k i : ℂ))‖)) :
    (∑' k : Lattice, test k * originalRawMomentumRHS k U i) =
      (∑' k : Lattice, test k * originalRawCoefficient k U i) -
      (∑' k : Lattice,
        test k * originalPressureGradientCoefficient k U i) := by
  have hr := original_raw_fourier_test_summable U B hE test i hraw
  have hp := original_pressure_gradient_test_summable
    U B hE test i hpressure
  rw [← hr.tsum_sub hp]
  congr 1
  funext k
  rw [original_raw_momentum_source_eq]
  unfold originalPressureGradientCoefficient
  ring

end
end DASHI.NavierStokes.PhysicalMixed
