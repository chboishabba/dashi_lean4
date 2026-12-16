import Synthesis.NavierStokesOriginalPressureGradientDistributionExact
import Synthesis.NavierStokesOriginalRawConvectionSummabilityExact

/-!
Section62: the same ORIGINAL raw quadratic source extends to a
weighted-l1 Fourier-test distribution. This is the unprojected
nonlinear term of the physical weak equation, not a new surrogate.

The energy bound gives sqrt(massSq k) growth of each raw Fourier
coefficient. A test coefficient weighted by that actual output
frequency therefore permits an absolutely convergent pairing.
No unproved global L2 bound for pressure or raw convection is used.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

def originalRawCoefficient (k : Lattice)
    (U : Lattice → CVec3) (i : Fin 3) : ℂ :=
  ∑' p : Lattice,
    -rawConvection (embedMode k) (U p) (U (k-p)) i

/-- The genuine output-frequency factor is the Euclidean length,
not a uniform k-independent bound. -/
theorem original_raw_coefficient_energy_bound
    (k : Lattice) (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (i : Fin 3) :
    ‖originalRawCoefficient k U i‖ ≤
      Real.sqrt (massSq (embedMode k)) * B := by
  classical
  obtain ⟨hs, hB⟩ := original_energy_product_summable k U B hE
  let C : ℝ := Real.sqrt (massSq (embedMode k))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hb (S : Finset Lattice) :
      (∑ p ∈ S,
        ‖-rawConvection (embedMode k) (U p) (U (k-p)) i‖) ≤
          C * B := by
    calc
      _ ≤ ∑ p ∈ S,
          C * (amplitude (U p) * amplitude (U (k-p))) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [norm_neg]
        calc
          ‖rawConvection (embedMode k) (U p) (U (k-p)) i‖ ≤
              amplitude (rawConvection (embedMode k) (U p) (U (k-p))) :=
                coord_norm_le_amplitude _ _
          _ ≤ C * (amplitude (U p) * amplitude (U (k-p))) := by
            simpa only [C, mul_assoc] using
              raw_cell_amplitude_bound (embedMode k) (U p) (U (k-p))
      _ = C * (∑ p ∈ S,
          amplitude (U p) * amplitude (U (k-p))) := by
        rw [Finset.mul_sum]
      _ ≤ C * B := by
        exact mul_le_mul_of_nonneg_left
          ((hs.sum_le_tsum S
            (fun p _ => mul_nonneg (amplitude_nonnegative _)
              (amplitude_nonnegative _))).trans hB) hC
  have hn : Summable (fun p : Lattice =>
      ‖-rawConvection (embedMode k) (U p) (U (k-p)) i‖) :=
    summable_of_sum_le (fun p => norm_nonneg _) hb
  unfold originalRawCoefficient
  exact (norm_tsum_le_tsum_norm hn).trans
    (Real.tsum_le_of_sum_le (fun p => norm_nonneg _) hb)

/-- The original nonlinear pressure-free coefficient is testable
with precisely the first-order Fourier weight, without asserting
square-summability of nonlinear outputs. -/
theorem original_raw_fourier_test_summable
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (i : Fin 3)
    (htest : Summable (fun k : Lattice =>
      ‖test k‖ * Real.sqrt (massSq (embedMode k)))) :
    Summable (fun k : Lattice =>
      test k * originalRawCoefficient k U i) := by
  have hB : 0 ≤ B := by simpa using hE ∅
  have ht := htest.mul_left B
  apply ht.of_norm_bounded
  intro k
  rw [norm_mul]
  have h := original_raw_coefficient_energy_bound k U B hE i
  calc
    ‖test k‖ * ‖originalRawCoefficient k U i‖ ≤
      ‖test k‖ * (Real.sqrt (massSq (embedMode k)) * B) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = B * (‖test k‖ * Real.sqrt (massSq (embedMode k))) := by ring

/-- Finite test vectors already carry the correct full raw
nonlinearity; this is the exact series coefficient in Section59. -/
theorem original_raw_momentum_source_eq
    (k : Lattice) (U : Lattice → CVec3) (i : Fin 3) :
    originalRawMomentumRHS k U i =
      originalRawCoefficient k U i -
        Complex.I * (embedMode k i : ℂ) * originalPressureSeries k U := by
  rfl

end
end DASHI.NavierStokes.PhysicalMixed
