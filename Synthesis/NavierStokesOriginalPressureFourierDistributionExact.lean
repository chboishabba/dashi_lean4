import Synthesis.NavierStokesOriginalAllModeFiniteFourierTestExact
import Synthesis.NavierStokesOriginalPressureEnergyEnvelopeExact

/-!
Section 60: Fourier distribution pressure pairing, original carrier.

The energy budget controls every original pressure mode separately,
rather than giving a false spatial L² norm of pressure. Therefore
ℓ¹ Fourier test weights suffice for an absolutely convergent
distributional pressure pairing. This is the exact correct functional
class for smooth periodic tests at fixed time. The identification of
the test coefficients with smooth torus functions and physical Fourier
transform remains a separate analytic construction.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

/-- A bounded Fourier coefficient field defines an absolutely
convergent scalar pairing against every ℓ¹ test sequence. -/
theorem original_pressure_fourier_test_summable
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ)
    (htest : Summable (fun k => ‖test k‖)) :
    Summable (fun k : Lattice =>
      test k * originalPressureSeries k U) := by
  have hB : 0 ≤ B := by
    simpa using hE ∅
  have hnorm (k : Lattice) :
      ‖test k * originalPressureSeries k U‖ ≤
        B * ‖test k‖ := by
    rw [norm_mul]
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left
        (original_pressure_energy_envelope k U B hE).2
        (norm_nonneg (test k))
  exact (htest.mul_left B).of_norm_bounded hnorm

/-- The same pressure construction is bounded by the ORIGINAL input
energy budget times the true ℓ¹ Fourier test norm. This does not
invent square-integrability of pressure across output frequencies. -/
theorem original_pressure_fourier_test_bound
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ)
    (htest : Summable (fun k => ‖test k‖)) :
    ‖∑' k : Lattice,
        test k * originalPressureSeries k U‖ ≤
      B * (∑' k : Lattice, ‖test k‖) := by
  have hB : 0 ≤ B := by simpa using hE ∅
  have hfin (S : Finset Lattice) :
      ∑ k ∈ S, ‖test k * originalPressureSeries k U‖ ≤
        B * (∑' k : Lattice, ‖test k‖) := by
    calc
      _ ≤ ∑ k ∈ S, B * ‖test k‖ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        simpa [mul_comm] using
          mul_le_mul_of_nonneg_left
            (original_pressure_energy_envelope k U B hE).2
            (norm_nonneg (test k))
      _ = B * ∑ k ∈ S, ‖test k‖ := by rw [Finset.mul_sum]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (htest.sum_le_tsum S (fun k _ => norm_nonneg (test k)))
          hB
  have hs := original_pressure_fourier_test_summable U B hE test htest
  have hn : Summable (fun k : Lattice =>
      ‖test k * originalPressureSeries k U‖) :=
    summable_of_sum_le (fun k => norm_nonneg _) hfin
  exact (norm_tsum_le_tsum_norm hn).trans
    (Real.tsum_le_of_sum_le (fun k => norm_nonneg _) hfin)

/-- The canonical zero-pressure mode contributes no distributional
pairing, even when its Fourier test coefficient is nonzero. -/
theorem original_pressure_test_zero_mode
    (U : Lattice → CVec3) (test : Lattice → ℂ) :
    test 0 * originalPressureSeries 0 U = 0 := by
  rw [original_pressure_zero_mode]
  ring

end
end DASHI.NavierStokes.PhysicalMixed
