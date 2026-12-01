import Synthesis.NavierStokesOriginalFullMomentumFourierDistributionExact

/-!
Section64: same-energy uniform bound for the ORIGINAL raw momentum
Fourier source paired with a finite physical test polynomial.

This pays a key bridge toward time/distributional torus pairing:
no new forcing term, and a single B controls BOTH raw convection and
the canonical pressure-gradient term at every source time.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

/-- A pointwise original raw momentum component grows at most like
B*(|k|+|k_i|), rather than being uniformly bounded in k. -/
theorem original_raw_momentum_coefficient_energy_bound
    (k : Lattice) (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B) (i : Fin 3) :
    ‖originalRawMomentumRHS k U i‖ ≤
      B * (Real.sqrt (massSq (embedMode k)) +
          ‖(embedMode k i : ℂ)‖) := by
  rw [original_raw_momentum_source_eq]
  have hraw := original_raw_coefficient_energy_bound k U B hE i
  have hp := (original_pressure_energy_envelope k U B hE).2
  have hB : 0 ≤ B := by simpa using hE ∅
  calc
    _ ≤ ‖originalRawCoefficient k U i‖ +
          ‖Complex.I * (embedMode k i : ℂ) * originalPressureSeries k U‖ :=
        norm_sub_le _ _
    _ ≤ Real.sqrt (massSq (embedMode k))*B +
          ‖(embedMode k i : ℂ)‖ * B := by
          have hh :
              ‖Complex.I * (embedMode k i : ℂ) * originalPressureSeries k U‖ ≤
                ‖(embedMode k i : ℂ)‖ * B := by
            calc
              _ = ‖(embedMode k i : ℂ)‖ *
                    ‖originalPressureSeries k U‖ := by
                    simp [norm_mul, mul_comm, mul_left_comm]
              _ ≤ _ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
          linarith
    _ = _ := by ring

/-- All finite original Fourier tests are bounded uniformly on any
time slice satisfying the SAME original finite-subset energy estimate.
This is the exact constant used for the later time integral/density
argument; no regularity estimate has been inferred. -/
theorem original_raw_momentum_finite_test_energy_bound
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (S : Finset Lattice) (test : Lattice → ℂ) (i : Fin 3) :
    ‖∑ k ∈ S, test k * originalRawMomentumRHS k U i‖ ≤
      B * ∑ k ∈ S,
        (‖test k‖ * (Real.sqrt (massSq (embedMode k)) +
                        ‖(embedMode k i : ℂ)‖)) := by
  calc
    _ ≤ ∑ k ∈ S,
          ‖test k * originalRawMomentumRHS k U i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ S,
          B * (‖test k‖ *
            (Real.sqrt (massSq (embedMode k)) +
              ‖(embedMode k i : ℂ)‖)) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul]
          have h := original_raw_momentum_coefficient_energy_bound
            k U B hE i
          have hh := mul_le_mul_of_nonneg_left h (norm_nonneg (test k))
          nlinarith [hh]
    _ = _ := by rw [Finset.mul_sum]

/-- No additional physical pressure estimate is needed to make this
finite Fourier bound uniform over the selected time interval. -/
theorem original_raw_momentum_uniform_time_test_bound
    (V : Lattice → ℝ → CVec3) (B T : ℝ)
    (hE : ∀ t ∈ Set.Icc (0:ℝ) T,
      ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (V p t) ≤ B)
    (S : Finset Lattice) (test : Lattice → ℂ)
    (i : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) T) :
    ‖∑ k ∈ S,
        test k * originalRawMomentumRHS k (fun p => V p t) i‖ ≤
      B * ∑ k ∈ S,
        (‖test k‖ * (Real.sqrt (massSq (embedMode k)) +
                         ‖(embedMode k i : ℂ)‖)) := by
  exact original_raw_momentum_finite_test_energy_bound
    (fun p => V p t) B (hE t ht) S test i

end
end DASHI.NavierStokes.PhysicalMixed
