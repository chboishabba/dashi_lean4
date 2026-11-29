import Synthesis.NavierStokesOriginalMomentumUniformFourierTestBoundExact

/-!
Section65: original full momentum Fourier functional is continuous
for the explicit weighted ℓ¹ test seminorm, not merely finitely
supported tests. The source control is the SAME original velocity
energy B; no standalone pressure energy or external forcing.

This is Fourier-sequence distribution topology. The final transport
to physical C∞ periodic tests remains a separate owner theorem.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

def originalMomentumTestWeight (k : Lattice) (i : Fin 3) : ℝ :=
  Real.sqrt (massSq (embedMode k)) + ‖(embedMode k i : ℂ)‖

/-- Correct first-order test sequence seminorm, including actual
complex phase and the zero output mode. -/
def originalMomentumTestSeminorm (test : Lattice → ℂ) (i : Fin 3) : ℝ :=
  ∑' k : Lattice, ‖test k‖ * originalMomentumTestWeight k i

theorem original_momentum_test_weight_nonneg (k : Lattice) (i : Fin 3) :
    0 ≤ originalMomentumTestWeight k i := by
  unfold originalMomentumTestWeight
  positivity

/-- Uniform source pairing bounded by the true first-order
weighted test seminorm. Both summability and the actual norm
estimate are produced from the same pointwise original Fourier
coefficient inequality. -/
theorem original_full_momentum_fourier_test_bound
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (i : Fin 3)
    (htest : Summable (fun k : Lattice =>
      ‖test k‖ * originalMomentumTestWeight k i)) :
    Summable (fun k : Lattice =>
      test k * originalRawMomentumRHS k U i) ∧
    ‖∑' k : Lattice, test k * originalRawMomentumRHS k U i‖ ≤
      B * originalMomentumTestSeminorm test i := by
  classical
  have hB : 0 ≤ B := by simpa using hE ∅
  have hn (k : Lattice) :
      ‖test k * originalRawMomentumRHS k U i‖ ≤
        B * (‖test k‖ * originalMomentumTestWeight k i) := by
    rw [norm_mul]
    have h := original_raw_momentum_coefficient_energy_bound k U B hE i
    have hm := mul_le_mul_of_nonneg_left h (norm_nonneg (test k))
    simpa [originalMomentumTestWeight, mul_comm, mul_left_comm, mul_assoc]
      using hm
  have hs : Summable (fun k : Lattice =>
      ‖test k * originalRawMomentumRHS k U i‖) :=
    (htest.mul_left B).of_nonneg_of_le
      (fun k => norm_nonneg _) hn
  have hfin (S : Finset Lattice) :
      ∑ k ∈ S, ‖test k * originalRawMomentumRHS k U i‖ ≤
        B * originalMomentumTestSeminorm test i := by
    calc
      _ ≤ ∑ k ∈ S,
          B * (‖test k‖ * originalMomentumTestWeight k i) :=
            Finset.sum_le_sum (fun k _ => hn k)
      _ = B * (∑ k ∈ S,
          ‖test k‖ * originalMomentumTestWeight k i) := by
            rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (htest.sum_le_tsum S (fun k _ =>
          mul_nonneg (norm_nonneg _) (original_momentum_test_weight_nonneg k i)))
        hB
  refine ⟨hs.of_norm, ?_⟩
  unfold originalMomentumTestSeminorm at hfin ⊢
  exact (norm_tsum_le_tsum_norm hs).trans
    (Real.tsum_le_of_sum_le (fun k => norm_nonneg _) hfin)

/-- Every selected original time slice has the SAME full Fourier
distributional bound; this consumes rather than recreates hE. -/
theorem original_selected_full_momentum_fourier_bound
    (V : Lattice → ℝ → CVec3) (B T : ℝ)
    (hE : ∀ t ∈ Set.Icc (0:ℝ) T,
      ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (V p t) ≤ B)
    (test : Lattice → ℂ) (i : Fin 3)
    (htest : Summable (fun k : Lattice =>
      ‖test k‖ * originalMomentumTestWeight k i))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) T) :
    ‖∑' k : Lattice,
      test k * originalRawMomentumRHS k (fun p => V p t) i‖ ≤
      B * originalMomentumTestSeminorm test i := by
  exact (original_full_momentum_fourier_test_bound
    (fun p => V p t) B (hE t ht) test i htest).2

end
end DASHI.NavierStokes.PhysicalMixed
