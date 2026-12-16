import Synthesis.NavierStokesOriginalMomentumWeightedTestContinuityExact

/-!
Section66: the original raw-plus-pressure Fourier distribution is a
continuous linear pairing of weighted test sequences, with the SAME
selected velocity and energy B. This is the exact density/extension
weld needed before identifying the weighted sequence topology with
Fourier coefficients of smooth periodic torus tests.

No assumption that every arbitrary sequence is physically smooth;
no physical-space reconstruction or global regularity is asserted.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

def originalMomentumFourierPair
    (U : Lattice → CVec3)
    (test : Lattice → ℂ) (i : Fin 3) : ℂ :=
  ∑' k : Lattice, test k * originalRawMomentumRHS k U i

/-- The *same* original nonlinear+pressure source is linear in its
Fourier test; summability is paid separately for both tests. -/
theorem original_momentum_pair_add
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test₁ test₂ : Lattice → ℂ) (i : Fin 3)
    (h₁ : Summable (fun k : Lattice =>
      ‖test₁ k‖ * originalMomentumTestWeight k i))
    (h₂ : Summable (fun k : Lattice =>
      ‖test₂ k‖ * originalMomentumTestWeight k i)) :
    originalMomentumFourierPair U (fun k => test₁ k + test₂ k) i =
      originalMomentumFourierPair U test₁ i +
        originalMomentumFourierPair U test₂ i := by
  have hs₁ :=
    (original_full_momentum_fourier_test_bound U B hE test₁ i h₁).1
  have hs₂ :=
    (original_full_momentum_fourier_test_bound U B hE test₂ i h₂).1
  unfold originalMomentumFourierPair
  have heq (k : Lattice) :
      (test₁ k + test₂ k) * originalRawMomentumRHS k U i =
      test₁ k * originalRawMomentumRHS k U i +
        test₂ k * originalRawMomentumRHS k U i := by ring
  simp_rw [heq]
  exact (hs₁.tsum_add hs₂)

/-- The source pairing is homogeneous in complex test coefficients,
again without changing the original pressure/velocity carrier. -/
theorem original_momentum_pair_smul
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test : Lattice → ℂ) (i : Fin 3)
    (ht : Summable (fun k : Lattice =>
      ‖test k‖ * originalMomentumTestWeight k i))
    (a : ℂ) :
    originalMomentumFourierPair U (fun k => a * test k) i =
      a * originalMomentumFourierPair U test i := by
  have hs := (original_full_momentum_fourier_test_bound
    U B hE test i ht).1
  unfold originalMomentumFourierPair
  simp_rw [mul_assoc]
  exact hs.tsum_mul_left a

/-- Quantitative test stability from the ORIGINAL energy bound.
This makes finite Fourier tests extend uniquely when their
first-order weighted difference tends to zero. -/
theorem original_momentum_pair_test_difference
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B)
    (test₁ test₂ : Lattice → ℂ) (i : Fin 3)
    (h₁ : Summable (fun k : Lattice =>
      ‖test₁ k‖ * originalMomentumTestWeight k i))
    (h₂ : Summable (fun k : Lattice =>
      ‖test₂ k‖ * originalMomentumTestWeight k i))
    (hdiff : Summable (fun k : Lattice =>
      ‖test₁ k-test₂ k‖ * originalMomentumTestWeight k i)) :
    ‖originalMomentumFourierPair U test₁ i -
       originalMomentumFourierPair U test₂ i‖ ≤
      B * originalMomentumTestSeminorm
        (fun k => test₁ k-test₂ k) i := by
  have hs₁ :=
    (original_full_momentum_fourier_test_bound U B hE test₁ i h₁).1
  have hs₂ :=
    (original_full_momentum_fourier_test_bound U B hE test₂ i h₂).1
  have h := (original_full_momentum_fourier_test_bound U B hE
    (fun k => test₁ k-test₂ k) i hdiff).2
  unfold originalMomentumFourierPair at h ⊢
  rw [← hs₁.tsum_sub hs₂]
  have heq (k : Lattice) :
      test₁ k * originalRawMomentumRHS k U i -
      test₂ k * originalRawMomentumRHS k U i =
      (test₁ k-test₂ k) * originalRawMomentumRHS k U i := by ring
  simp_rw [heq]
  exact h

end
end DASHI.NavierStokes.PhysicalMixed
