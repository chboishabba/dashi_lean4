import Synthesis.NavierStokesOriginalRawMomentumIntegralWeldExact

/-!
Section 60: exact original all-frequency weak Fourier test geometry.

The existing selected Galerkin witness already owns the zero Fourier
mode, all nonzero integral equations, reality and transversality.
We weld those, rather than inventing an independent pressure/velocity
carrier. The finite Fourier-test pairing needs no infinite exchange.
Extension to all smooth test functions, physical-space Parseval/Tonelli
and full distributional NS remain separate mathematical obligations.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open DASHI.NavierStokes.RealContinuation
open Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- No pressure source and no raw convection source at the physical
zero mode, including an arbitrary complex input velocity. -/
theorem original_raw_momentum_zero_mode
    (U : Lattice → CVec3) (i : Fin 3) :
    originalRawMomentumRHS 0 U i = 0 := by
  unfold originalRawMomentumRHS
  have hz : embedMode (0:Lattice) = 0 := by
    funext j
    simp [embedMode]
  rw [hz, original_pressure_zero_mode]
  have hcell (p : Lattice) :
      -rawConvection 0 (U p) (U (0-p)) i = 0 := by
    simp [rawConvection, outputDot]
  simp [hcell]

/-- Exact raw momentum integral equation at ALL original Fourier modes.
The no-mean selected witness pays k=0; the existing physical
pressure split pays every nonzero k. -/
theorem original_raw_momentum_all_modes
    (ν B T : ℝ) (hT : 0 ≤ T)
    (u₀ : Lattice → CVec3) (hmean : u₀ 0 = 0)
    (V : Lattice → ℝ → CVec3)
    (hVzero : ∀ t ∈ Icc (0:ℝ) T, V 0 t = 0)
    (hE : ∀ t ∈ Icc (0:ℝ) T, ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (V p t) ≤ B)
    (hmodal : ∀ k ≠ 0, ∀ i, ∀ t ∈ Icc (0:ℝ) T,
      V k t i = u₀ k i +
        (-((ν * massSq (embedMode k) : ℝ) : ℂ)) *
          (∫ s in 0..t, V k s i) +
        ∫ s in 0..t,
          modeForceSeries k (fun p => V p s) i)
    (k : Lattice) (i : Fin 3) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) T) :
    V k t i = u₀ k i +
      (-((ν * massSq (embedMode k) : ℝ) : ℂ)) *
        (∫ s in 0..t, V k s i) +
      ∫ s in 0..t,
        originalRawMomentumRHS k (fun p => V p s) i := by
  by_cases hk : k = 0
  · subst k
    rw [hVzero t ht, hmean]
    simp only [Pi.zero_apply]
    have hmass : massSq (embedMode (0:Lattice)) = 0 := by
      simp [massSq, embedMode]
    have hintegral :
        (∫ s in 0..t,
          originalRawMomentumRHS 0 (fun p => V p s) i) = 0 := by
      simp [original_raw_momentum_zero_mode]
    rw [hmass, hintegral]
    simp
  · exact original_raw_momentum_integral_equation
      ν B T hT u₀ V hE hmodal k hk i t ht

/-- Finite Fourier polynomial test pairing of the original raw
momentum equation at every output k, including zero and all 3
complex vector components. No smooth-test density assumption. -/
theorem original_raw_momentum_finite_test
    (ν B T : ℝ) (hT : 0 ≤ T)
    (u₀ : Lattice → CVec3) (hmean : u₀ 0 = 0)
    (V : Lattice → ℝ → CVec3)
    (hVzero : ∀ t ∈ Icc (0:ℝ) T, V 0 t = 0)
    (hE : ∀ t ∈ Icc (0:ℝ) T, ∀ R : Finset Lattice,
      ∑ p ∈ R, phaseMass (V p t) ≤ B)
    (hmodal : ∀ k ≠ 0, ∀ i, ∀ t ∈ Icc (0:ℝ) T,
      V k t i = u₀ k i +
        (-((ν * massSq (embedMode k) : ℝ) : ℂ)) *
          (∫ s in 0..t, V k s i) +
        ∫ s in 0..t,
          modeForceSeries k (fun p => V p s) i)
    (S : Finset Lattice) (test : Lattice → Fin 3 → ℂ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    (∑ k ∈ S, ∑ i : Fin 3,
      test k i * (V k t i - u₀ k i)) =
    ∑ k ∈ S, ∑ i : Fin 3,
      test k i *
        ((-((ν * massSq (embedMode k) : ℝ) : ℂ)) *
          (∫ s in 0..t, V k s i) +
         ∫ s in 0..t,
           originalRawMomentumRHS k (fun p => V p s) i) := by
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  have h := original_raw_momentum_all_modes ν B T hT
    u₀ hmean V hVzero hE hmodal k i t ht
  rw [h]
  ring

/-- The selected original Galerkin construction supplies ONE velocity
satisfying finite Fourier-test momentum for arbitrary finite support.
No PDE regularity is inferred from this coefficient-level identity. -/
theorem original_selected_finite_fourier_test_witness
    (ν B T : ℝ) (hν : 0 < ν) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (u₀ : Lattice → CVec3) (hmean : u₀ 0 = 0)
    (hr : ∀ k i, u₀ (-k) i = star (u₀ k i))
    (htr : ∀ k, outputDot (embedMode k) (u₀ k) = 0)
    (hE : ∀ S : Finset Lattice,
      ∑ k ∈ S, phaseMass (u₀ k) ≤ B) :
    ∃ V : Lattice → ℝ → CVec3,
      (∀ t ∈ Icc (0:ℝ) T, ∀ R : Finset Lattice,
        ∑ p ∈ R, phaseMass (V p t) ≤ B) ∧
      (∀ S : Finset Lattice, ∀ test : Lattice → Fin 3 → ℂ,
        ∀ t ∈ Icc (0:ℝ) T,
          (∑ k ∈ S, ∑ i : Fin 3,
            test k i * (V k t i - u₀ k i)) =
          ∑ k ∈ S, ∑ i : Fin 3,
            test k i *
              ((-((ν * massSq (embedMode k) : ℝ) : ℂ)) *
                (∫ s in 0..t, V k s i) +
               ∫ s in 0..t,
                 originalRawMomentumRHS k (fun p => V p s) i)) := by
  obtain ⟨X, σ, hσ, V, hx, hd, hv, hinit, hEV,
    hconv, hz, ht, hreal, hs, he, hmodal⟩ :=
    original_periodic_modal_integral_limit ν B T hν hB hT
      u₀ hmean hr htr hE
  refine ⟨V, hEV, ?_⟩
  intro S test t ht'
  exact original_raw_momentum_finite_test ν B T hT
    u₀ hmean V hz hEV hmodal S test t ht'

end
end DASHI.NavierStokes.PhysicalMixed
