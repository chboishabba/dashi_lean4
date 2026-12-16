import Synthesis.NavierStokesOriginalModalRawPressureSplitExact

/-! Original pressure gradient is exactly orthogonal to a
divergence-free Fourier velocity at every output frequency.
The pressure is the actual convergent coefficient on the same
energy carrier, not a freely chosen gauge or synthetic correction.
This is a single-mode identity, not a global PDE energy bound. -/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

theorem original_pressure_mode_work_zero
    (k : Lattice) (U : Lattice → CVec3)
    (z : CVec3) (hz : outputDot (embedMode k) z = 0) :
    (∑ i : Fin 3,
      (-Complex.I * (embedMode k i : ℂ) *
        originalPressureSeries k U * star (z i)).re) = 0 := by
  have hc : (∑ i : Fin 3, (embedMode k i : ℂ) * star (z i)) = 0 := by
    have hs := congrArg star hz
    simpa [outputDot, star_sum, star_mul, Complex.star_def] using hs
  have he :
      (∑ i : Fin 3,
        -Complex.I * (embedMode k i : ℂ) *
          originalPressureSeries k U * star (z i)) = 0 := by
    calc
      _ = (-Complex.I * originalPressureSeries k U) *
            (∑ i : Fin 3, (embedMode k i : ℂ) * star (z i)) := by
              simp only [Fin.sum_univ_three]
              ring
      _ = 0 := by rw [hc, mul_zero]
  have h := congrArg Complex.re he
  simpa [Complex.sum_re] using h

theorem original_pressure_zero_mode_work
    (U : Lattice → CVec3) (z : CVec3) :
    (∑ i : Fin 3,
      (-Complex.I * (embedMode (0:Lattice) i : ℂ) *
        originalPressureSeries 0 U * star (z i)).re) = 0 := by
  rw [original_pressure_zero_mode]
  simp

end
end DASHI.NavierStokes.PhysicalMixed
