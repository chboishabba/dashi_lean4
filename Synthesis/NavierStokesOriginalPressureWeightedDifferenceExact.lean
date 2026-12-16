import Synthesis.NavierStokesOriginalPressureCellSquaredBoundExact
import Synthesis.NavierStokesOriginalConvolutionSeriesExact

/-! Original longitudinal pressure coefficient: scalar Cauchy bound and
the sharp two-input weighted Young difference. No external pressure
field and no same-frequency regularity assumption.
-/
namespace DASHI.NavierStokes.EuclideanMidpoint
noncomputable section

theorem original_pressure_cell_amplitude_bound (k : Vec3) (u v : CVec3) :
    ‖pressureCell k u v‖ ≤ amplitude u * amplitude v := by
  have h := original_pressure_cell_squared_bound k u v
  rw [Complex.normSq_eq_norm_sq] at h
  have hr : 0 ≤ amplitude u * amplitude v :=
    mul_nonneg (amplitude_nonnegative u) (amplitude_nonnegative v)
  have hs : (amplitude u * amplitude v)^2 = phaseMass u * phaseMass v := by
    rw [mul_pow, amplitude_sq, amplitude_sq]
  rw [← hs] at h
  nlinarith [norm_nonneg (pressureCell k u v)]

theorem original_pressure_cell_difference_bound
    (k : Vec3) (u v u' v' : CVec3) (ε : ℝ) (hε : 0 < ε) :
    ‖pressureCell k u v - pressureCell k u' v'‖ ≤
      ((phaseMass (u-u') + phaseMass (v-v')) / ε +
       ε * (phaseMass v + phaseMass u')) / 2 := by
  rw [pressureCell_bilinear_difference]
  have h1 := original_pressure_cell_amplitude_bound k (u-u') v
  have h2 := original_pressure_cell_amplitude_bound k u' (v-v')
  have h3 := DASHI.NavierStokes.PhysicalMixed.weighted_young_amplitudes
    (u-u') v ε hε
  have h4 := DASHI.NavierStokes.PhysicalMixed.weighted_young_amplitudes
    (v-v') u' ε hε
  calc
    _ ≤ ‖pressureCell k (u-u') v‖ +
          ‖pressureCell k u' (v-v')‖ := norm_add_le _ _
    _ ≤ _ := by
      have hsum := add_le_add h1 h2
      nlinarith only [hsum, h3, h4]

end
end DASHI.NavierStokes.EuclideanMidpoint
