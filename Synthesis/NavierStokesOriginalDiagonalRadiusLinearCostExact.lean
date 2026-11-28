import Synthesis.NavierStokesOriginalAllCutoffDiagonalShellPrecisionExact

/-!
Section43: remove the hidden reciprocal precision from the ORIGINAL
uniform cutoff-independent spectral radius schedule.

The physical same-flow high-shell receipt is paid at precision
epsilon_j=1/(j+1). Its single radius has the explicit LINEAR
formula R_j=1+Emax*(j+1)/(2 nu); monotonic in j under Emax>=0.
This identifies the real Fourier resolution cost of the exact
diagonal construction, without confusing L1_t spatial-tail tightness
with the missing signed nonlinear quarter transfer or global PDE
regularity. Native Lean source acceptance pending.
-/
namespace DASHI.NavierStokes.PhysicalMixed
noncomputable section

theorem original_shell_radius_schedule_linear_formula
    (ν Emax : ℝ) (hν : 0 < ν)
    (j : ℕ) :
    originalShellRadiusSchedule ν Emax j =
      1 + Emax * ((j : ℝ)+1) / (2*ν) := by
  have hnu : (2*ν) ≠ 0 := ne_of_gt (by positivity)
  have hj : (j:ℝ)+1 ≠ 0 := ne_of_gt (by positivity)
  unfold originalShellRadiusSchedule
    originalCommonHighShellRadius originalShellPrecision
  push_cast
  field_simp
  <;> ring

theorem original_shell_radius_schedule_monotone
    (ν Emax : ℝ) (hν : 0 < ν) (hE : 0 ≤ Emax)
    (j : ℕ) :
    originalShellRadiusSchedule ν Emax j ≤
      originalShellRadiusSchedule ν Emax (j+1) := by
  rw [original_shell_radius_schedule_linear_formula ν Emax hν j,
      original_shell_radius_schedule_linear_formula ν Emax hν (j+1)]
  have hd : 0 < 2*ν := by positivity
  have hnum :
      Emax * ((j : ℝ)+1) ≤ Emax * (((j+1:ℕ) : ℝ)+1) := by
    push_cast
    nlinarith [hE]
  exact add_le_add_left
    (div_le_div_of_nonneg_right hnum hd.le) 1

end
end DASHI.NavierStokes.PhysicalMixed
