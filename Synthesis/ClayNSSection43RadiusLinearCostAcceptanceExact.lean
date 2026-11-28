/-!
Section43 original NS high-shell spatial tightness cost from the
same original finite Galerkin ODE and common Emax, epsilon_j:
R_j=1+Emax*(j+1)/(2nu), monotone for nonnegative Emax.
Not signed nonlinear transfer or global 3D smooth PDE.
Native Lean kernel and trusted axioms pending.
-/
import Synthesis.NavierStokesOriginalDiagonalRadiusLinearCostExact
#check DASHI.NavierStokes.PhysicalMixed.original_shell_radius_schedule_linear_formula
#check DASHI.NavierStokes.PhysicalMixed.original_shell_radius_schedule_monotone
#print axioms DASHI.NavierStokes.PhysicalMixed.original_shell_radius_schedule_linear_formula
#print axioms DASHI.NavierStokes.PhysicalMixed.original_shell_radius_schedule_monotone
