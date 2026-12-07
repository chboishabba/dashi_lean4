import Synthesis.NavierStokesOriginalUniformAllCutoffsHighShellRadiusExact

/-!
Section42: quantitative DIAGONAL spatial-tail control for the actual
original finite Galerkin family at every precision j.

The already owned Section39 construction supplies ONE radius at
arbitrary epsilon, BEFORE quantifying over N. This source now fixes
epsilon_j = 1/(j+1), proves that every j has ONE corresponding
original radius valid for ALL original cutoffs and ALL positive
time horizons, and keeps the true same Galerkin ODE witness.

The radii depend on j, ν and a common Emax, NEVER on cutoff N.
A family of small L1_t shells does not imply signed nonlinear
quarter transfer, a strong limit, or smooth 3D Navier–Stokes.
Native Lean proof/axioms unrun.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open DASHI.NavierStokes.RealContinuation
open Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- Exact same-family precision scale, not a fitted tolerance
from numerically sampled Fourier trajectories. -/
def originalShellPrecision (j : ℕ) : ℝ := 1 / (j + 1)

theorem original_shell_precision_positive (j : ℕ) :
    0 < originalShellPrecision j := by
  unfold originalShellPrecision
  positivity

/-- At EVERY precision j, the ACTUAL original physical Galerkin
family has a single common finite frequency R_j and real solution
X_N for each N, with L1_t shell < 1/(j+1) for ALL T>=0. -/
theorem original_all_cutoffs_shell_diagonal_precision
    (ν Emax : ℝ) (hν : 0 < ν) (hE : 0 ≤ Emax) :
    ∀ j : ℕ,
      ∃ R : ℝ, 0 < R ∧
        (∀ (N : ℕ) (x₀ : FiniteState N),
          reflectState x₀ = x₀ →
          (∀ k, outputDot k (zeroExtend x₀ k) = 0) →
          stateEnergy x₀ ≤ Emax →
          ∃ a < 0, ∃ X : ℝ → FiniteState N,
            X 0 = x₀ ∧
            SolvesOn (finiteForce N ν) X (Ioi a) ∧
            ∀ T : ℝ, 0 ≤ T →
              (∫ t in 0..T,
                originalPhysicalHighShell N X R t) <
                  originalShellPrecision j) := by
  intro j
  exact actual_original_uniform_all_cutoffs_high_shell_epsilon
    ν Emax (originalShellPrecision j) hν hE
    (original_shell_precision_positive j)

/-- This is a true CONSTRUCTIVE radius schedule, rather than merely
an existence theorem. Its positivity and energy/epsilon payment
is inherited from the same finite physical Galerkin source. -/
def originalShellRadiusSchedule (ν Emax : ℝ) (j : ℕ) : ℝ :=
  originalCommonHighShellRadius ν Emax (originalShellPrecision j)

theorem original_shell_radius_schedule_threshold
    (ν Emax : ℝ) (hν : 0 < ν) (hE : 0 ≤ Emax)
    (j : ℕ) :
    0 < originalShellRadiusSchedule ν Emax j ∧
      Emax < 2*ν*(originalShellRadiusSchedule ν Emax j)^2 *
        originalShellPrecision j := by
  exact original_common_high_shell_radius_threshold
    ν Emax (originalShellPrecision j)
    hν hE (original_shell_precision_positive j)

end
end DASHI.NavierStokes.PhysicalMixed
