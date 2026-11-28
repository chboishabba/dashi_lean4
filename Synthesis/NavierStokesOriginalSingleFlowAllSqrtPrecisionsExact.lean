import Synthesis.NavierStokesOriginalSqrtOptimalUniformRadiusExact

/-!
Section45: SAME ORIGINAL PHYSICAL GALERKIN FLOW, at EVERY precision.

The old diagonal theorem had quantifiers:
  forall j, exists R_j, forall N, exists X_(N,j), ...
That DOES NOT itself establish the same flow works across j.

The already-owned source
  actual_original_same_flow_high_shell_epsilon_from_radius
provides a *single* genuine finite Galerkin trajectory X_N and a
high-shell receipt FOR ALL R,epsilon,T on that X_N.
This weld moves the original ODE witness OUTSIDE the entire precision
quantifier, with the explicit source sqrt radius R_j.

forall N,x0, exists genuine X_N, forall j,T>=0,
   integral physicalHighShell(N,X_N,R_j) < 1/(j+1).

This strengthens the source family quantifier order, while remaining
only uniform L1_t spatial tightness for finite flows; no signed
nonlinear transfer or 3D smooth continuum PDE theorem follows.
Native Lean acceptance and transitive axiom check still unrun.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open DASHI.NavierStokes.RealContinuation
open Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- The square-root source radius and its strict energy threshold
are available for every precision BEFORE choosing the original
cutoff N and physical time interval. -/
theorem original_same_flow_sqrt_radius_at_each_precision
    (ν Emax : ℝ) (hν : 0 < ν) (hE : 0 ≤ Emax)
    (j : ℕ) :
    0 < originalOptimalShellRadiusSchedule ν Emax j ∧
      Emax <
        2*ν*(originalOptimalShellRadiusSchedule ν Emax j)^2*
          originalShellPrecision j := by
  exact original_optimal_radius_threshold
    ν Emax (originalShellPrecision j)
    hν hE (original_shell_precision_positive j)

/-- Same true original X_N is paid once and used for ALL j and T,
rather than silently replacing it when precision changes. -/
theorem actual_original_single_flow_all_diagonal_precisions
    (ν Emax : ℝ) (hν : 0 < ν) (hE : 0 ≤ Emax) :
    ∀ (N : ℕ) (x₀ : FiniteState N),
      reflectState x₀ = x₀ →
      (∀ k, outputDot k (zeroExtend x₀ k) = 0) →
      stateEnergy x₀ ≤ Emax →
      ∃ a < 0, ∃ X : ℝ → FiniteState N,
        X 0 = x₀ ∧
        SolvesOn (finiteForce N ν) X (Ioi a) ∧
        (∀ (j : ℕ) (T : ℝ), 0 ≤ T →
          (∫ t in 0..T,
            originalPhysicalHighShell N X
              (originalOptimalShellRadiusSchedule ν Emax j) t) <
            originalShellPrecision j) := by
  intro N x₀ hr ht henergy
  obtain ⟨a,ha,X,hzero,hODE,hbound⟩ :=
    actual_original_same_flow_high_shell_epsilon_from_radius
      N ν hν x₀ hr ht
  refine ⟨a,ha,X,hzero,hODE,?_⟩
  intro j T hT
  obtain ⟨hR,hthreshold⟩ :=
    original_same_flow_sqrt_radius_at_each_precision
      ν Emax hν hE j
  exact hbound T (originalOptimalShellRadiusSchedule ν Emax j)
    (originalShellPrecision j) hT hR
    (original_shell_precision_positive j)
    (lt_of_le_of_lt henergy hthreshold)

end
end DASHI.NavierStokes.PhysicalMixed
