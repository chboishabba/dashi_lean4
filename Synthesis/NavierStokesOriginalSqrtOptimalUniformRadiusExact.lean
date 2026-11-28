import Synthesis.NavierStokesOriginalUniformAllCutoffsHighShellRadiusExact

/-!
Section44: geometry-forward reverse solve of the ACTUAL original
Galerkin high-frequency time-integral ledger, WITHOUT choosing
a larger linear R_j than the energy inequality requires.

The preexisting same-flow bound is
 ∫[0,T] E_shell,N(R,t) dt <= E_N(0)/(2*ν*R²).
For E_N(0)<=Emax and ε>0 the sharp threshold is
 R² > Emax/(2ν ε).
Choose explicitly
  R = 1 + sqrt(Emax/(2ν ε)).
This is ONE radius for ALL original finite Galerkin cutoffs N
and ALL T>=0, with the same actual physical ODE trajectory.
For ε_j=1/(j+1) its cost scales as sqrt(j+1) instead
of the earlier oversized linear schedule.

This is an efficiency/geometry certificate, not the unresolved
SIGNED nonlinear-transfer or global smooth continuum NS proof.
Native Lean/Lake elaboration and axioms pending.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open DASHI.NavierStokes.RealContinuation
open Set MeasureTheory
open scoped BigOperators
noncomputable section

def originalOptimalHighShellRadius (ν Emax ε : ℝ) : ℝ :=
  1 + Real.sqrt (Emax/(2*ν*ε))

theorem original_optimal_radius_threshold
    (ν Emax ε : ℝ)
    (hν : 0 < ν) (hE : 0 ≤ Emax) (hε : 0 < ε) :
    0 < originalOptimalHighShellRadius ν Emax ε ∧
      Emax < 2*ν*(originalOptimalHighShellRadius ν Emax ε)^2*ε := by
  have hd : 0 < 2*ν*ε := by positivity
  let t := Emax/(2*ν*ε)
  have ht : 0 ≤ t := div_nonneg hE hd.le
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsq : (Real.sqrt t)^2 = t := Real.sq_sqrt ht
  have htbase : t*(2*ν*ε) = Emax := by
    dsimp [t]
    exact div_mul_cancel₀ Emax (ne_of_gt hd)
  have hrpos : 0 < 1+Real.sqrt t := by linarith
  have hstrict : t < (1+Real.sqrt t)^2 := by
    nlinarith [hsq]
  constructor
  · exact hrpos
  · change Emax < 2*ν*(1+Real.sqrt t)^2*ε
    nlinarith [mul_pos hd (sub_pos.mpr hstrict)]

/-- The *actual original Galerkin ODE* family with one
cutoff-independent square-root radius at chosen epsilon. -/
theorem actual_original_all_cutoffs_optimal_radius_payment
    (ν Emax ε : ℝ)
    (hν : 0 < ν) (hE : 0 ≤ Emax) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      (∀ (N : ℕ) (x₀ : FiniteState N),
        reflectState x₀ = x₀ →
        (∀ k, outputDot k (zeroExtend x₀ k) = 0) →
        stateEnergy x₀ ≤ Emax →
        ∃ a < 0, ∃ X : ℝ → FiniteState N,
          X 0 = x₀ ∧
          SolvesOn (finiteForce N ν) X (Ioi a) ∧
          ∀ T : ℝ, 0 ≤ T →
            (∫ t in 0..T, originalPhysicalHighShell N X R t) < ε) := by
  obtain ⟨hR, hthreshold⟩ :=
    original_optimal_radius_threshold ν Emax ε hν hE hε
  refine ⟨originalOptimalHighShellRadius ν Emax ε,hR,?_⟩
  intro N x₀ hr ht henergy
  obtain ⟨a,ha,X,hzero,hODE,hbound⟩ :=
    actual_original_same_flow_high_shell_epsilon_from_radius
      N ν hν x₀ hr ht
  refine ⟨a,ha,X,hzero,hODE,?_⟩
  intro T hT
  exact hbound T (originalOptimalHighShellRadius ν Emax ε)
    ε hT hR hε (lt_of_le_of_lt henergy hthreshold)

/-- Every natural precision has its own R_j chosen once before
ALL cutoffs; the explicit formula is sqrt in j, not linear. -/
def originalOptimalShellRadiusSchedule (ν Emax : ℝ) (j : ℕ) : ℝ :=
  originalOptimalHighShellRadius ν Emax (originalShellPrecision j)

theorem actual_original_all_cutoffs_sqrt_diagonal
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
            (∫ t in 0..T, originalPhysicalHighShell N X R t) <
              originalShellPrecision j) := by
  intro j
  exact actual_original_all_cutoffs_optimal_radius_payment
    ν Emax (originalShellPrecision j)
    hν hE (original_shell_precision_positive j)

end
end DASHI.NavierStokes.PhysicalMixed
