import Mathlib
import YangMills.LiteralSU3WilsonRunningBetaSource

/-!
# Weak-coupling remainder consumer on the literal collar source

The normalized collar estimate is an error estimate.  A beta remainder needs
one additional same-object map: the coefficient extracted from the normalized
coarse Wilson plaquette term.  This module names that map explicitly and proves
the `Cβ / β` consequence once the map and its two scalar bounds are supplied.
It does not identify an arbitrary normalized observable with a coarse Wilson
coefficient.
-/

noncomputable section

namespace RequestProject.YangMills

/-! ## One-step extraction -/

structure LiteralSU3WeakCouplingStepSource where
  collar : LiteralSU3WilsonCollarStepSource
  betaNext b₀ remainder : ℝ
  recurrence : betaNext = collar.beta - b₀ + remainder
  Cstep Cerror : ℝ
  Cstep_nonneg : 0 ≤ Cstep
  Cerror_nonneg : 0 ≤ Cerror
  coefficient_extraction :
    |remainder| ≤ Cstep *
      literalSU3CollarContractionQ collar.L collar.R collar.beta
        (literalSU3CollarErrorRadius collar.R collar.beta
          collar.M collar.z) collar.M collar.delta
  normalized_error_bound :
    literalSU3CollarContractionQ collar.L collar.R collar.beta
      (literalSU3CollarErrorRadius collar.R collar.beta
        collar.M collar.z) collar.M collar.delta ≤ Cerror / collar.beta

def LiteralSU3WeakCouplingStepSource.Cβ
    (source : LiteralSU3WeakCouplingStepSource) : ℝ :=
  source.Cstep * source.Cerror

theorem LiteralSU3WeakCouplingStepSource.Cβ_nonneg
    (source : LiteralSU3WeakCouplingStepSource) :
    0 ≤ source.Cβ := by
  exact mul_nonneg source.Cstep_nonneg source.Cerror_nonneg

theorem LiteralSU3WeakCouplingStepSource.remainder_bound
    (source : LiteralSU3WeakCouplingStepSource) :
    |source.remainder| ≤ source.Cβ / source.collar.beta := by
  have hbeta : 0 < source.collar.beta := source.collar.beta_pos
  have hq : 0 ≤ literalSU3CollarContractionQ
      source.collar.L source.collar.R source.collar.beta
      (literalSU3CollarErrorRadius source.collar.R source.collar.beta
        source.collar.M source.collar.z)
      source.collar.M source.collar.delta :=
    source.collar.q_nonneg
  have hprod : source.Cstep *
      literalSU3CollarContractionQ source.collar.L source.collar.R
        source.collar.beta
        (literalSU3CollarErrorRadius source.collar.R source.collar.beta
          source.collar.M source.collar.z)
        source.collar.M source.collar.delta ≤
      source.Cstep * (source.Cerror / source.collar.beta) := by
    exact mul_le_mul_of_nonneg_left source.normalized_error_bound
      source.Cstep_nonneg
  calc
    |source.remainder| ≤ source.Cstep *
        literalSU3CollarContractionQ source.collar.L source.collar.R
          source.collar.beta
          (literalSU3CollarErrorRadius source.collar.R source.collar.beta
            source.collar.M source.collar.z)
          source.collar.M source.collar.delta :=
      source.coefficient_extraction
    _ ≤ source.Cstep * (source.Cerror / source.collar.beta) := hprod
    _ = source.Cβ / source.collar.beta := by
      unfold Cβ
      ring

theorem LiteralSU3WeakCouplingStepSource.q_lt_one
    (source : LiteralSU3WeakCouplingStepSource) :
    literalSU3CollarContractionQ source.collar.L source.collar.R
      source.collar.beta
      (literalSU3CollarErrorRadius source.collar.R source.collar.beta
        source.collar.M source.collar.z)
      source.collar.M source.collar.delta < 1 :=
  source.collar.q_lt_one

/-! ## A trajectory constructor that actually fills `remainder_bound` -/

structure LiteralSU3WeakCouplingTrajectorySource where
  beta : ℕ → ℝ
  b₀ : ℝ
  remainder : ℕ → ℝ
  step : ∀ m, beta (m + 1) = beta m - b₀ + remainder m
  beta_nonneg : ∀ m, 0 ≤ beta m
  beta_star : ℝ
  beta_star_pos : 0 < beta_star
  beta_ge_star : ∀ m, beta_star ≤ beta m
  steps : ∀ m, LiteralSU3WeakCouplingStepSource
  step_beta : ∀ m, (steps m).collar.beta = beta m
  step_remainder : ∀ m, (steps m).remainder = remainder m
  Cβ : ℝ
  Cβ_nonneg : 0 ≤ Cβ
  Cβ_dominates : ∀ m, (steps m).Cβ ≤ Cβ
  legacy_remainder_bound : ∀ m, |remainder m| ≤ 1 / (m + 1 : ℝ) ^ 2

def LiteralSU3WeakCouplingTrajectorySource.toRunningBetaData
    (source : LiteralSU3WeakCouplingTrajectorySource) :
    LiteralSU3WilsonRunningBetaData :=
  { beta := source.beta
    b₀ := source.b₀
    remainder := source.remainder
    beta_step := source.step
    beta_nonneg := source.beta_nonneg
    beta_star := source.beta_star
    beta_star_pos := source.beta_star_pos
    beta_ge_star := source.beta_ge_star
    Cβ := source.Cβ
    Cβ_nonneg := source.Cβ_nonneg
    remainder_bound := by
      intro m
      have hstep := (source.steps m).remainder_bound
      rw [source.step_remainder m] at hstep
      have hdom := source.Cβ_dominates m
      have hbeta : 0 < beta m :=
        lt_of_lt_of_le source.beta_star_pos (source.beta_ge_star m)
      calc
        |source.remainder m| ≤ (source.steps m).Cβ /
            (source.steps m).collar.beta := by
          simpa [source.step_remainder m] using hstep
        _ ≤ source.Cβ / (source.steps m).collar.beta := by
          exact div_le_div_of_nonneg_right hdom
            (le_of_lt (source.steps m).collar.beta_pos)
        _ = source.Cβ / source.beta m := by
          rw [source.step_beta m]
    legacy_remainder_bound := source.legacy_remainder_bound }

theorem LiteralSU3WeakCouplingTrajectorySource.remainder_bound
    (source : LiteralSU3WeakCouplingTrajectorySource) (m : ℕ) :
    |source.remainder m| ≤ source.Cβ / source.beta m := by
  exact (source.toRunningBetaData).remainder_bound m

theorem LiteralSU3WeakCouplingTrajectorySource.beta_step
    (source : LiteralSU3WeakCouplingTrajectorySource) (m : ℕ) :
    source.beta (m + 1) = source.beta m - source.b₀ + source.remainder m :=
  source.step m

def literalSU3WeakCouplingRemainderClayPromotion : Bool := false

theorem literalSU3WeakCouplingRemainderClayPromotion_false :
    literalSU3WeakCouplingRemainderClayPromotion = false := rfl

end RequestProject.YangMills
