import Mathlib
import YangMills.LiteralSU3NextPhaseWeld
import YangMills.LiteralSU3SameTrajectoryRGIncrement
import YangMills.LiteralSU3CollarLocalGaussianSource

/-!
# Literal SU(3) running-coupling source weld

This module is the shared-middle weld between the finite normalized collar
estimate and the scale trajectory.  It does not identify a perturbative
remainder without a Wilson source for that remainder.  Instead it gives that
source one exact, reusable type and derives the running-beta consumer and the
all-scale majorant from it.

The distinction is important: the local theorem
`literalSU3CollarNormalizedErrorConstant_at_errorRadius_lt_one` proves a
finite-scale normalized contraction.  It does not, by itself, imply the beta
recurrence or its `Cβ / β` remainder estimate.  Those are carried here by
`LiteralSU3WilsonRunningBetaData`, so downstream code cannot silently replace
the literal Wilson trajectory with a different sequence.
-/

noncomputable section

namespace RequestProject.YangMills

open Filter
open scoped BigOperators

/-! ## One finite Wilson trajectory source -/

structure LiteralSU3WilsonRunningBetaData where
  beta : ℕ → ℝ
  b₀ : ℝ
  remainder : ℕ → ℝ
  beta_step : ∀ m, beta (m + 1) = beta m - b₀ + remainder m
  beta_nonneg : ∀ m, 0 ≤ beta m
  beta_star : ℝ
  beta_star_pos : 0 < beta_star
  beta_ge_star : ∀ m, beta_star ≤ beta m
  Cβ : ℝ
  Cβ_nonneg : 0 ≤ Cβ
  remainder_bound : ∀ m, |remainder m| ≤ Cβ / beta m
  legacy_remainder_bound : ∀ m, |remainder m| ≤ 1 / (m + 1 : ℝ) ^ 2

def literalSU3RunningBetaSource_ofWilsonTrajectory
    (source : LiteralSU3WilsonRunningBetaData) :
    LiteralSU3RunningBetaSource :=
  { beta := source.beta
    b₀ := source.b₀
    remainder := source.remainder
    beta_step := source.beta_step
    remainder_bound := source.legacy_remainder_bound
    beta_nonneg := source.beta_nonneg }

theorem literalSU3RunningBetaSource_ofWilsonTrajectory_step
    (source : LiteralSU3WilsonRunningBetaData) (m : ℕ) :
    source.beta (m + 1) = source.beta m - source.b₀ + source.remainder m :=
  source.beta_step m

theorem literalSU3RunningBetaSource_ofWilsonTrajectory_remainder
    (source : LiteralSU3WilsonRunningBetaData) (m : ℕ) :
    |source.remainder m| ≤ source.Cβ / source.beta m :=
  source.remainder_bound m

theorem literalSU3RunningBetaSource_ofWilsonTrajectory_beta_positive
    (source : LiteralSU3WilsonRunningBetaData) (m : ℕ) :
    0 < source.beta m := by
  exact lt_of_lt_of_le source.beta_star_pos (source.beta_ge_star m)

theorem literalSU3RunningBetaSource_ofWilsonTrajectory_uniform_remainder
    (source : LiteralSU3WilsonRunningBetaData) (m : ℕ) :
    |source.remainder m| ≤ source.Cβ / source.beta_star := by
  have hβ : 0 < source.beta m :=
    literalSU3RunningBetaSource_ofWilsonTrajectory_beta_positive source m
  have hstar : 0 < source.beta_star := source.beta_star_pos
  have hdiv : source.Cβ / source.beta m ≤ source.Cβ / source.beta_star := by
    exact div_le_div_of_nonneg_left source.Cβ_nonneg
      (le_of_lt hstar) (source.beta_ge_star m)
  exact (source.remainder_bound m).trans hdiv

theorem literalSU3RunningBetaSource_ofWilsonTrajectory_iterate
    (source : LiteralSU3WilsonRunningBetaData) (n : ℕ) :
    source.beta n = source.beta 0 - (n : ℝ) * source.b₀ +
      ∑ m in Finset.range n, source.remainder m := by
  exact LiteralSU3RunningBetaSource.beta_iterate
    (literalSU3RunningBetaSource_ofWilsonTrajectory source) n

/-! ## Local normalized collar step attached to the same beta value -/

structure LiteralSU3WilsonCollarStepSource where
  L R : ℕ
  beta M delta z : ℝ
  beta_pos : 0 < beta
  M_nonneg : 0 ≤ M
  delta_nonneg : 0 ≤ delta
  z_pos : 0 < z
  denominator_floor : z ≤ literalSU3CollarDenominatorFloor L beta
  bad_mass_small : delta ≤ 1 / (8 * max M 1)
  normalized_q :
    literalSU3CollarNormalizedErrorConstant L R beta
      (literalSU3CollarErrorRadius R beta M z) M delta < 1

def literalSU3WilsonCollarStepSource.of_error_radius
    (L R : ℕ) {beta M delta z : ℝ}
    (hbeta : 0 < beta) (hM : 0 ≤ M) (hdelta : 0 ≤ delta)
    (hz : 0 < z)
    (hfloor : z ≤ literalSU3CollarDenominatorFloor L beta)
    (hbad : delta ≤ 1 / (8 * max M 1)) :
    LiteralSU3WilsonCollarStepSource :=
  { L := L
    R := R
    beta := beta
    M := M
    delta := delta
    z := z
    beta_pos := hbeta
    M_nonneg := hM
    delta_nonneg := hdelta
    z_pos := hz
    denominator_floor := hfloor
    bad_mass_small := hbad
    normalized_q :=
      literalSU3CollarNormalizedErrorConstant_at_errorRadius_lt_one
        L R hbeta hM hdelta hz hfloor hbad }

theorem LiteralSU3WilsonCollarStepSource.q_lt_one
    (source : LiteralSU3WilsonCollarStepSource) :
    literalSU3CollarContractionQ source.L source.R source.beta
      (literalSU3CollarErrorRadius source.R source.beta source.M source.z)
      source.M source.delta < 1 := by
  exact literalSU3CollarOneStepQ_lt_one
    source.L source.R source.beta
    (literalSU3CollarErrorRadius source.R source.beta source.M source.z)
    source.M source.delta source.M_nonneg source.delta_nonneg
    source.beta_pos.le
    (literalSU3CollarErrorRadius_pos source.R source.beta_pos
      source.M_nonneg source.z_pos).le
    source.normalized_q

theorem LiteralSU3WilsonCollarStepSource.q_nonneg
    (source : LiteralSU3WilsonCollarStepSource) :
    0 ≤ literalSU3CollarContractionQ source.L source.R source.beta
      (literalSU3CollarErrorRadius source.R source.beta source.M source.z)
      source.M source.delta := by
  exact literalSU3CollarOneStepQ_nonneg
    source.L source.R source.beta
    (literalSU3CollarErrorRadius source.R source.beta source.M source.z)
    source.M source.delta source.M_nonneg source.delta_nonneg
    source.beta_pos.le
    (literalSU3CollarErrorRadius_pos source.R source.beta_pos
      source.M_nonneg source.z_pos).le

theorem literalSU3WilsonSelectedCollarBadMass
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (hEven : Even L) (x₀ : FourDimensionalTorusSite L)
    {delta beta : ℝ} (hdelta : 0 < delta)
    (hbeta : su3GaussianCubeBeta (R + 2) delta ≤ beta)
    (hE : MeasurableSet (su3CollarSmallFieldEvent L x₀ R beta)) :
    (((su3FiniteWilsonProbability L beta
        (by linarith [su3_gaussian_cube_beta_ge_one (R + 2) delta]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)).real
        (su3CollarSmallFieldEvent L x₀ R beta)ᶜ) ≤ delta := by
  exact literalSU3CollarWeightedBadMass_from_literal_probability
    L hRL hEven x₀ hdelta hbeta hE

def LiteralSU3WilsonCollarStepSource.of_even_wilson
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (hEven : Even L) (x₀ : FourDimensionalTorusSite L)
    {delta beta M : ℝ} (hdelta : 0 < delta)
    (hbeta : su3GaussianCubeBeta (R + 2) delta ≤ beta)
    (hE : MeasurableSet (su3CollarSmallFieldEvent L x₀ R beta))
    (hM : 0 ≤ M) (hdeltaSmall : delta ≤ 1 / (8 * max M 1)) :
    LiteralSU3WilsonCollarStepSource := by
  have hbeta_pos : 0 < beta := by
    have htwo : 2 ≤ beta :=
      (su3_gaussian_cube_beta_ge_two (R + 2) delta).trans hbeta
    linarith
  have hbad := literalSU3WilsonSelectedCollarBadMass
    L hRL hEven x₀ hdelta hbeta hE
  let z : ℝ := literalSU3CollarDenominatorFloor L beta
  have hz : 0 < z := by
    dsimp [z]
    exact literalSU3CollarDenominatorFloor_pos L beta
  refine LiteralSU3WilsonCollarStepSource.of_error_radius
    L R hbeta_pos hM hdelta.le hz le_rfl hdeltaSmall

theorem LiteralSU3WilsonCollarStepSource.of_even_wilson_q_lt_one
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (hEven : Even L) (x₀ : FourDimensionalTorusSite L)
    {delta beta M : ℝ} (hdelta : 0 < delta)
    (hbeta : su3GaussianCubeBeta (R + 2) delta ≤ beta)
    (hE : MeasurableSet (su3CollarSmallFieldEvent L x₀ R beta))
    (hM : 0 ≤ M) (hdeltaSmall : delta ≤ 1 / (8 * max M 1)) :
    literalSU3CollarNormalizedErrorConstant L R beta
        (literalSU3CollarErrorRadius R beta M
          (literalSU3CollarDenominatorFloor L beta)) M delta < 1 := by
  let source := LiteralSU3WilsonCollarStepSource.of_even_wilson
    L hRL hEven x₀ hdelta hbeta hE hM hdeltaSmall
  exact source.normalized_q

/-! ## Same-object all-scale weld -/

structure LiteralSU3WilsonAllScaleRGSource where
  running : LiteralSU3WilsonRunningBetaData
  oneStep : ℕ → LiteralSU3WilsonCollarStepSource
  oneStep_beta : ∀ m, (oneStep m).beta = running.beta m
  oneStep_q : ℕ → ℝ
  oneStep_q_eq : ∀ m,
    oneStep_q m = literalSU3CollarContractionQ
      (oneStep m).L (oneStep m).R (oneStep m).beta
      (literalSU3CollarErrorRadius (oneStep m).R
        (oneStep m).beta (oneStep m).M (oneStep m).z)
      (oneStep m).M (oneStep m).delta
  increment : ℕ → ℝ
  majorantC majorantQ : ℝ
  majorantC_nonneg : 0 ≤ majorantC
  majorantQ_nonneg : 0 ≤ majorantQ
  majorantQ_lt_one : majorantQ < 1
  increment_bound : ∀ m, |increment m| ≤ majorantC * majorantQ ^ m
  beta_crossover : ℕ
  tailC tailQ : ℝ
  tailC_nonneg : 0 ≤ tailC
  tailQ_nonneg : 0 ≤ tailQ
  tailQ_lt_one : tailQ < 1
  tail_bound : ∀ m, beta_crossover ≤ m →
    |increment m| ≤ tailC * tailQ ^ (m - beta_crossover)

def LiteralSU3WilsonAllScaleRGSource.uniformMajorant
    (source : LiteralSU3WilsonAllScaleRGSource) :
    LiteralSU3UniformOneStepSource :=
  { C := source.majorantC
    q := source.majorantQ
    C_nonneg := source.majorantC_nonneg
    q_nonneg := source.majorantQ_nonneg
    q_lt_one := source.majorantQ_lt_one
    increment := source.increment
    bound := source.increment_bound }

theorem LiteralSU3WilsonAllScaleRGSource.oneStep_q_lt_one
    (source : LiteralSU3WilsonAllScaleRGSource) (m : ℕ) :
    source.oneStep_q m < 1 := by
  rw [source.oneStep_q_eq m]
  exact (source.oneStep m).q_lt_one

theorem LiteralSU3WilsonAllScaleRGSource.oneStep_q_nonneg
    (source : LiteralSU3WilsonAllScaleRGSource) (m : ℕ) :
    0 ≤ source.oneStep_q m := by
  rw [source.oneStep_q_eq m]
  exact (source.oneStep m).q_nonneg

theorem LiteralSU3WilsonAllScaleRGSource.increment_summable
    (source : LiteralSU3WilsonAllScaleRGSource) :
    Summable (fun m => |source.increment m|) := by
  have hbound : ∀ m, |source.increment m| ≤
      source.majorantC * source.majorantQ ^ m := by
    intro m
    exact source.increment_bound m
  exact sameTrajectory_summable_abs_of_geometric_majorant _
    source.majorantQ_nonneg source.majorantQ_lt_one
    source.majorantC_nonneg hbound

theorem LiteralSU3WilsonAllScaleRGSource.ir_tail_summable
    (source : LiteralSU3WilsonAllScaleRGSource) :
    Summable (fun m => |source.increment (m + source.beta_crossover)|) := by
  have hbound : ∀ m, |source.increment (m + source.beta_crossover)| ≤
      source.tailC * source.tailQ ^ m := by
    intro m
    simpa [Nat.add_sub_cancel_left] using
      source.tail_bound (m + source.beta_crossover) (by omega)
  exact sameTrajectory_summable_abs_of_geometric_majorant _
    source.tailQ_nonneg source.tailQ_lt_one source.tailC_nonneg hbound

def LiteralSU3WilsonAllScaleRGSource.toRG
    (source : LiteralSU3WilsonAllScaleRGSource)
    (collar : ℕ → LiteralSU3CollarStepDatum)
    (hEq : ∀ m, source.increment m = (collar m).increment) :
    LiteralSU3SameTrajectoryRGIncrement :=
  literalSU3SameTrajectoryRGIncrement_of_geometric
    source.increment collar hEq source.majorantQ_nonneg
    source.majorantQ_lt_one source.majorantC_nonneg source.increment_bound

theorem LiteralSU3WilsonAllScaleRGSource.toRG_same_increment
    (source : LiteralSU3WilsonAllScaleRGSource)
    (collar : ℕ → LiteralSU3CollarStepDatum)
    (hEq : ∀ m, source.increment m = (collar m).increment) (m : ℕ) :
    (source.toRG collar hEq).increment m = source.increment m := rfl

def literalSU3WilsonRunningBetaSource_clayPromotion : Bool := false

theorem literalSU3WilsonRunningBetaSource_clayPromotion_false :
    literalSU3WilsonRunningBetaSource_clayPromotion = false := rfl

end RequestProject.YangMills
