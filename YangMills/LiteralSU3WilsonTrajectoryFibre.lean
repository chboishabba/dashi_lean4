import YangMills.LiteralSU3NextPhaseWeld

/-!
# Indexed same-object fibre for the literal Wilson trajectory

This is the shared middle for the collar, RG, E1, D2, and N1 consumers.  The
carrier is indexed by the scale, so a chart, Wilson weight, Gaussian weight,
residual, and transport map cannot silently be taken from different scales.
The record is deliberately algebraic: it does not manufacture the physical
uniform estimate, continuum limit, spectral recovery, or cumulant floor.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators

structure LiteralSU3IndexedWilsonFibre (F : ℕ → Type*) where
  chart : ∀ m, Set (F m)
  wilsonWeight : ∀ m, F m → ℝ
  gaussianWeight : ∀ m, F m → ℝ
  residual : ℕ → ℝ
  increment : ℕ → ℝ
  residual_step : ∀ m, residual (m + 1) = residual m + increment m
  transport : ∀ m, F m → F (m + 1)
  transport_chart : ∀ m, ∀ x, x ∈ chart m → transport m x ∈ chart (m + 1)
  same_wilson_source : Prop
  same_gaussian_source : Prop

def LiteralSU3IndexedWilsonFibre.partialResidual
    {F : ℕ → Type*} (source : LiteralSU3IndexedWilsonFibre F)
    (n : ℕ) : ℝ :=
  source.residual 0 + ∑ m in Finset.range n, source.increment m

theorem LiteralSU3IndexedWilsonFibre.residual_eq_partial
    {F : ℕ → Type*} (source : LiteralSU3IndexedWilsonFibre F)
    (n : ℕ) :
    source.residual n = source.partialResidual n := by
  induction n with
  | zero => simp [LiteralSU3IndexedWilsonFibre.partialResidual]
  | succ n ih =>
      rw [source.residual_step n, ih]
      simp only [LiteralSU3IndexedWilsonFibre.partialResidual,
        Finset.sum_range_succ]
      ring

/-! A trajectory weld binds the indexed fibre to the already existing scalar
RG, E1, D2, and N1 records.  The equalities are explicit same-object fields,
not aliases between independently chosen carriers. -/
structure LiteralSU3IndexedWilsonTrajectoryWeld
    (F : ℕ → Type*) (Ω Test H : Type*)
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    where
  fibre : LiteralSU3IndexedWilsonFibre F
  rg : LiteralSU3SameTrajectoryRGIncrement
  increment_same : ∀ m, fibre.increment m = rg.increment m
  e1 : LiteralSU3SameTrajectoryE1Source
  d2 : LiteralSU3SameTrajectoryD2Source
  n1 : LiteralSU3SameTrajectoryN1Source
  e1_same_fibre : ∀ m, e1.rg.increment m = fibre.increment m
  d2_same_e1 : d2.rg = e1.rg
  n1_same_e1 : n1.rg = e1.rg

/-! ## Literal restricted-collar instantiation

The next record is the concrete same-object entry point.  Its fibre is the
actual internal non-tree Wilson collar carrier at every scale.  The only
scale-dependent data are the running beta value and the supplied Gaussian
measurability witness; the chart itself is the literal exponential-chart
ball used by the finite collar source. -/

structure LiteralSU3LiteralCollarTrajectoryInput
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  beta : ℕ → ℝ
  hbeta : ∀ m, 0 ≤ beta m
  rg : LiteralSU3SameTrajectoryRGIncrement
  gaussianSource : ∀ m,
    LiteralSU3GaussianWeightMeasurabilitySource x₀ R (beta m) u_col u_ext

def LiteralSU3LiteralCollarTrajectoryInput.ofQuadraticAction
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (beta : ℕ → ℝ) (hbeta : ∀ m, 0 ≤ beta m)
    (rg : LiteralSU3SameTrajectoryRGIncrement)
    (hquad : ∀ m, Measurable (fun u_in =>
      su3CubeQuadAction L x₀ (R + 2)
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) (beta m))) :
    LiteralSU3LiteralCollarTrajectoryInput x₀ R u_col u_ext :=
  { beta := beta
    hbeta := hbeta
    rg := rg
    gaussianSource := fun m =>
      LiteralSU3GaussianWeightMeasurabilitySource.ofQuadraticAction
        x₀ R (beta m) u_col u_ext (hquad m) }

def literalSU3CollarTrajectoryCarrier
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    ℕ → Type :=
  fun _ => SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix

def literalSU3CollarChart
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Set (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Set.univ.pi (fun _ => su3ClassCostBall ((1 : ℝ) / 6))

theorem measurableSet_literalSU3CollarChart
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    MeasurableSet (literalSU3CollarChart x₀ R) := by
  unfold literalSU3CollarChart
  exact MeasurableSet.univ_pi fun _ =>
    (isOpen_su3_class_cost_ball ((1 : ℝ) / 6)).measurableSet

def literalSU3IndexedWilsonFibre_of_literalCollar
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (source : LiteralSU3LiteralCollarTrajectoryInput x₀ R u_col u_ext) :
    LiteralSU3IndexedWilsonFibre (literalSU3CollarTrajectoryCarrier x₀ R) := by
  let residual : ℕ → ℝ := sameTrajectoryPartialValue source.rg
  refine
    { chart := fun _ => literalSU3CollarChart x₀ R
      wilsonWeight := fun m u_in =>
        literalSU3CollarWilsonWeight x₀ R (source.beta m) u_col u_ext u_in
      gaussianWeight := fun m u_in =>
        literalSU3CollarGaussianWeight x₀ R (source.beta m) u_col u_ext u_in
      residual := residual
      increment := source.rg.increment
      residual_step := by
        intro m
        dsimp [residual, sameTrajectoryPartialValue]
        rw [Finset.sum_range_succ]
        ring
      transport := fun _ u_in => u_in
      transport_chart := by
        intro m u_in hu
        simpa using hu
      same_wilson_source :=
        ∀ m u_in, literalSU3CollarWilsonWeight x₀ R (source.beta m)
          u_col u_ext u_in = literalSU3CollarWilsonWeight x₀ R
            (source.beta m) u_col u_ext u_in
      same_gaussian_source :=
        ∀ m u_in, literalSU3CollarGaussianWeight x₀ R (source.beta m)
          u_col u_ext u_in = literalSU3CollarGaussianWeight x₀ R
            (source.beta m) u_col u_ext u_in }

theorem literalSU3IndexedWilsonFibre_of_literalCollar_wilsonWeight
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (source : LiteralSU3LiteralCollarTrajectoryInput x₀ R u_col u_ext)
    (m : ℕ) (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :
    (literalSU3IndexedWilsonFibre_of_literalCollar x₀ R u_col u_ext source)
        .wilsonWeight m u_in =
      literalSU3CollarWilsonWeight x₀ R (source.beta m) u_col u_ext u_in := rfl

theorem literalSU3IndexedWilsonFibre_of_literalCollar_gaussianWeight
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (source : LiteralSU3LiteralCollarTrajectoryInput x₀ R u_col u_ext)
    (m : ℕ) (u_in : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :
    (literalSU3IndexedWilsonFibre_of_literalCollar x₀ R u_col u_ext source)
        .gaussianWeight m u_in =
      literalSU3CollarGaussianWeight x₀ R (source.beta m) u_col u_ext u_in := rfl

theorem literalSU3IndexedWilsonFibre_of_literalCollar_gaussian_measurable
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (source : LiteralSU3LiteralCollarTrajectoryInput x₀ R u_col u_ext)
    (m : ℕ) :
    Measurable (fun u_in =>
      (literalSU3IndexedWilsonFibre_of_literalCollar x₀ R u_col u_ext source)
        .gaussianWeight m u_in) := by
  simpa [literalSU3IndexedWilsonFibre_of_literalCollar] using
    (source.gaussianSource m).measurable

theorem literalSU3IndexedWilsonFibre_of_literalCollar_denominator_floor
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (source : LiteralSU3LiteralCollarTrajectoryInput x₀ R u_col u_ext)
    (m : ℕ) :
    0 < literalSU3CollarDenominatorFloor L (source.beta m) ∧
      literalSU3CollarDenominatorFloor L (source.beta m) ≤
        ∫ u_in,
          (literalSU3IndexedWilsonFibre_of_literalCollar x₀ R u_col u_ext source)
            .wilsonWeight m u_in
          ∂(su3CollarInternalHaar L x₀ R) := by
  simpa [literalSU3IndexedWilsonFibre_of_literalCollar] using
    literalSU3CollarWilsonWeight_denominator_floor x₀ R
      (source.hbeta m) u_col u_ext

/-! ## Normalized Wilson comparison becomes the trajectory increment -/

def LiteralSU3CollarNormalizedSource.toStepDatum
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext) :
    LiteralSU3CollarStepDatum :=
  { M := source.M
    δ := source.δ
    ε := source.ε
    hM := source.hM
    hδ := source.hδ
    hε := source.hε
    Wbad := source.Wbad
    Qbad := source.Qbad
    Wgood := source.Wgood
    Qgood := source.Qgood
    hWbad := source.hWbad
    hQbad := source.hQbad
    hGood := source.hGood }

theorem LiteralSU3CollarNormalizedSource.toStepDatum_increment_eq
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext) :
    source.toStepDatum.increment =
      (∫ u_in, source.F u_in *
        literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
        ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in, literalSU3CollarWilsonWeight x₀ R β u_col u_ext u_in
          ∂(su3CollarInternalHaar L x₀ R)) -
      (∫ u_in, source.F u_in *
        literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
        ∂(su3CollarInternalHaar L x₀ R)) /
        (∫ u_in, literalSU3CollarGaussianWeight x₀ R β u_col u_ext u_in
          ∂(su3CollarInternalHaar L x₀ R)) := by
  change (source.Wbad + source.Wgood) - (source.Qbad + source.Qgood) = _
  rw [source.hWdecomp, source.hQdecomp]

theorem LiteralSU3CollarNormalizedSource.toStepDatum_increment_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {β : ℝ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3CollarNormalizedSource x₀ R β u_col u_ext) :
    |source.toStepDatum.increment| ≤ source.toStepDatum.bound := by
  rw [source.toStepDatum_increment_eq]
  exact LiteralSU3NormalizedWilsonFibreEstimate.ratio_bound_using_floor
    (su3CollarInternalHaar L x₀ R) source.toFibreEstimate

structure LiteralSU3NormalizedCollarTrajectoryInput
    {L : ℕ} [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) where
  beta : ℕ → ℝ
  normalized : ∀ m,
    LiteralSU3CollarNormalizedSource x₀ R (beta m) u_col u_ext
  C q : ℝ
  C_nonneg : 0 ≤ C
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  bound : ∀ m,
    |(normalized m).toStepDatum.increment| ≤ C * q ^ m

def LiteralSU3NormalizedCollarTrajectoryInput.toUniformMajorant
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3NormalizedCollarTrajectoryInput x₀ R u_col u_ext) :
    LiteralSU3UniformCollarMajorant :=
  { increment := fun m => (source.normalized m).toStepDatum.increment
    C := source.C
    q := source.q
    C_nonneg := source.C_nonneg
    q_nonneg := source.q_nonneg
    q_lt_one := source.q_lt_one
    bound := source.bound }

def LiteralSU3NormalizedCollarTrajectoryInput.toRG
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3NormalizedCollarTrajectoryInput x₀ R u_col u_ext) :
    LiteralSU3SameTrajectoryRGIncrement :=
  source.toUniformMajorant.toRG
    (fun m => (source.normalized m).toStepDatum)
    (by intro m; rfl)

theorem LiteralSU3IndexedWilsonTrajectoryWeld.fibre_increment_bound
    {F : ℕ → Type*} {Ω Test H : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3IndexedWilsonTrajectoryWeld F Ω Test H) (m : ℕ) :
    |source.fibre.increment m| ≤ (source.rg.collar m).bound := by
  rw [source.increment_same m]
  exact sameTrajectory_increment_bound source.rg m

theorem LiteralSU3IndexedWilsonTrajectoryWeld.same_trajectory_readback
    {F : ℕ → Type*} {Ω Test H : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3IndexedWilsonTrajectoryWeld F Ω Test H) :
    (∀ m, source.e1.rg.increment m = source.fibre.increment m) ∧
      source.d2.rg = source.e1.rg ∧ source.n1.rg = source.e1.rg := by
  exact ⟨source.e1_same_fibre, source.d2_same_e1, source.n1_same_e1⟩

theorem LiteralSU3IndexedWilsonTrajectoryWeld.partialResidual_eq_rg
    {F : ℕ → Type*} {Ω Test H : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (source : LiteralSU3IndexedWilsonTrajectoryWeld F Ω Test H) (n : ℕ) :
    source.fibre.partialResidual n =
      source.fibre.residual 0 + ∑ m in Finset.range n, source.rg.increment m := by
  simp [LiteralSU3IndexedWilsonFibre.partialResidual, source.increment_same]

/-! The concrete normalized source exposes the exact bound consumed by the
geometric majorant and the resulting same-trajectory convergence. -/

theorem LiteralSU3NormalizedCollarTrajectoryInput.increment_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3NormalizedCollarTrajectoryInput x₀ R u_col u_ext)
    (m : ℕ) :
    |(source.normalized m).toStepDatum.increment| ≤
      2 * (source.normalized m).M * (source.normalized m).δ +
        (source.normalized m).ε :=
  (source.normalized m).toStepDatum_increment_bound

theorem LiteralSU3NormalizedCollarTrajectoryInput.tsum_bound
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3NormalizedCollarTrajectoryInput x₀ R u_col u_ext) :
    (∑' m, |(source.normalized m).toStepDatum.increment|) ≤
      source.C / (1 - source.q) :=
  source.toUniformMajorant.tsum_bound

theorem LiteralSU3NormalizedCollarTrajectoryInput.partialValue_tendsto
    {L : ℕ} [NeZero L] {x₀ : FourDimensionalTorusSite L} {R : ℕ}
    {u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix}
    {u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix}
    (source : LiteralSU3NormalizedCollarTrajectoryInput x₀ R u_col u_ext) :
    Tendsto
      (sameTrajectoryPartialValue source.toRG)
      atTop (𝓝 (sameTrajectoryContinuumValue source.toRG)) :=
  sameTrajectory_partialValue_tendsto source.toRG

end RequestProject.YangMills
