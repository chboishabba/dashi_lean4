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

end RequestProject.YangMills
