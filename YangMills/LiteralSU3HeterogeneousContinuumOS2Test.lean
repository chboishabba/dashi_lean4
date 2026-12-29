import YangMills.LiteralSU3HeterogeneousContinuumOS2
import YangMills.LiteralSU3HeterogeneousCylinderBridgeTest

namespace RequestProject.YangMills

/-- Concrete non-constant running coupling schedule `β k = k + 1`. -/
def su3RunningCouplingExample (k : ℕ) : ℝ :=
  (k : ℝ) + 1

theorem su3RunningCouplingExample_nonneg (k : ℕ) :
    0 ≤ su3RunningCouplingExample k := by
  unfold su3RunningCouplingExample
  positivity

/-- Concrete running-coupling `SU(3)` continuum global measure on `ℕ → ℝ`. -/
noncomputable def su3ConcreteContinuumGlobalMeasure : MeasureTheory.Measure (ℕ → ℝ) :=
  su3HeterogeneousContinuumGlobalMeasure
    su3RunningCouplingExample su3RunningCouplingExample_nonneg su3ConcreteMarginRawFamily

/-- Concrete running-coupling continuum OS2 positivity theorem. -/
theorem su3_concrete_projective_os_positive :
    (su3HeterogeneousNormMomentSource
      su3RunningCouplingExample su3RunningCouplingExample_nonneg
      su3ConcreteMarginRawFamily).ProjectiveCylinderOSPositive
      su3PrefixReflectedProduct :=
  su3_heterogeneous_projective_os_positive
    su3RunningCouplingExample su3RunningCouplingExample_nonneg su3ConcreteMarginRawFamily

#print axioms su3HeterogeneousUniformBoundSource
#print axioms su3HeterogeneousNormMomentSource
#print axioms su3HeterogeneousContinuumGlobalMeasure
#print axioms su3HeterogeneousContinuumGlobalMeasure_prefix
#print axioms su3_heterogeneous_projective_os_positive
#print axioms su3_heterogeneous_continuum_os2_gram
#print axioms su3ConcreteContinuumGlobalMeasure
#print axioms su3_concrete_projective_os_positive

end RequestProject.YangMills
