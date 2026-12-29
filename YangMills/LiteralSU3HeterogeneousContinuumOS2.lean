import YangMills.LiteralSU3HeterogeneousCylinderBridge
import YangMills.CountableObservableCoordinateMoment
import YangMills.ProjectiveCylinderOSContinuum

/-!
# Continuum OS2 Positivity for Running-Coupling Literal `SU(3)` Cylinder Laws

Provenance / attribution (DASHI formal bridge over upstream repository sources):
- Lattice gauge action and reflection positivity on literal `SU(3)`: Wilson (1974),
  *Confinement of quarks*, Phys. Rev. D 10, 2445
  (`https://doi.org/10.1103/PhysRevD.10.2445`), formalized via
  `YangMills.LiteralSU3HeterogeneousCylinderBridge`.
- Osterwalder–Schrader reflection positivity framework: Osterwalder & Schrader (1973, 1975),
  Comm. Math. Phys. 31, 83–112 (`https://doi.org/10.1007/BF01645738`) and
  Comm. Math. Phys. 42, 281–305 (`https://doi.org/10.1007/BF01608978`).
- Countable-coordinate Prokhorov / Ionescu–Tulcea continuum construction and OS2 transfer:
  upstream `YangMills.CountableObservableCoordinateMoment`,
  `YangMills.CountableObservableNormMomentContinuum`, and
  `YangMills.ProjectiveCylinderOSContinuum`.

This module contains the DASHI formal bridge assembly: for any nonnegative running coupling
schedule `β : ℕ → ℝ` (`hβ : ∀ k, 0 ≤ β k`) and any cutoff-indexed family of positive-half
observables `rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)`, each compact cylinder
coordinate takes values in `[-1, 1]`, yielding an unconditional
`RealCountableObservableUniformBoundSource` (hence `RealCountableObservableNormMomentSource`),
a continuum probability measure `globalMeasure : Measure (ℕ → ℝ)` matching every diagonal
weak-limit prefix law, and `ProjectiveCylinderOSPositive` for `su3PrefixReflectedProduct`.

## Contraction mismatch (`OSGramHilbertSemigroup`)

The OS semigroup contraction hypothesis (`hContract : ∀ v, B (T v) (T v) ≤ B v v` in
`OSGramHilbertSemigroup.lean`) is NOT unconditionally derivable at this cut without
additional continuum time-translation / coherent-observable structure:
1. On finite torus `ZMod (2 * M)`, `SU3PosHalfObservable M` is not closed under one-step time
   shift (`t = M` wraps across the reflection hyperplane); `su3MarginTimeShift M K` only maps
   `SU3MarginObservable M (K + 1) →ₗ[ℝ] SU3MarginObservable M K` (requiring margin slack).
2. Here `rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)` is an arbitrary cutoff-indexed
   family, and `SU3PositivePrefixTest` is a sigma type over prefix lengths without a time-shift
   endomorphism `T : V →ₗ[ℝ] V` compatible with `su3PrefixReflectedProduct`.
3. Passing finite-torus Gibbs shift invariance to a continuum Gram contraction on the OS
   completion requires choosing a shift-coherent infinite-margin observable family and proving
   prefix-compatible time-translation invariance of the diagonal limit measure together with
   repeated Cauchy–Schwarz / spectral norm bounds.
-/

open Filter MeasureTheory Preorder
open scoped Topology

namespace RequestProject.YangMills

/--
Unconditional bounded-coordinate source on `SU3HeterogeneousCylinderState` for any
nonnegative running coupling schedule `β : ℕ → ℝ` and cutoff family `rawPos`.
Every cylinder coordinate is a `tanh`-compressed paired observable taking values in `[-1, 1]`.
-/
noncomputable def su3HeterogeneousUniformBoundSource
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    RealCountableObservableUniformBoundSource SU3HeterogeneousCylinderState where
  cutoffLaw := su3HeterogeneousCylinderCutoffLaw β hβ
    (su3PairedRawObservable rawPos) (su3PairedRawObservable_measurable rawPos)
  observable := fun i z => su3HeterogeneousCylinderCoordinate i z
  observableMeasurable := fun i => (su3HeterogeneousCylinderCoordinate i).continuous.measurable
  coordinateBound := fun _ => 1
  coordinateBoundNonneg := fun _ => by norm_num
  observableAbsLe := fun i z => abs_le.mpr (z i).property

/--
Unconditional `RealCountableObservableNormMomentSource` obtained from the uniform `[-1, 1]`
coordinate bound on `SU3HeterogeneousCylinderState`.
-/
noncomputable def su3HeterogeneousNormMomentSource
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    RealCountableObservableNormMomentSource SU3HeterogeneousCylinderState :=
  (su3HeterogeneousUniformBoundSource β hβ rawPos).toNormMomentSource

/--
Constructed continuum probability measure on `ℕ → ℝ` for the running-coupling `SU(3)`
heterogeneous cylinder laws.
-/
noncomputable def su3HeterogeneousContinuumGlobalMeasure
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    Measure (ℕ → ℝ) :=
  (su3HeterogeneousNormMomentSource β hβ rawPos).globalMeasure

instance su3HeterogeneousContinuumGlobalMeasureIsProbability
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    IsProbabilityMeasure (su3HeterogeneousContinuumGlobalMeasure β hβ rawPos) :=
  (su3HeterogeneousNormMomentSource β hβ rawPos).globalMeasureIsProbability

/-- Every finite prefix marginal of `su3HeterogeneousContinuumGlobalMeasure` equals the diagonal weak limit. -/
theorem su3HeterogeneousContinuumGlobalMeasure_prefix
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (n : ℕ) :
    (su3HeterogeneousContinuumGlobalMeasure β hβ rawPos).map (frestrictLe n) =
      (realFinSuccLawToIic n
          ((su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.limit (n + 1)) :
        Measure ((i : Finset.Iic n) → ℝ)) :=
  (su3HeterogeneousNormMomentSource β hβ rawPos).globalMeasure_prefix n

/-- Along the diagonal subsequence, every finite cutoff marginal converges weakly to its limit. -/
theorem su3HeterogeneousContinuumDiagonal_converges
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (m : ℕ) :
    Tendsto
      ((su3HeterogeneousNormMomentSource β hβ rawPos).family.marginal m ∘
        (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence)
      atTop
      (𝓝 ((su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.limit m)) :=
  (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal_converges m

/--
Unconditional continuum OS2 positivity for the running-coupling literal `SU(3)` projective
cylinder family along the diagonal weak limit.
-/
theorem su3_heterogeneous_projective_os_positive
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    (su3HeterogeneousNormMomentSource β hβ rawPos).ProjectiveCylinderOSPositive
      su3PrefixReflectedProduct := by
  apply RealCountableObservableNormMomentSource.projective_cylinder_os_positive_of_cutoff
  intro m r tests coeff k
  exact su3_heterogeneous_cutoff_os2 β hβ rawPos m r tests coeff
    ((su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k)

/-- Explicit OS2 Gram form on every finite-prefix diagonal weak limit. -/
theorem su3_heterogeneous_continuum_os2_gram
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (m r : ℕ) (tests : Fin r → SU3PositivePrefixTest) (coeff : Fin r → ℝ) :
    0 ≤ ∫ x : Fin m → ℝ,
      (∑ i : Fin r, ∑ j : Fin r,
        (coeff i * coeff j) • su3PrefixReflectedProduct m (tests i) (tests j)) x
      ∂(((su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.limit m :
          ProbabilityMeasure (Fin m → ℝ)) : Measure (Fin m → ℝ)) :=
  su3_heterogeneous_projective_os_positive β hβ rawPos m r tests coeff

end RequestProject.YangMills
