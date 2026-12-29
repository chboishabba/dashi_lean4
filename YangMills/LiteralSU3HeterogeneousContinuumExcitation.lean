import Mathlib
import YangMills.LiteralSU3HeterogeneousContinuumContraction
import YangMills.OSCenteredExcitationSector

/-!
# Canonical Continuum Vacuum and Even-Step Positive Excitation Semigroup for Literal SU(3)

This module constructs the canonical constant-observable vacuum `Ω` and restricts
even discrete Euclidean time steps `2 * t` of `su3ContinuumHilbertSemigroup` to
the orthogonal excitation sector `vacuumOrthogonalSubmodule Ω`, unconditionally
and without assuming cluster decay.

## Source attribution

- Osterwalder–Schrader positivity, transfer semigroup, and vacuum-orthogonal
  excitation sector calibration:
  K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's functions*,
  Comm. Math. Phys. 31 (1973), 83–112, DOI: `10.1007/BF01645738`;
  Comm. Math. Phys. 42 (1975), 281–305, DOI: `10.1007/BF01608978`.
- The carrier `SU3CylinderTestSpace`, constant unit observable
  `su3ConstantUnitVec`, and continuum diagonal probability measure are DASHI
  formal reconstructions from `LiteralSU3HeterogeneousContinuumContraction` and
  `OSCenteredExcitationSector`.
-/

namespace RequestProject.YangMills

open MeasureTheory Filter
open scoped Topology
open scoped InnerProductSpace

section CanonicalVacuumAndEvenExcitation

/-- Elementary arity-zero constant `1` observable in `SU3TimeIndexedCylinderTest`. -/
noncomputable def su3ConstantUnitTest : SU3TimeIndexedCylinderTest where
  arity := 0
  slot := Fin.elim0
  fn := BoundedContinuousFunction.const (Fin 0 → ℝ) 1

/-- Formal unit cylinder vector representing the constant observable `1`. -/
noncomputable def su3ConstantUnitVec : SU3CylinderTestSpace :=
  Finsupp.single su3ConstantUnitTest 1

@[simp]
theorem su3TimeIndexedShift_constantUnitTest :
    su3TimeIndexedShift su3ConstantUnitTest = su3ConstantUnitTest := by
  dsimp [su3TimeIndexedShift, su3ConstantUnitTest]
  congr 1
  funext i
  exact Fin.elim0 i

@[simp]
theorem su3CylinderShift_constantUnitVec :
    su3CylinderShift su3ConstantUnitVec = su3ConstantUnitVec := by
  dsimp [su3CylinderShift, su3ConstantUnitVec]
  rw [Finsupp.mapDomain_single, su3TimeIndexedShift_constantUnitTest]

@[simp]
theorem su3CylinderShift_iterate_constantUnitVec (t : ℕ) :
    (su3CylinderShift ^ t) su3ConstantUnitVec = su3ConstantUnitVec := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ']
      change su3CylinderShift ((su3CylinderShift ^ t) su3ConstantUnitVec) = su3ConstantUnitVec
      rw [ih, su3CylinderShift_constantUnitVec]

@[simp]
theorem su3CylinderPosEval_constantUnitVec (x : ℕ → ℝ) :
    su3CylinderPosEval su3ConstantUnitVec x = 1 := by
  simp [su3CylinderPosEval, su3ConstantUnitVec, su3CylinderPosEvalTest, su3ConstantUnitTest]

@[simp]
theorem su3CylinderRefEval_constantUnitVec (x : ℕ → ℝ) :
    su3CylinderRefEval su3ConstantUnitVec x = 1 := by
  simp [su3CylinderRefEval, su3ConstantUnitVec, su3CylinderRefEvalTest, su3ConstantUnitTest]

/-- Canonical constant-observable vacuum `Ω` in the literal heterogeneous `SU(3)`
continuum OS Hilbert space. -/
noncomputable def su3ContinuumVacuum
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    (su3HeterogeneousContinuumOSGramData β hβ rawPos).Hilbert :=
  (su3HeterogeneousContinuumOSGramData β hβ rawPos).rawVector su3ConstantUnitVec

theorem su3ContinuumOSGram_constantUnitVec_self
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    (su3HeterogeneousContinuumOSGramData β hβ rawPos).gram
        su3ConstantUnitVec su3ConstantUnitVec = 1 := by
  change (∫ x : ℕ → ℝ,
      su3CylinderRefEval su3ConstantUnitVec x *
        su3CylinderPosEval su3ConstantUnitVec x
      ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos)) = 1
  simp only [su3CylinderRefEval_constantUnitVec, su3CylinderPosEval_constantUnitVec, mul_one,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

theorem su3ContinuumOSGram_constantUnitVec_left
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (v : SU3CylinderTestSpace) :
    (su3HeterogeneousContinuumOSGramData β hβ rawPos).gram su3ConstantUnitVec v =
      ∫ x : ℕ → ℝ, su3CylinderPosEval v x
        ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos) := by
  change (∫ x : ℕ → ℝ,
      su3CylinderRefEval su3ConstantUnitVec x * su3CylinderPosEval v x
      ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos)) = _
  simp only [su3CylinderRefEval_constantUnitVec, one_mul]

/-- The canonical vacuum `Ω` has unit norm (`⟪Ω, Ω⟫_ℝ = 1`). -/
theorem su3ContinuumVacuum_normalized
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    ⟪su3ContinuumVacuum β hβ rawPos, su3ContinuumVacuum β hβ rawPos⟫_ℝ = 1 := by
  let data := su3HeterogeneousContinuumOSGramData β hβ rawPos
  change ⟪UniformSpace.Completion.coe'
        (Submodule.Quotient.mk su3ConstantUnitVec : data.PreHilbert),
      UniformSpace.Completion.coe'
        (Submodule.Quotient.mk su3ConstantUnitVec : data.PreHilbert)⟫_ℝ = 1
  rw [UniformSpace.Completion.inner_coe]
  exact su3ContinuumOSGram_constantUnitVec_self β hβ rawPos

/-- Inner product with the canonical vacuum computes the continuum positive-half expectation. -/
theorem su3_continuum_vacuum_inner_eq_integral
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (v : SU3CylinderTestSpace) :
    ⟪su3ContinuumVacuum β hβ rawPos,
      (su3HeterogeneousContinuumOSGramData β hβ rawPos).rawVector v⟫_ℝ =
      ∫ x : ℕ → ℝ, su3CylinderPosEval v x
        ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos) := by
  let data := su3HeterogeneousContinuumOSGramData β hβ rawPos
  change ⟪UniformSpace.Completion.coe'
        (Submodule.Quotient.mk su3ConstantUnitVec : data.PreHilbert),
      UniformSpace.Completion.coe'
        (Submodule.Quotient.mk v : data.PreHilbert)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe]
  exact su3ContinuumOSGram_constantUnitVec_left β hβ rawPos v

/-- Every discrete time step of `su3ContinuumHilbertSemigroup` fixes the canonical vacuum `Ω`. -/
theorem su3ContinuumHilbertSemigroup_vacuumFixed
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ) :
    su3ContinuumHilbertSemigroup β hβ base t
        (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)) =
      su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base) := by
  let data := su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)
  change data.hilbertTranslation (su3CylinderShift ^ t)
      (su3_shift_coherent_continuum_contraction β hβ base t)
      (UniformSpace.Completion.coe'
        (Submodule.Quotient.mk su3ConstantUnitVec : data.PreHilbert)) =
    UniformSpace.Completion.coe'
      (Submodule.Quotient.mk su3ConstantUnitVec : data.PreHilbert)
  rw [data.hilbertTranslation_coe]
  congr 1
  exact congrArg (Submodule.Quotient.mk) (su3CylinderShift_iterate_constantUnitVec t)

/-- Even discrete time steps `2 * t` form a symmetric, positive, contractive discrete
semigroup on the continuum OS Hilbert space fixing `Ω`. -/
noncomputable def su3ContinuumEvenSemigroup
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ) :
    (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert →L[ℝ]
      (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert :=
  su3ContinuumHilbertSemigroup β hβ base (2 * t)

theorem su3ContinuumEvenSemigroup_zero
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) :
    su3ContinuumEvenSemigroup β hβ base 0 =
      ContinuousLinearMap.id ℝ
        (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert := by
  simp [su3ContinuumEvenSemigroup, su3ContinuumHilbertSemigroup_zero]

theorem su3ContinuumEvenSemigroup_add
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (s t : ℕ) :
    su3ContinuumEvenSemigroup β hβ base (s + t) =
      (su3ContinuumEvenSemigroup β hβ base s).comp
        (su3ContinuumEvenSemigroup β hβ base t) := by
  dsimp [su3ContinuumEvenSemigroup]
  rw [Nat.mul_add, su3ContinuumHilbertSemigroup_add]

theorem su3ContinuumEvenSemigroup_norm_le
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x : (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert) :
    ‖su3ContinuumEvenSemigroup β hβ base t x‖ ≤ ‖x‖ :=
  su3ContinuumHilbertSemigroup_norm_le β hβ base (2 * t) x

theorem su3ContinuumEvenSemigroup_symm
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x y : (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert) :
    ⟪su3ContinuumEvenSemigroup β hβ base t x, y⟫_ℝ =
      ⟪x, su3ContinuumEvenSemigroup β hβ base t y⟫_ℝ :=
  su3ContinuumHilbertSemigroup_symm β hβ base (2 * t) x y

theorem su3ContinuumEvenSemigroup_nonneg
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x : (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert) :
    0 ≤ ⟪x, su3ContinuumEvenSemigroup β hβ base t x⟫_ℝ :=
  su3ContinuumHilbertSemigroup_even_nonneg β hβ base t x

theorem su3ContinuumEvenSemigroup_vacuumFixed
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ) :
    su3ContinuumEvenSemigroup β hβ base t
        (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)) =
      su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base) :=
  su3ContinuumHilbertSemigroup_vacuumFixed β hβ base (2 * t)

theorem su3ContinuumEvenSemigroup_preserves_excitation
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    {x : (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert}
    (hx : x ∈ vacuumOrthogonalSubmodule
      (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base))) :
    su3ContinuumEvenSemigroup β hβ base t x ∈ vacuumOrthogonalSubmodule
      (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)) :=
  os_transfer_preserves_vacuumOrthogonal
    (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base))
    (su3ContinuumEvenSemigroup β hβ base t).toLinearMap
    (su3ContinuumEvenSemigroup_vacuumFixed β hβ base t)
    (fun u v => (su3ContinuumEvenSemigroup_symm β hβ base t u v).symm)
    hx

/-- Canonical restriction of the even-step discrete semigroup `su3ContinuumEvenSemigroup`
to the vacuum-orthogonal excitation sector `vacuumOrthogonalSubmodule Ω`. -/
noncomputable def su3ContinuumEvenExcitationSemigroup
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ) :
    vacuumOrthogonalSubmodule (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)) →L[ℝ]
      vacuumOrthogonalSubmodule (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)) :=
  { toLinearMap :=
      ((su3ContinuumEvenSemigroup β hβ base t).toLinearMap.domRestrict
        (vacuumOrthogonalSubmodule
          (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)))).codRestrict
        (vacuumOrthogonalSubmodule
          (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)))
        (fun x => su3ContinuumEvenSemigroup_preserves_excitation β hβ base t x.property)
    cont :=
      (su3ContinuumEvenSemigroup β hβ base t).continuous.comp continuous_subtype_val |>.subtype_mk
        (fun x => su3ContinuumEvenSemigroup_preserves_excitation β hβ base t x.property) }

theorem su3ContinuumEvenExcitationSemigroup_zero
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) :
    su3ContinuumEvenExcitationSemigroup β hβ base 0 =
      ContinuousLinearMap.id ℝ
        (vacuumOrthogonalSubmodule
          (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base))) := by
  ext x
  change su3ContinuumEvenSemigroup β hβ base 0 (x : _) = (x : _)
  rw [su3ContinuumEvenSemigroup_zero]
  rfl

theorem su3ContinuumEvenExcitationSemigroup_add
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (s t : ℕ) :
    su3ContinuumEvenExcitationSemigroup β hβ base (s + t) =
      (su3ContinuumEvenExcitationSemigroup β hβ base s).comp
        (su3ContinuumEvenExcitationSemigroup β hβ base t) := by
  ext x
  change su3ContinuumEvenSemigroup β hβ base (s + t) (x : _) =
    su3ContinuumEvenSemigroup β hβ base s (su3ContinuumEvenSemigroup β hβ base t (x : _))
  rw [su3ContinuumEvenSemigroup_add]
  rfl

theorem su3ContinuumEvenExcitationSemigroup_norm_le
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x : vacuumOrthogonalSubmodule
      (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base))) :
    ‖su3ContinuumEvenExcitationSemigroup β hβ base t x‖ ≤ ‖x‖ :=
  su3ContinuumEvenSemigroup_norm_le β hβ base t (x : _)

theorem su3ContinuumEvenExcitationSemigroup_symm
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x y : vacuumOrthogonalSubmodule
      (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base))) :
    ⟪su3ContinuumEvenExcitationSemigroup β hβ base t x, y⟫_ℝ =
      ⟪x, su3ContinuumEvenExcitationSemigroup β hβ base t y⟫_ℝ :=
  su3ContinuumEvenSemigroup_symm β hβ base t (x : _) (y : _)

theorem su3ContinuumEvenExcitationSemigroup_nonneg
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x : vacuumOrthogonalSubmodule
      (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base))) :
    0 ≤ ⟪x, su3ContinuumEvenExcitationSemigroup β hβ base t x⟫_ℝ :=
  su3ContinuumEvenSemigroup_nonneg β hβ base t (x : _)

/-- Centered cylinder vectors span a dense subspace of `Ω⊥` without assuming clustering. -/
theorem su3ContinuumExcitation_dense_span
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    Dense
      (Submodule.span ℝ
        (Set.range
          ((su3HeterogeneousContinuumOSGramData β hβ rawPos).centeredRawVector
            (su3ContinuumVacuum β hβ rawPos)
            (su3ContinuumVacuum_normalized β hβ rawPos))) :
        Set (vacuumOrthogonalSubmodule (su3ContinuumVacuum β hβ rawPos))) :=
  (su3HeterogeneousContinuumOSGramData β hβ rawPos).dense_centeredRawVector_span
    (su3ContinuumVacuum β hβ rawPos)
    (su3ContinuumVacuum_normalized β hβ rawPos)

/-- Connected/centered matrix element identity on `Ω⊥` for `su3ContinuumEvenExcitationSemigroup`. -/
theorem su3_continuum_centered_even_correlation
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (v w : SU3CylinderTestSpace) :
    let data := su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)
    let Ω := su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)
    let hNorm := su3ContinuumVacuum_normalized β hβ (su3ShiftCoherentRawPos base)
    ⟪data.centeredRawVector Ω hNorm v,
        su3ContinuumEvenExcitationSemigroup β hβ base t
          (data.centeredRawVector Ω hNorm w)⟫_ℝ =
      ⟪data.rawVector v,
          su3ContinuumEvenSemigroup β hβ base t (data.rawVector w)⟫_ℝ -
        (∫ x : ℕ → ℝ, su3CylinderPosEval v x
          ∂(su3HeterogeneousContinuumGlobalMeasure β hβ (su3ShiftCoherentRawPos base))) *
        (∫ x : ℕ → ℝ, su3CylinderPosEval w x
          ∂(su3HeterogeneousContinuumGlobalMeasure β hβ (su3ShiftCoherentRawPos base))) := by
  dsimp only
  let data := su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)
  let Ω := su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base)
  let hNorm := su3ContinuumVacuum_normalized β hβ (su3ShiftCoherentRawPos base)
  have h1 :
      ⟪data.centeredRawVector Ω hNorm v,
          su3ContinuumEvenExcitationSemigroup β hβ base t
            (data.centeredRawVector Ω hNorm w)⟫_ℝ =
        ⟪osCenteredWilsonVector Ω (data.rawVector v),
          su3ContinuumEvenSemigroup β hβ base t
            (osCenteredWilsonVector Ω (data.rawVector w))⟫_ℝ := rfl
  rw [h1]
  have hcorr := os_centered_mixed_semigroup_correlation Ω (data.rawVector v) (data.rawVector w)
    (su3ContinuumEvenSemigroup β hβ base t).toLinearMap hNorm
    (su3ContinuumEvenSemigroup_vacuumFixed β hβ base t)
    (fun x y => (su3ContinuumEvenSemigroup_symm β hβ base t x y).symm)
  change ⟪osCenteredWilsonVector Ω (data.rawVector v),
      su3ContinuumEvenSemigroup β hβ base t (osCenteredWilsonVector Ω (data.rawVector w))⟫_ℝ =
    ⟪data.rawVector v, su3ContinuumEvenSemigroup β hβ base t (data.rawVector w)⟫_ℝ -
      ⟪Ω, data.rawVector v⟫_ℝ * ⟪Ω, data.rawVector w⟫_ℝ at hcorr
  rw [hcorr]
  rw [su3_continuum_vacuum_inner_eq_integral β hβ (su3ShiftCoherentRawPos base) v,
    su3_continuum_vacuum_inner_eq_integral β hβ (su3ShiftCoherentRawPos base) w]

end CanonicalVacuumAndEvenExcitation

end RequestProject.YangMills
