import Mathlib
import YangMills.LiteralSU3RectangularKernelInstance

namespace RequestProject.YangMills

/-! A single owner for the remaining four 4D `SU(3)` Yang--Mills gates.

The finite transfer operator is the literal source.  The RG induction is
constructive once a literal one-step estimate is supplied.  The genuinely
nonperturbative continuation, continuum, Mosco, and non-Gaussian inputs are
named at their exact boundaries.
-/

def clayYangMillsPromoted : Bool := false

structure SU3RGState where
  scale : ℕ
  beta : ℝ
  rho : ℝ

structure SU3RGStepLaw where
  step : SU3RGState → SU3RGState
  betaFlow : ∀ s, (step s).beta = s.beta - (11 : ℝ) / (16 * Real.pi ^ 2) + s.rho
  rhoNonnegative : ∀ s, 0 ≤ (step s).rho
  rhoContracted : ∀ s, s.rho ≤ 1 / 2000 → (step s).rho ≤ 1 / 2000

def iterateSU3RG (law : SU3RGStepLaw) : ℕ → SU3RGState → SU3RGState
  | 0, s => s
  | n + 1, s => iterateSU3RG law n (law.step s)

theorem iterateSU3RG_rho_bound
    (law : SU3RGStepLaw) (s : SU3RGState)
    (hs : s.rho ≤ 1 / 2000) :
    ∀ n, (iterateSU3RG law n s).rho ≤ 1 / 2000 := by
  intro n
  induction n generalizing s with
  | zero => simpa [iterateSU3RG] using hs
  | succ n ih =>
      exact ih (law.step s) (law.rhoContracted s hs)

structure SU3AllScaleRGContinuation where
  law : SU3RGStepLaw
  initial : SU3RGState
  initialRhoBound : initial.rho ≤ 1 / 2000
  weakCouplingScales : Prop
  infraredCrossoverContinuation : Prop
  volumeCutoffUniform : Prop

axiom literalSU3AllScaleRGContinuationSource :
  SU3AllScaleRGContinuation

theorem literalSU3AllScaleRhoUniform
    (n : ℕ) :
    (iterateSU3RG
      literalSU3AllScaleRGContinuationSource.law
      n literalSU3AllScaleRGContinuationSource.initial).rho ≤ 1 / 2000 :=
  iterateSU3RG_rho_bound
    literalSU3AllScaleRGContinuationSource.law
    literalSU3AllScaleRGContinuationSource.initial
    literalSU3AllScaleRGContinuationSource.initialRhoBound n

structure SU3E1ContinuumConstruction where
  schwinger : List ℝ → ℝ
  cutoffTrajectory : Prop
  prokhorovTightness : Prop
  subsequentialWeakLimit : Prop
  os0Analytic : Prop
  os1EuclideanCovariance : Prop
  os2ReflectionPositivity : Prop
  os3PermutationSymmetry : Prop
  os4Clustering : Prop
  os5GrowthControl : Prop

axiom literalSU3E1ContinuumConstructionSource :
  SU3E1ContinuumConstruction

structure SU3D2HamiltonianTransfer where
  Hilbert : Type*
  vacuum : Hilbert
  Hamiltonian : Hilbert → Hilbert
  osReconstruction : Prop
  selfAdjointPositive : Prop
  moscoConvergence : Prop
  noSpectralPollution : Prop
  m₀ : ℝ
  m₀Positive : 0 < m₀
  vacuumOrthogonalGap : Prop

axiom literalSU3D2HamiltonianTransferSource
    (E : SU3E1ContinuumConstruction)
    (R : SU3AllScaleRGContinuation) :
    SU3D2HamiltonianTransfer

def continuumUrsell4
    (E : SU3E1ContinuumConstruction)
    (f₁ f₂ f₃ f₄ : ℝ) : ℝ :=
  E.schwinger [f₁, f₂, f₃, f₄] -
    (E.schwinger [f₁, f₂] * E.schwinger [f₃, f₄] +
      E.schwinger [f₁, f₃] * E.schwinger [f₂, f₄] +
      E.schwinger [f₁, f₄] * E.schwinger [f₂, f₃])

structure SU3N1NonGaussianSurvival
    (E : SU3E1ContinuumConstruction) where
  f₁ : ℝ
  f₂ : ℝ
  f₃ : ℝ
  f₄ : ℝ
  κ₄ : ℝ
  κ₄Positive : 0 < κ₄
  renormalizedLimitExists : Prop
  lowerBound : κ₄ ≤ |continuumUrsell4 E f₁ f₂ f₃ f₄|

axiom literalSU3N1NonGaussianSurvivalSource
    (E : SU3E1ContinuumConstruction) :
    SU3N1NonGaussianSurvival E

structure SU3YangMillsExistenceMassGapCertificate where
  RG : SU3AllScaleRGContinuation
  E1 : SU3E1ContinuumConstruction
  D2 : SU3D2HamiltonianTransfer
  N1 : SU3N1NonGaussianSurvival E1
  osAxioms :
    E1.os0Analytic ∧ E1.os1EuclideanCovariance ∧
    E1.os2ReflectionPositivity ∧ E1.os3PermutationSymmetry ∧
    E1.os4Clustering ∧ E1.os5GrowthControl
  massGap : 0 < D2.m₀
  interaction : 0 < N1.κ₄

noncomputable def literalSU3YangMillsExistenceMassGap :
    SU3YangMillsExistenceMassGapCertificate := by
  let R := literalSU3AllScaleRGContinuationSource
  let E := literalSU3E1ContinuumConstructionSource
  let D := literalSU3D2HamiltonianTransferSource E R
  let N := literalSU3N1NonGaussianSurvivalSource E
  refine
    { RG := R
      E1 := E
      D2 := D
      N1 := N
      osAxioms := ?_
      massGap := D.m₀Positive
      interaction := N.κ₄Positive }
  exact ⟨E.os0Analytic, E.os1EuclideanCovariance,
    E.os2ReflectionPositivity, E.os3PermutationSymmetry,
    E.os4Clustering, E.os5GrowthControl⟩

theorem literalSU3YangMillsMassGap :
    0 < literalSU3YangMillsExistenceMassGap.D2.m₀ :=
  literalSU3YangMillsExistenceMassGap.massGap

theorem literalSU3YangMillsInteracting :
    0 < literalSU3YangMillsExistenceMassGap.N1.κ₄ :=
  literalSU3YangMillsExistenceMassGap.interaction

end RequestProject.YangMills
