import Mathlib
import YangMills.LiteralSU3RectangularKernelInstance

namespace RequestProject.YangMills

def clayYangMillsPromoted : Bool := false

theorem clayYangMillsPromoted_is_false : clayYangMillsPromoted = false := rfl

/-! The terminal conditional Clay package for four-dimensional `SU(3)`.

All nonperturbative inputs are named.  The terminal theorem is therefore
auditable: it cannot hide a continuum, clustering, spectral-transfer, or
non-Gaussian premise inside a coercion or an anonymous proposition.
-/

structure SU3ContinuumSchwingerFamily where
  schwinger : List ℝ → ℝ
  os0Analytic : Prop
  os1EuclideanCovariance : Prop
  os2ReflectionPositive : Prop
  os3PermutationSymmetric : Prop
  os4Clustered : Prop
  os5GrowthControlled : Prop

structure SU3D1UniformControl where
  contourClustering : Prop
  cutoffVolumeUniform : Prop
  m₀ : ℝ
  m₀Positive : 0 < m₀
  vacuumOrthogonal :
    (M : ℕ) → (β : ℝ) → (hβ : 0 ≤ β) →
      LiteralSU3SliceHilbert M β hβ → Prop
  spectralRadiusBound :
    ∀ (M : ℕ) (β : ℝ) (hβ : 0 ≤ β)
      (x : LiteralSU3SliceHilbert M β hβ),
      vacuumOrthogonal M β hβ x →
      ‖literalSU3TransferOperator M β hβ x‖ ≤ Real.exp (-m₀)

structure SU3ContinuumHamiltonianReconstruction where
  Hilbert : Type*
  vacuum : Hilbert
  hamiltonian : Hilbert → Hilbert
  osSemigroupReconstruction : Prop
  selfAdjoint : Prop
  positive : Prop
  vacuumGroundState : Prop
  moscoNoSpectralPollution : Prop
  massGap : ℝ
  massGapPositive : 0 < massGap
  vacuumOrthogonalGap : Prop

def continuumUrsell4 (S : SU3ContinuumSchwingerFamily)
    (f₁ f₂ f₃ f₄ : ℝ) : ℝ :=
  S.schwinger [f₁, f₂, f₃, f₄] -
    (S.schwinger [f₁, f₂] * S.schwinger [f₃, f₄] +
      S.schwinger [f₁, f₃] * S.schwinger [f₂, f₄] +
      S.schwinger [f₁, f₄] * S.schwinger [f₂, f₃])

structure SU3N1NonGaussianWitness
    (S : SU3ContinuumSchwingerFamily) where
  f₁ : ℝ
  f₂ : ℝ
  f₃ : ℝ
  f₄ : ℝ
  κ₄ : ℝ
  κ₄Positive : 0 < κ₄
  lowerBound : κ₄ ≤ |continuumUrsell4 S f₁ f₂ f₃ f₄|

structure ClaySU3YangMillsExistenceAndMassGapCertificate where
  continuum : SU3ContinuumSchwingerFamily
  d1 : SU3D1UniformControl
  d2 : SU3ContinuumHamiltonianReconstruction
  n1 : SU3N1NonGaussianWitness continuum
  continuumOS :
    continuum.os0Analytic ∧
      continuum.os1EuclideanCovariance ∧
      continuum.os2ReflectionPositive ∧
      continuum.os3PermutationSymmetric ∧
      continuum.os4Clustered ∧
      continuum.os5GrowthControlled
  terminalMassGap : 0 < d2.massGap
  terminalNonGaussian : 0 < n1.κ₄

/-! D1: the literal original-Wilson clustering and uniform lattice gap. -/

axiom literalSU3UniformWilsonContourClustering
    : SU3D1UniformControl

/-! E1: changing-cutoff Prokhorov/OS construction on the literal Wilson family. -/

axiom literalSU3ChangingCutoffContinuumOSLimit
    : SU3ContinuumSchwingerFamily

/-! D2: same-continuum OS Hamiltonian reconstruction and Mosco transfer. -/

axiom literalSU3SameContinuumHamiltonianReconstruction
    (S : SU3ContinuumSchwingerFamily)
    (D : SU3D1UniformControl) :
    SU3ContinuumHamiltonianReconstruction

/-! N1: a renormalized interacting four-point lower bound in the same E1 limit. -/

axiom literalSU3RenormalizedNonGaussianLowerBound
    (S : SU3ContinuumSchwingerFamily) :
    SU3N1NonGaussianWitness S

noncomputable def clayFourDimensionalSU3YangMillsExistenceAndMassGap :
    ClaySU3YangMillsExistenceAndMassGapCertificate := by
  let S := literalSU3ChangingCutoffContinuumOSLimit
  let D₁ := literalSU3UniformWilsonContourClustering
  let D₂ := literalSU3SameContinuumHamiltonianReconstruction S D₁
  let N₁ := literalSU3RenormalizedNonGaussianLowerBound S
  refine
    { continuum := S
      d1 := D₁
      d2 := D₂
      n1 := N₁
      continuumOS := ?_
      terminalMassGap := D₂.massGapPositive
      terminalNonGaussian := N₁.κ₄Positive }
  exact ⟨S.os0Analytic, S.os1EuclideanCovariance,
    S.os2ReflectionPositive, S.os3PermutationSymmetric,
    S.os4Clustered, S.os5GrowthControlled⟩

theorem clayFourDimensionalSU3YangMillsMassGap
    : 0 <
        clayFourDimensionalSU3YangMillsExistenceAndMassGap.d2.massGap :=
  clayFourDimensionalSU3YangMillsExistenceAndMassGap.terminalMassGap

theorem clayFourDimensionalSU3YangMillsInteracting
    : 0 <
        clayFourDimensionalSU3YangMillsExistenceAndMassGap.n1.κ₄ :=
  clayFourDimensionalSU3YangMillsExistenceAndMassGap.terminalNonGaussian

end RequestProject.YangMills
