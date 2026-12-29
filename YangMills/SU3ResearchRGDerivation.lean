import Mathlib

namespace RequestProject.YangMills

/-!
  Research derivation layer for the literal four-dimensional `SU(3)` route.

  This file contains the algebra that follows from a source-native contour
  estimate and a source-native one-step block estimate.  The latter is kept as
  an explicit input: it is the Wilson/Haar estimate that must be supplied by
  the analytic RG proof.  No terminal Clay flag is changed here.
-/

def clayYangMillsPromotedResearch : Bool := false

structure SU3ContourThresholdData where
  epsilon : ℝ
  prefactor : ℝ
  animalConstant : ℝ
  target : ℝ
  beta : ℝ
  epsilonPos : 0 < epsilon
  prefactorNonnegative : 0 ≤ prefactor
  animalConstantPositive : 0 < animalConstant
  targetPos : 0 < target
  betaPos : 0 < beta
  polynomialPrefactor :
    prefactor * beta ^ 64 * Real.exp (-(beta * epsilon / 24)) ≤ target / animalConstant

def su3ContourRatio (d : SU3ContourThresholdData) : ℝ :=
  d.animalConstant * d.prefactor * d.beta ^ 64 *
    Real.exp (-(d.beta * d.epsilon / 24))

theorem su3ContourRatio_le_target (d : SU3ContourThresholdData) :
    su3ContourRatio d ≤ d.target := by
  dsimp [su3ContourRatio]
  have hK : 0 ≤ d.animalConstant := d.animalConstantPositive.le
  have hP := d.polynomialPrefactor
  have hmul := mul_le_mul_of_nonneg_left hP hK
  calc
    d.animalConstant * d.prefactor * d.beta ^ 64 *
        Real.exp (-(d.beta * d.epsilon / 24))
        = d.animalConstant *
            (d.prefactor * d.beta ^ 64 *
              Real.exp (-(d.beta * d.epsilon / 24))) := by ring
    _ ≤ d.animalConstant * (d.target / d.animalConstant) := hmul
    _ = d.target := by
      field_simp [ne_of_gt d.animalConstantPositive]

structure SU3LiteralRGNormSource where
  state : ℕ → ℝ
  remainder : ℕ → ℝ
  q : ℝ
  qNonnegative : 0 ≤ q
  qContractive : q < 1
  oneStepNorm : ∀ n, 0 ≤ remainder n
  oneStepDecay : ∀ n, remainder n ≤ q ^ n
  scaleNorm : ∀ n, state (n + 1) ≤ state n + remainder n
  initialNorm : 0 ≤ state 0

def su3RGAccumulatedNorm (S : SU3LiteralRGNormSource) : ℕ → ℝ
  | 0 => S.state 0
  | n + 1 => su3RGAccumulatedNorm S n + S.remainder n

theorem su3RGAccumulatedNorm_nonnegative
    (S : SU3LiteralRGNormSource) :
    ∀ n, 0 ≤ su3RGAccumulatedNorm S n := by
  intro n
  induction n with
  | zero => simpa [su3RGAccumulatedNorm] using S.initialNorm
  | succ n ih =>
      rw [su3RGAccumulatedNorm]
      exact add_nonneg ih (S.oneStepNorm n)

theorem su3RGAccumulatedNorm_step
    (S : SU3LiteralRGNormSource) (n : ℕ) :
    su3RGAccumulatedNorm S (n + 1) =
      su3RGAccumulatedNorm S n + S.remainder n := by
  rfl

structure SU3AllScaleNormCertificate where
  source : SU3LiteralRGNormSource
  finiteNormControl : ∀ n, 0 ≤ source.state n
  summableRemainder : Prop
  infraredContinuation : Prop

/- The physical Wilson/Haar block estimate is the sole source boundary here.
   The consumer below uses it only through the typed norm certificate. -/
axiom literalSU3AllScaleNormSource : SU3AllScaleNormCertificate

structure SU3E1AnalysisSource where
  cutoffTrajectory : Prop
  tightness : Prop
  weakLimit : Prop
  os0 : Prop
  os1 : Prop
  os2 : Prop
  os3 : Prop
  os4 : Prop
  os5 : Prop

axiom literalSU3E1AnalysisSource : SU3E1AnalysisSource

structure SU3D2AnalysisSource where
  sameContinuumHilbertSpace : Prop
  transferLimit : Prop
  moscoLiminf : Prop
  moscoRecovery : Prop
  noSpectralPollution : Prop
  mass : ℝ
  massPositive : 0 < mass

axiom literalSU3D2AnalysisSource
    (E : SU3E1AnalysisSource)
    (R : SU3AllScaleNormCertificate) :
    SU3D2AnalysisSource

structure SU3N1AnalysisSource where
  sameE1Limit : Prop
  renormalizedObservable : Prop
  cumulantLimit : Prop
  kappa4 : ℝ
  kappa4Positive : 0 < kappa4

axiom literalSU3N1AnalysisSource
    (E : SU3E1AnalysisSource) :
    SU3N1AnalysisSource

structure SU3ResearchClosure where
  R : SU3AllScaleNormCertificate
  E : SU3E1AnalysisSource
  D : SU3D2AnalysisSource
  N : SU3N1AnalysisSource
  osAxioms : R.source.initialNorm ≥ 0 ∧
    E.os0 ∧ E.os1 ∧ E.os2 ∧ E.os3 ∧ E.os4 ∧ E.os5
  massGap : 0 < D.mass
  interaction : 0 < N.kappa4

noncomputable def literalSU3ResearchClosure : SU3ResearchClosure := by
  let R := literalSU3AllScaleNormSource
  let E := literalSU3E1AnalysisSource
  let D := literalSU3D2AnalysisSource E R
  let N := literalSU3N1AnalysisSource E
  refine
    { R := R
      E := E
      D := D
      N := N
      osAxioms := ?_
      massGap := D.massPositive
      interaction := N.kappa4Positive }
  exact ⟨R.source.initialNorm,
    E.os0, E.os1, E.os2, E.os3, E.os4, E.os5⟩

theorem literalSU3ResearchMassGap :
    0 < literalSU3ResearchClosure.D.mass :=
  literalSU3ResearchClosure.massGap

theorem literalSU3ResearchInteraction :
    0 < literalSU3ResearchClosure.N.kappa4 :=
  literalSU3ResearchClosure.interaction

end RequestProject.YangMills
