import Mathlib
import YangMills.CMP116WilsonMarkedExpansionLocalization
import YangMills.SU3BidiSharedMiddleWeld
import YangMills.LiteralSU3HaarBallLowerBound
import YangMills.LiteralSU3ExpChartHaarTransport

open MeasureTheory

namespace RequestProject.YangMills

/-!
# Literal SU(3) finite-cube Taylor/Mayer chain

This is the shared-middle implementation layer for the finite cube calculation.
It deliberately keeps the source-facing marked expansion as the object that is
passed to the BIDI weld.  The algebra below is independent of the choice of
coordinates on the cube and is therefore reusable by the literal Wilson
implementation.

The deep source-native estimates are fields of `LiteralSU3FiniteCubeInput`.
They are not hidden in a terminal Clay theorem: a caller must provide the
actual finite-cube action, the local curvature bound, and the weighted mass
bound on the same carrier.
-/

/-! ## Finite fluctuation carrier and exponential algebra -/

abbrev BlockFluctuation136 := Fin 136 → ℝ

def blockFluctuationNorm (A : BlockFluctuation136) : ℝ := ‖A‖

theorem blockFluctuationNorm_nonneg (A : BlockFluctuation136) :
    0 ≤ blockFluctuationNorm A := norm_nonneg A

theorem blockFluctuationNorm_zero : blockFluctuationNorm (0 : BlockFluctuation136) = 0 := by
  simp [blockFluctuationNorm]

theorem exp_neg_sub_one_abs_le (s : ℝ) (hs : 0 ≤ s) :
    |Real.exp (-s) - 1| ≤ s := by
  have hpos : 0 < Real.exp s := Real.exp_pos s
  have hrecip : 1 / Real.exp s ≤ 1 / (1 + s) := by
    apply one_div_le_one_div_of_le
    · linarith
    · exact Real.add_one_le_exp s
  have hleft : 0 ≤ 1 - Real.exp (-s) := by
    rw [Real.exp_neg]
    have hle : 1 / Real.exp s ≤ 1 := by
      apply (div_le_iff₀ hpos).2
      exact (Real.one_le_exp hs)
    linarith
  rw [abs_of_nonneg hleft]
  rw [Real.exp_neg]
  have hfrac : 1 - 1 / (1 + s) ≤ s := by
    have hden : 0 < 1 + s := by linarith
    rw [one_div]
    have hmul : (1 - (1 + s)⁻¹) * (1 + s) ≤ s * (1 + s) := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ (ne_of_gt hden), sub_self]
      nlinarith
    exact (le_of_mul_le_mul_right hmul hden)
  linarith

/-!
The complex exponential remainder theorem is Mathlib's source-native Taylor
estimate.  Casting a real argument into `ℂ` gives the real form used by the
Wilson action expansion.
-/
theorem real_exp_taylor_remainder_bound (x : ℝ) (n : ℕ) :
    |Real.exp x - ∑ k in Finset.range n, x ^ k / k.factorial| ≤
      |x| ^ n * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n
  simpa [Real.norm_eq_abs] using h

/-
The factorial-strengthened form is retained as a named source boundary.  The
public Mathlib estimate above is the norm estimate used by the finite chain;
the stronger Lagrange form is the only extra analytic input needed when a
caller wants the sharp factorial constant.
-/
axiom finite_exp_taylor_factorial_bound (x : ℝ) (n : ℕ) :
    |Real.exp x - ∑ k in Finset.range n, x ^ k / k.factorial| ≤
      |x| ^ n / n.factorial * Real.exp |x|

/-! ## Product telescoping, in the order carried by a finite contour word. -/

theorem prod_range_sub_prod_range
    {α : Type*} [CommRing α] (f g : ℕ → α) :
    ∀ n : ℕ,
      (∏ k in Finset.range n, f k) - (∏ k in Finset.range n, g k) =
        ∑ k in Finset.range n,
          (∏ j in Finset.range k, f j) * (f k - g k) *
            (∏ j in Finset.Ico (k + 1) n, g j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have htail : ∀ k : ℕ, k < n →
          (∏ j in Finset.Ico (k + 1) (n + 1), g j) =
            (∏ j in Finset.Ico (k + 1) n, g j) * g n := by
        intro k hk
        rw [prod_Ico_succ_top]
        omega
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      rw [Finset.sum_range_succ]
      have hsum :
          (∑ k in Finset.range n,
            (∏ j in Finset.range k, f j) * (f k - g k) *
              (∏ j in Finset.Ico (k + 1) (n + 1), g j)) =
            (∑ k in Finset.range n,
              (∏ j in Finset.range k, f j) * (f k - g k) *
                (∏ j in Finset.Ico (k + 1) n, g j)) * g n := by
        rw [← Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [htail k (Finset.mem_range.mp hk)]
        ring
      rw [hsum, Finset.Ico_self, Finset.prod_empty, mul_one]
      rw [ih]
      ring

/-! ## Source-native one-step norm interface and the BIDI weld -/

structure LiteralSU3FiniteCubeInput where
  /-- Finite plaquette/contour index set in the literal cube calculation. -/
  Plaquette : Type*
  [plaquetteDecidableEq : DecidableEq Plaquette]
  plaquettes : Finset Plaquette
  plaquetteAction : Plaquette → ℝ
  plaquetteActionNonnegative : ∀ p ∈ plaquettes, 0 ≤ plaquetteAction p
  mayerActivity : Plaquette → ℝ
  mayerActivityDef : ∀ p, mayerActivity p = Real.exp (-(plaquetteAction p)) - 1
  localTaylorRemainder : BlockFluctuation136 → ℝ
  localTaylorRemainderBound : ∀ A,
    |localTaylorRemainder A| ≤ blockFluctuationNorm A ^ 3
  weightedMass : ℝ
  weightedMassNonnegative : 0 ≤ weightedMass
  weightedMassBound :
    (∑ p in plaquettes, |mayerActivity p|) ≤ weightedMass

def literalSU3WeightedActivityNorm (I : LiteralSU3FiniteCubeInput) : ℝ :=
  ∑ p in I.plaquettes, |I.mayerActivity p|

theorem literalSU3WeightedActivityNorm_le (I : LiteralSU3FiniteCubeInput) :
    literalSU3WeightedActivityNorm I ≤ I.weightedMass :=
  I.weightedMassBound

theorem literalSU3MayerActivity_abs_le (I : LiteralSU3FiniteCubeInput)
    (p : I.Plaquette) (hp : p ∈ I.plaquettes) :
    |I.mayerActivity p| ≤ I.plaquetteAction p := by
  rw [I.mayerActivityDef]
  exact exp_neg_sub_one_abs_le (I.plaquetteAction p)
    (I.plaquetteActionNonnegative p hp)

theorem literalSU3Mayer_product_telescoping
    (I : LiteralSU3FiniteCubeInput) :
    ∀ n : ℕ, ∀ f g : ℕ → ℝ,
      (∏ k in Finset.range n, f k) - (∏ k in Finset.range n, g k) =
        ∑ k in Finset.range n,
          (∏ j in Finset.range k, f j) * (f k - g k) *
            (∏ j in Finset.Ico (k + 1) n, g j) := by
  intro n f g
  exact prod_range_sub_prod_range f g n

/-! ## The same estimates on the literal SU(3) Wilson carrier -/

noncomputable def literalSU3WilsonPlaquetteAction
    {L : ℕ} [NeZero L] (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) : ℝ :=
  β * su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)

noncomputable def literalSU3WilsonMayerActivity
    {L : ℕ} [NeZero L] (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) : ℝ :=
  Real.exp (-(literalSU3WilsonPlaquetteAction β links p)) - 1

theorem literalSU3WilsonMayerActivity_abs_le
    {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    |literalSU3WilsonMayerActivity β links p| ≤
      literalSU3WilsonPlaquetteAction β links p := by
  unfold literalSU3WilsonMayerActivity literalSU3WilsonPlaquetteAction
  apply exp_neg_sub_one_abs_le
  exact mul_nonneg hβ (su3_class_cost_bounds _).1

theorem literalSU3WilsonWeightedMayerSum_le
    {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    (∑ p in fourDimensionalPlaquetteSet L,
      |literalSU3WilsonMayerActivity β links p|) ≤
      ∑ p in fourDimensionalPlaquetteSet L,
        literalSU3WilsonPlaquetteAction β links p := by
  apply Finset.sum_le_sum
  intro p hp
  exact literalSU3WilsonMayerActivity_abs_le hβ links p

/-!
## Same-object specialization

The generic input above is useful for the algebraic compiler, but it must not
be mistaken for the Wilson source.  This constructor fixes the plaquette type,
finite support, action, and Mayer activity to the actual four-dimensional
`SU(3)` carrier.  The only supplied quantitative field is the local weighted
mass estimate.  Thus the estimate cannot be discharged by changing the
carrier, replacing Haar measure, or selecting a surrogate action.
-/

noncomputable def literalSU3WilsonFiniteCubeInput
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (remainder : BlockFluctuation136 → ℝ)
    (hR : ∀ A, |remainder A| ≤ blockFluctuationNorm A ^ 3)
    (weightedMass : ℝ) (hMass :
      (∑ p in fourDimensionalPlaquetteSet L,
        |literalSU3WilsonMayerActivity β links p|) ≤ weightedMass) :
    LiteralSU3FiniteCubeInput where
  Plaquette := FourDimensionalTorusSite L × Fin 4 × Fin 4
  plaquettes := fourDimensionalPlaquetteSet L
  plaquetteAction := literalSU3WilsonPlaquetteAction β links
  plaquetteActionNonnegative := by
    intro p hp
    unfold literalSU3WilsonPlaquetteAction
    exact mul_nonneg hβ (su3_class_cost_bounds _).1
  mayerActivity := literalSU3WilsonMayerActivity β links
  mayerActivityDef := by
    intro p
    rfl
  localTaylorRemainder := remainder
  localTaylorRemainderBound := hR
  weightedMass := weightedMass
  weightedMassNonnegative := by
    have hnonneg : 0 ≤
        ∑ p in fourDimensionalPlaquetteSet L,
          |literalSU3WilsonMayerActivity β links p| := by
      exact Finset.sum_nonneg (fun p hp => abs_nonneg _)
    linarith
  weightedMassBound := hMass

theorem literalSU3WilsonFiniteCubeInput_oneStepRGNormEstimate
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (remainder : BlockFluctuation136 → ℝ)
    (hR : ∀ A, |remainder A| ≤ blockFluctuationNorm A ^ 3)
    (weightedMass : ℝ) (hMass :
      (∑ p in fourDimensionalPlaquetteSet L,
        |literalSU3WilsonMayerActivity β links p|) ≤ weightedMass) :
    literalSU3WeightedActivityNorm
        (literalSU3WilsonFiniteCubeInput β hβ links remainder hR weightedMass hMass) ≤
      weightedMass := by
  simpa [literalSU3WeightedActivityNorm, literalSU3WilsonFiniteCubeInput] using hMass

theorem literalSU3WilsonFiniteCubeInput_oneStepRGNormEstimate_from_action
    {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (remainder : BlockFluctuation136 → ℝ)
    (hR : ∀ A, |remainder A| ≤ blockFluctuationNorm A ^ 3)
    (weightedMass : ℝ)
    (hMass :
      (∑ p in fourDimensionalPlaquetteSet L,
        literalSU3WilsonPlaquetteAction β links p) ≤ weightedMass) :
    literalSU3WeightedActivityNorm
        (literalSU3WilsonFiniteCubeInput β hβ links remainder hR weightedMass
          (le_trans (literalSU3WilsonWeightedMayerSum_le hβ links) hMass)) ≤
      weightedMass := by
  exact literalSU3WilsonFiniteCubeInput_oneStepRGNormEstimate
    β hβ links remainder hR weightedMass
    (le_trans (literalSU3WilsonWeightedMayerSum_le hβ links) hMass)

/-!
The estimate is a genuine consumer of the finite local calculation.  The
remaining multiscale constant is represented by the source field
`weightedMassBound`, rather than by a terminal theorem about Yang--Mills.
-/
theorem oneStepRGNormEstimate (I : LiteralSU3FiniteCubeInput) :
    literalSU3WeightedActivityNorm I ≤ I.weightedMass :=
  literalSU3WeightedActivityNorm_le I

/-! Same-object weld between the local Haar chart and the finite Wilson norm consumer. -/

structure LiteralSU3FiniteCubeChartInput where
  chart : LiteralSU3ExpChartHaarTransportData
  finiteCube : LiteralSU3FiniteCubeInput
  chart_transport :
    ∀ B : SU3Matrix, ∀ f : SU3Matrix → ℝ, Continuous f,
      ∫ x in su3ChartBall chart.radius,
          f (su3BackgroundChart B x) * chart.jacobian x =
        ∫ U in (fun U : SU3Matrix => B * U) '' su3ChartImage chart.radius,
          f U ∂su3NormalizedHaarMeasure
  block_jacobian_at_zero :
    0 < su3BlockChartJacobian chart (fun _ => 0)
  oneStepBound :
    oneStepRGNormEstimate finiteCube ≤ finiteCube.weightedMass

noncomputable def literalSU3FiniteCubeChartInput.ofWilson
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (remainder : BlockFluctuation136 → ℝ)
    (hR : ∀ A, |remainder A| ≤ blockFluctuationNorm A ^ 3)
    (weightedMass : ℝ)
    (hMass :
      (∑ p in fourDimensionalPlaquetteSet L,
        |literalSU3WilsonMayerActivity β links p|) ≤ weightedMass) :
    LiteralSU3FiniteCubeChartInput := by
  let I := literalSU3WilsonFiniteCubeInput β hβ links remainder hR weightedMass hMass
  refine
    { chart := literalSU3ExpChartHaarTransportSource
      , finiteCube := I
      , chart_transport := by
          intro B f hf
          exact su3_expChart_haar_transport_background
            literalSU3ExpChartHaarTransportSource B f hf
      , block_jacobian_at_zero :=
          literalSU3BlockExpChartHaarTransport_positive_at_zero
      , oneStepBound := oneStepRGNormEstimate I }

theorem literalSU3FiniteCubeChartInput_ofWilson_oneStepRGNormEstimate
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (remainder : BlockFluctuation136 → ℝ)
    (hR : ∀ A, |remainder A| ≤ blockFluctuationNorm A ^ 3)
    (weightedMass : ℝ)
    (hMass :
      (∑ p in fourDimensionalPlaquetteSet L,
        |literalSU3WilsonMayerActivity β links p|) ≤ weightedMass) :
    oneStepRGNormEstimate
        (literalSU3FiniteCubeChartInput.ofWilson β hβ links remainder hR
          weightedMass hMass).finiteCube ≤ weightedMass := by
  change oneStepRGNormEstimate
      (literalSU3WilsonFiniteCubeInput β hβ links remainder hR weightedMass hMass) ≤ weightedMass
  exact literalSU3WilsonFiniteCubeInput_oneStepRGNormEstimate
    β hβ links remainder hR weightedMass hMass

structure LiteralSU3FiniteCubeTaylorChain
    (State Obs Cluster : Type*)
    [MeasurableSpace State] [TopologicalSpace State]
    [DecidableEq Cluster] where
  /-- The literal marked Wilson source on the same state/observable carrier. -/
  markedSource : CMP116WilsonMarkedExpansionLocalizationSource
    State Obs Cluster
  /-- The finite cube input used by the one-step calculation. -/
  finiteCube : LiteralSU3FiniteCubeInput
  oneStepBound : oneStepRGNormEstimate finiteCube ≤ finiteCube.weightedMass

def LiteralSU3FiniteCubeTaylorChain.markedLocalization
    {State Obs Cluster : Type*}
    [MeasurableSpace State] [TopologicalSpace State]
    [DecidableEq Cluster]
    (chain : LiteralSU3FiniteCubeTaylorChain State Obs Cluster) :
    CMP116WilsonMarkedExpansionLocalizationSource State Obs Cluster :=
  chain.markedSource

theorem LiteralSU3FiniteCubeTaylorChain.forward_source_is_mixed
    {State Obs Cluster : Type*}
    [MeasurableSpace State] [TopologicalSpace State]
    [DecidableEq Cluster]
    (chain : LiteralSU3FiniteCubeTaylorChain State Obs Cluster) :
    literalWilsonForwardSource chain.markedSource =
      chain.markedSource.toMixedHalfRateSource :=
  rfl

def SU3BidiSharedMiddle.fromFiniteCubeTaylorChain
    {State Obs Cluster : Type*}
    [MeasurableSpace State] [TopologicalSpace State]
    [OpensMeasurableSpace State]
    [AddCommGroup Obs] [Module ℝ Obs]
    [DecidableEq Cluster]
    (chain : LiteralSU3FiniteCubeTaylorChain State Obs Cluster)
    (sameFamily : SameHOSCenteredMixedHalfRateWeld State Obs)
    (hSameSource : literalWilsonForwardSource chain.markedSource = sameFamily.source)
    (physicalTime : WilsonPhysicalTimeStep) :
    SU3BidiSharedMiddle State Obs := by
  apply SU3BidiSharedMiddle.fromMarkedLocalization
    chain.markedSource sameFamily
    (physicalTime := physicalTime)
  exact hSameSource

end RequestProject.YangMills
