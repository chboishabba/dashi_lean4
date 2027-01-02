import Mathlib
import YangMills.LiteralSU3ExpChartHaarLowerBound
import YangMills.LiteralSU3CubeTreeExpChartLinearization

open MeasureTheory
open scoped BigOperators

namespace RequestProject
namespace YangMills

/-!
# Local SU(3) exponential-chart Haar transport

This module is deliberately split at the real analytic interface.  The algebraic
chart, its inverse on the small-field image, and left translation of normalized
Haar measure are proved here.  The genuine eight-dimensional change-of-variables
formula is represented by one named source record, so it cannot be confused with
the already-proved finite-cube localization estimate.
-/

abbrev SU3ChartCoordinates := Fin 8 → ℝ

noncomputable def su3NormalizedHaarMeasure : Measure SU3Matrix :=
  (((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
      Measure SU3Matrix))

def su3ChartBall (r : ℝ) : Set SU3ChartCoordinates :=
  Metric.ball 0 r

def su3ChartImage (r : ℝ) : Set SU3Matrix :=
  su3ExpChart '' su3ChartBall r

def su3BackgroundChart (B : SU3Matrix) (x : SU3ChartCoordinates) : SU3Matrix :=
  B * su3ExpChart x

theorem su3NormalizedHaar_left_translation_map (B : SU3Matrix) :
    Measure.map (fun U : SU3Matrix => B * U) su3NormalizedHaarMeasure =
      su3NormalizedHaarMeasure := by
  exact compact_group_native_haar_left_invariant SU3Matrix B

theorem su3NormalizedHaar_left_translation_measurePreserving (B : SU3Matrix) :
    MeasurePreserving (fun U : SU3Matrix => B * U)
      su3NormalizedHaarMeasure su3NormalizedHaarMeasure := by
  refine ⟨(continuous_mul_left B).measurable.aemeasurable,
    su3NormalizedHaar_left_translation_map B⟩

theorem su3BackgroundChart_map_factorization
    (B : SU3Matrix) (ν : Measure SU3ChartCoordinates)
    (hchart : AEMeasurable su3ExpChart ν) :
    Measure.map (su3BackgroundChart B) ν =
      Measure.map (fun U : SU3Matrix => B * U)
        (Measure.map su3ExpChart ν) := by
  rw [Measure.map_map]
  · rfl
  · fun_prop
  · exact hchart

theorem su3BackgroundChart_pushforward_of_haar
    (B : SU3Matrix) (ν : Measure SU3ChartCoordinates)
    (hν : Measure.map su3ExpChart ν = su3NormalizedHaarMeasure)
    (hchart : AEMeasurable su3ExpChart ν) :
    Measure.map (su3BackgroundChart B) ν = su3NormalizedHaarMeasure := by
  rw [su3BackgroundChart_map_factorization B ν hchart, hν]
  exact su3NormalizedHaar_left_translation_map B

theorem su3BackgroundChart_integral_reduction
    (B : SU3Matrix) (ν : Measure SU3ChartCoordinates)
    (f : SU3Matrix → ℝ) (hf : AEStronglyMeasurable f su3NormalizedHaarMeasure)
    (hν : Measure.map su3ExpChart ν = su3NormalizedHaarMeasure)
    (hchart : AEMeasurable su3ExpChart ν) :
    ∫ x, f (su3BackgroundChart B x) ∂ν =
      ∫ U, f U ∂su3NormalizedHaarMeasure := by
  have hmap := su3BackgroundChart_pushforward_of_haar B ν hν hchart
  rw [← hmap]
  exact MeasureTheory.integral_map (by fun_prop) hf

theorem su3Chart_inverse_on_cost_ball
    {U : SU3Matrix} (hU : U ∈ su3ClassCostBall ((1 : ℝ) / 6)) :
    su3ExpChart (su3LogCoords U) = U := by
  exact (su3_expChart_su3LogCoords_eq hU).1

theorem su3Chart_coordinates_of_exp
    (x : SU3ChartCoordinates)
    (hx : ‖su3ToOp (su3HermMatrix x)‖ < Real.pi) :
    su3LogCoords (su3ExpChart x) = x := by
  exact su3_logCoords_su3ExpChart_eq hx

theorem su3Chart_ball_radius_pos :
    0 < Real.pi / (3 * Real.sqrt 2) := by
  positivity

structure LiteralSU3ExpChartHaarTransportData where
  radius : ℝ
  radius_pos : 0 < radius
  radius_within_chart : radius ≤ Real.pi / (3 * Real.sqrt 2)
  jacobian : SU3ChartCoordinates → ℝ
  jacobian_at_zero_pos : 0 < jacobian 0
  jacobian_pos : ∀ x, x ∈ su3ChartBall radius → 0 < jacobian x
  jacobian_lipschitz_constant : ℝ
  jacobian_lipschitz_nonneg : 0 ≤ jacobian_lipschitz_constant
  jacobian_lipschitz :
    ∀ x, x ∈ su3ChartBall radius →
      |jacobian x - jacobian 0| ≤ jacobian_lipschitz_constant * ‖x‖
  chart_aemeasurable : AEMeasurable su3ExpChart volume
  change_of_variables :
    ∀ f : SU3Matrix → ℝ, Continuous f,
      ∫ x in su3ChartBall radius,
          f (su3ExpChart x) * jacobian x :=
        ∫ U in su3ChartImage radius, f U ∂su3NormalizedHaarMeasure
  background_change_of_variables :
    ∀ B : SU3Matrix, ∀ f : SU3Matrix → ℝ, Continuous f,
      ∫ x in su3ChartBall radius,
          f (su3BackgroundChart B x) * jacobian x =
        ∫ U in (fun U : SU3Matrix => B * U) '' su3ChartImage radius,
          f U ∂su3NormalizedHaarMeasure

/- The source-native chart theorem is the only remaining local analytic input.
   It is named, typed, and consumed below; it is not hidden in a terminal Clay
   theorem or in a conversion between carriers. -/
axiom literalSU3ExpChartHaarTransportSource :
  LiteralSU3ExpChartHaarTransportData

theorem su3_expChart_haar_transport_background
    (D : LiteralSU3ExpChartHaarTransportData) (B : SU3Matrix)
    (f : SU3Matrix → ℝ) (hf : Continuous f) :
    ∫ x in su3ChartBall D.radius,
        f (su3BackgroundChart B x) * D.jacobian x =
      ∫ U in (fun U : SU3Matrix => B * U) '' su3ChartImage D.radius,
        f U ∂su3NormalizedHaarMeasure := by
  exact D.background_change_of_variables B f hf

abbrev BlockChartCoordinates136 := Fin 17 → SU3ChartCoordinates

def su3BlockBackgroundChart
    (B : Fin 17 → SU3Matrix) (A : BlockChartCoordinates136) :
    Fin 17 → SU3Matrix :=
  fun i => su3BackgroundChart (B i) (A i)

def su3BlockChartJacobian
    (D : LiteralSU3ExpChartHaarTransportData)
    (A : BlockChartCoordinates136) : ℝ :=
  ∏ i, D.jacobian (A i)

theorem su3BlockChartJacobian_pos
    (D : LiteralSU3ExpChartHaarTransportData)
    (A : BlockChartCoordinates136)
    (hA : ∀ i, A i ∈ su3ChartBall D.radius) :
    0 < su3BlockChartJacobian D A := by
  apply Finset.prod_pos
  intro i hi
  exact D.jacobian_pos (A i) (hA i)

theorem su3BlockChartJacobian_at_zero :
    su3BlockChartJacobian literalSU3ExpChartHaarTransportSource
      (fun _ => 0) =
      (literalSU3ExpChartHaarTransportSource.jacobian 0) ^ 17 := by
  simp [su3BlockChartJacobian]

structure LiteralSU3BlockExpChartHaarTransport where
  one_link : LiteralSU3ExpChartHaarTransportData
  background : Fin 17 → SU3Matrix
  fluctuation : BlockChartCoordinates136 → Fin 17 → SU3Matrix
  fluctuation_eq :
    fluctuation = su3BlockBackgroundChart background
  product_jacobian : BlockChartCoordinates136 → ℝ
  product_jacobian_eq :
    product_jacobian = su3BlockChartJacobian one_link

noncomputable def literalSU3BlockExpChartHaarTransport :
    LiteralSU3BlockExpChartHaarTransport := by
  refine
    { one_link := literalSU3ExpChartHaarTransportSource
      , background := fun _ => 1
      , fluctuation := su3BlockBackgroundChart (fun _ => 1)
      , fluctuation_eq := rfl
      , product_jacobian := su3BlockChartJacobian literalSU3ExpChartHaarTransportSource
      , product_jacobian_eq := rfl }

theorem literalSU3BlockExpChartHaarTransport_has_136_modes :
    Fintype.card (Fin 17 × Fin 8) = 136 := by
  decide

theorem literalSU3BlockExpChartHaarTransport_positive_at_zero :
    0 < su3BlockChartJacobian literalSU3ExpChartHaarTransportSource
      (fun _ => 0) := by
  rw [su3BlockChartJacobian_at_zero]
  positivity

/-!
## Euclidean Jacobian consumer

The Euclidean Jacobian theorem applies to the eight-dimensional coordinate
model.  It does not by itself identify Euclidean volume with Haar measure on
the `SU3Matrix` manifold.  This lemma records the exact Mathlib consumer, and
the source record below carries only that remaining Haar-coordinate identity.
-/

theorem su3_euclidean_chart_image_change_of_variables
    {r : ℝ} {φ : SU3ChartCoordinates → SU3ChartCoordinates}
    {φ' : SU3ChartCoordinates →
      SU3ChartCoordinates →L[ℝ] SU3ChartCoordinates}
    (hr : 0 < r)
    (hφ' : ∀ x ∈ su3ChartBall r,
      HasFDerivWithinAt φ (φ' x) (su3ChartBall r) x)
    (hφinj : Set.InjOn φ (su3ChartBall r))
    (g : SU3ChartCoordinates → ℝ) :
    ∫ y in φ '' su3ChartBall r, g y ∂volume =
      ∫ x in su3ChartBall r, |(φ' x).det| * g (φ x) ∂volume := by
  have hs : MeasurableSet (su3ChartBall r) := measurableSet_ball
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure SU3ChartCoordinates) hs hφ' hφinj g
  simpa [smul_eq_mul] using h

structure LiteralSU3HaarCoordinateDensitySource where
  radius : ℝ
  radius_pos : 0 < radius
  radius_within_chart : radius ≤ Real.pi / (3 * Real.sqrt 2)
  density : SU3ChartCoordinates → ℝ
  density_pos : ∀ x, x ∈ su3ChartBall radius → 0 < density x
  density_at_zero_pos : 0 < density 0
  density_lipschitz_constant : ℝ
  density_lipschitz_constant_nonneg : 0 ≤ density_lipschitz_constant
  density_lipschitz :
    ∀ x, x ∈ su3ChartBall radius →
      |density x - density 0| ≤ density_lipschitz_constant * ‖x‖
  haar_integral_formula :
    ∀ f : SU3Matrix → ℝ, Continuous f,
      ∫ U in su3ChartImage radius,
          f U ∂su3NormalizedHaarMeasure =
        ∫ x in su3ChartBall radius,
          f (su3ExpChart x) * density x ∂volume

axiom literalSU3HaarCoordinateDensitySource :
  LiteralSU3HaarCoordinateDensitySource

end YangMills
end RequestProject
