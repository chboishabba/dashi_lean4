import Synthesis.NavierStokesOriginalPressureBilinearSeriesDifferenceExact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Finite original pressure triad sums commute with physical time
integration, with the original three-component complex phases.
This pays the finite-stage integral identity used before any infinite
sum/integral exchange. No infinite-series convergence is inferred. -/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open Set MeasureTheory
open scoped BigOperators
noncomputable section

def originalFinitePressure (S : Finset Lattice) (k : Lattice)
    (U : Lattice → CVec3) : ℂ :=
  ∑ p ∈ S, pressureCell (embedMode k) (U p) (U (k-p))

theorem original_finite_pressure_difference
    (S : Finset Lattice) (k : Lattice)
    (U V : Lattice → CVec3) :
    originalFinitePressure S k U-originalFinitePressure S k V =
      ∑ p ∈ S,
        (pressureCell (embedMode k) (U p-V p) (U (k-p)) +
          pressureCell (embedMode k) (V p) (U (k-p)-V (k-p))) := by
  unfold originalFinitePressure
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  exact pressureCell_bilinear_difference _ _ _ _ _

theorem original_finite_pressure_time_exchange (T : ℝ)
    (hT : 0 ≤ T) (S : Finset Lattice) (k : Lattice)
    (U : Lattice → ℝ → CVec3)
    (hc : ∀ p, ContinuousOn (U p) (Icc (0:ℝ) T)) :
    (∫ t in 0..T, originalFinitePressure S k (fun p => U p t)) =
      ∑ p ∈ S,
        (∫ t in 0..T,
          pressureCell (embedMode k) (U p t) (U (k-p) t)) := by
  have hi (p : Lattice) :
      IntervalIntegrable
        (fun t => pressureCell (embedMode k) (U p t) (U (k-p) t))
        volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    unfold pressureCell outputDot massSq
    simp only [Fin.sum_univ_three]
    fun_prop
  unfold originalFinitePressure
  exact intervalIntegral.integral_finset_sum (fun p _ => hi p)

end
end DASHI.NavierStokes.PhysicalMixed
