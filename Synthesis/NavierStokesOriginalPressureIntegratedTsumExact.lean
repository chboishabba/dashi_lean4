import Synthesis.NavierStokesOriginalPressureEnergyEnvelopeExact
import Synthesis.NavierStokesIntegratedConvolutionLimitExact
import Synthesis.NavierStokesOriginalFinitePressureTimeExchangeExact

/-! Same-carrier physical-time exchange of the original longitudinal
pressure Fourier coefficient and the infinite pair-convolution.
The finite-subset energy budget pays every integrable norm. No assumed
uniform pressure regularity or new pressure unknown. -/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open DASHI.NavierStokes.RealContinuation
open Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem original_pressureCell_continuousOn (k : Lattice)
    (u v : ℝ → CVec3) (T : ℝ)
    (hu : ContinuousOn u (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (fun t => pressureCell (embedMode k) (u t) (v t)) (Icc 0 T) := by
  unfold pressureCell outputDot massSq
  simp only [Fin.sum_univ_three]
  fun_prop

theorem original_integrated_pressure_abs_summable
    (T B : ℝ) (hT : 0 ≤ T)
    (U : Lattice → ℝ → CVec3)
    (hc : ∀ k, ContinuousOn (U k) (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p t) ≤ B)
    (k : Lattice) :
    Summable (fun p : Lattice =>
      ∫ t in 0..T,
        ‖pressureCell (embedMode k) (U p t) (U (k-p) t)‖) := by
  classical
  have hi (p : Lattice) :
      IntervalIntegrable
        (fun t => ‖pressureCell (embedMode k) (U p t) (U (k-p) t)‖)
        volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact (original_pressureCell_continuousOn k _ _ T (hc p) (hc (k-p))).norm
  have hbound (S : Finset Lattice) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∑ p ∈ S,
        ‖pressureCell (embedMode k) (U p t) (U (k-p) t)‖) ≤ B := by
    have he := original_energy_product_summable
      k (fun p => U p t) B (hE t ht)
    calc
      _ ≤ ∑ p ∈ S,
          amplitude (U p t) * amplitude (U (k-p) t) :=
        Finset.sum_le_sum (fun p _ =>
          original_pressure_cell_amplitude_bound _ _ _)
      _ ≤ ∑' p : Lattice,
          amplitude (U p t) * amplitude (U (k-p) t) :=
        he.1.sum_le_tsum S (fun p _ =>
          mul_nonneg (amplitude_nonnegative _) (amplitude_nonnegative _))
      _ ≤ B := he.2
  have hf (S : Finset Lattice) :
      IntervalIntegrable (fun t =>
        ∑ p ∈ S,
          ‖pressureCell (embedMode k) (U p t) (U (k-p) t)‖)
        volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    apply continuousOn_finset_sum
    intro p _
    exact (original_pressureCell_continuousOn k _ _ T (hc p) (hc (k-p))).norm
  have hs (S : Finset Lattice) :
      (∑ p ∈ S, ∫ t in 0..T,
        ‖pressureCell (embedMode k) (U p t) (U (k-p) t)‖) ≤ B*T := by
    rw [← intervalIntegral.integral_finset_sum (fun p _ => hi p)]
    have h := intervalIntegral.integral_mono_on hT (hf S)
      intervalIntegrable_const (hbound S)
    simpa [mul_comm] using h
  exact summable_of_sum_le
    (fun p => intervalIntegral.integral_nonneg_of_forall
      hT (fun t => norm_nonneg _)) hs

theorem original_pressure_time_tsum_exchange
    (T B : ℝ) (hT : 0 ≤ T)
    (U : Lattice → ℝ → CVec3)
    (hc : ∀ k, ContinuousOn (U k) (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p t) ≤ B)
    (k : Lattice) :
    (∫ t in 0..T, originalPressureSeries k (fun p => U p t)) =
      ∑' p : Lattice,
        ∫ t in 0..T,
          pressureCell (embedMode k) (U p t) (U (k-p) t) := by
  have hi (p : Lattice) :
      IntervalIntegrable
        (fun t => pressureCell (embedMode k) (U p t) (U (k-p) t))
        volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact original_pressureCell_continuousOn k _ _ T (hc p) (hc (k-p))
  simp only [intervalIntegral.integral_of_le hT, originalPressureSeries]
  symm
  apply MeasureTheory.integral_tsum_of_summable_integral_norm
  · exact fun p => (hi p).1
  · simpa only [intervalIntegral.integral_of_le hT] using
      original_integrated_pressure_abs_summable T B hT U hc hE k

end
end DASHI.NavierStokes.PhysicalMixed
