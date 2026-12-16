import Synthesis.NavierStokesOriginalPressureWeightedDifferenceExact
import Synthesis.NavierStokesOriginalEnergyProductSummabilityExact
import Synthesis.NavierStokesOriginalModalRawPressureSplitExact

/-! Uniform fixed-output ORIGINAL pressure magnitude bound, including
the zero mode. The constant is the actual finite-subset velocity
energy B; no separate pressure budget is assumed. The translational
involution p ↦ k-p is already paid by original_energy_product_summable.
-/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

theorem original_pressure_energy_envelope (k : Lattice)
    (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (U p) ≤ B) :
    Summable (fun p : Lattice =>
      ‖pressureCell (embedMode k) (U p) (U (k-p))‖) ∧
    ‖originalPressureSeries k U‖ ≤ B := by
  classical
  obtain ⟨he, hB⟩ := original_energy_product_summable k U B hE
  have hfin (S : Finset Lattice) :
      (∑ p ∈ S, ‖pressureCell (embedMode k) (U p) (U (k-p))‖) ≤ B := by
    calc
      _ ≤ ∑ p ∈ S, amplitude (U p) * amplitude (U (k-p)) :=
        Finset.sum_le_sum (fun p _ =>
          original_pressure_cell_amplitude_bound _ _ _)
      _ ≤ ∑' p : Lattice, amplitude (U p) * amplitude (U (k-p)) :=
        he.sum_le_tsum S (fun p _ =>
          mul_nonneg (amplitude_nonnegative _) (amplitude_nonnegative _))
      _ ≤ B := hB
  have hn := summable_of_sum_le
    (fun p : Lattice =>
      norm_nonneg (pressureCell (embedMode k) (U p) (U (k-p)))) hfin
  refine ⟨hn, ?_⟩
  unfold originalPressureSeries
  exact (norm_tsum_le_tsum_norm hn).trans
    (Real.tsum_le_of_sum_le (fun p =>
      norm_nonneg (pressureCell (embedMode k) (U p) (U (k-p)))) hfin)

end
end DASHI.NavierStokes.PhysicalMixed
