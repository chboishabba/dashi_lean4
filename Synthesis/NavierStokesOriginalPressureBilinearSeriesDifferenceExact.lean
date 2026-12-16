import Synthesis.NavierStokesOriginalModalRawPressureSplitExact
import Synthesis.NavierStokesPressureCellBilinearDifferenceExact

/-! Original pressure stability identity. The SAME convolution
coefficients are used on both velocities and the two genuine mixed
terms. Absolute summability is discharged via the already proven
all-mode energy envelope; no new pressure unknown or convergence
assumption is inserted. This is the exact algebraic input to an
integrated strong-limit estimate, not itself that estimate. -/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

theorem original_pressure_series_difference_exact
    (k : Lattice) (U V : Lattice → CVec3) (B : ℝ)
    (hU : ∀ S : Finset Lattice, ∑ p ∈ S, phaseMass (U p) ≤ B)
    (hV : ∀ S : Finset Lattice, ∑ p ∈ S, phaseMass (V p) ≤ B) :
    originalPressureSeries k U - originalPressureSeries k V =
      ∑' p : Lattice,
        (pressureCell (embedMode k) (U p - V p) (U (k-p)) +
         pressureCell (embedMode k) (V p) (U (k-p) - V (k-p))) := by
  let A := fun p : Lattice =>
    pressureCell (embedMode k) (U p) (U (k-p))
  let C := fun p : Lattice =>
    pressureCell (embedMode k) (V p) (V (k-p))
  have hA : Summable A := original_pressure_series_summable_all k U B hU
  have hC : Summable C := original_pressure_series_summable_all k V B hV
  change (∑' p, A p) - (∑' p, C p) = _
  rw [← hA.tsum_sub hC]
  congr 1
  funext p
  exact pressureCell_bilinear_difference _ _ _ _ _

theorem original_pressure_series_difference_zero_mode
    (U V : Lattice → CVec3) :
    originalPressureSeries 0 U - originalPressureSeries 0 V = 0 := by
  rw [original_pressure_zero_mode, original_pressure_zero_mode]
  ring

end
end DASHI.NavierStokes.PhysicalMixed
