import Synthesis.NavierStokesOriginalJointModalPressureWitnessExact
import Synthesis.NavierStokesPressureSummableFromRawProjectedExact

/-! Original pressure coefficient and unprojected momentum splitting on
the same modal energy carrier. No independent pressure premise. -/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open scoped BigOperators
noncomputable section

def originalPressureSeries (k : Lattice) (U : Lattice → CVec3) : ℂ :=
  ∑' p : Lattice, pressureCell (embedMode k) (U p) (U (k-p))

theorem original_pressure_series_summable_nonzero
    (k : Lattice) (hk : k ≠ 0) (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice, ∑ p ∈ S, phaseMass (U p) ≤ B) :
    Summable (fun p : Lattice => pressureCell (embedMode k) (U p) (U (k-p))) := by
  have hcoord : ∃ i : Fin 3, (embedMode k i : ℂ) ≠ 0 := by
    by_contra! h
    have hz : embedMode k = 0 := by
      funext i
      exact_mod_cast h i
    have hm := mode_mass_pos k hk
    rw [hz] at hm
    simp [massSq] at hm
  obtain ⟨i, hi⟩ := hcoord
  apply pressure_summable_from_raw_projected (embedMode k) i hi U (fun p => U (k-p))
  · exact ((original_raw_convection_summable k U B hE i).of_norm).neg
  · exact (modeForceSeries_summable k hk U B hE i).1.of_norm

theorem original_modal_raw_pressure_split
    (k : Lattice) (hk : k ≠ 0) (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice, ∑ p ∈ S, phaseMass (U p) ≤ B)
    (i : Fin 3) :
    modeForceSeries k U i =
      (∑' p : Lattice, -rawConvection (embedMode k) (U p) (U (k-p)) i) -
        Complex.I * (embedMode k i : ℂ) * originalPressureSeries k U := by
  exact pressure_series_split (embedMode k) U (fun p => U (k-p)) i
    ((original_raw_convection_summable k U B hE i).of_norm.neg)
    (original_pressure_series_summable_nonzero k hk U B hE)

end
end DASHI.NavierStokes.PhysicalMixed
