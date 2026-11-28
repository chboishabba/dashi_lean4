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

/-- The original zero-output pressure cells vanish, hence the
canonical pressure series has zero mean without a new gauge variable. -/
theorem original_pressure_zero_mode (U : Lattice → CVec3) :
    originalPressureSeries 0 U = 0 := by
  unfold originalPressureSeries
  have hz : embedMode (0 : Lattice) = 0 := by
    ext i
    simp [embedMode]
  have he : (fun p : Lattice => pressureCell (embedMode 0) (U p) (U (0-p))) =
      (fun _ : Lattice => (0 : ℂ)) := by
    funext p
    exact pressureCell_zero _ _ _ hz
  rw [he]
  simp

theorem original_pressure_series_summable_all
    (k : Lattice) (U : Lattice → CVec3) (B : ℝ)
    (hE : ∀ S : Finset Lattice, ∑ p ∈ S, phaseMass (U p) ≤ B) :
    Summable (fun p : Lattice => pressureCell (embedMode k) (U p) (U (k-p))) := by
  by_cases hk : k = 0
  · subst k
    have hz : embedMode (0 : Lattice) = 0 := by
      ext i
      simp [embedMode]
    rw [hz]
    exact pressure_summable_zero_output U (fun p => U (0-p))
  · exact original_pressure_series_summable_nonzero k hk U B hE

/-- One actual pressure carrier, for every mode, on the same original
energy-bounded time-dependent velocity. Zero mode is canonical. -/
theorem original_modal_pressure_all_modes
    (B T : ℝ) (V : Lattice → ℝ → CVec3)
    (hE : ∀ t ∈ Set.Icc (0:ℝ) T, ∀ S : Finset Lattice,
      ∑ p ∈ S, phaseMass (V p t) ≤ B) :
    ∃ P : Lattice → ℝ → ℂ,
      (∀ k t, P k t = originalPressureSeries k (fun p => V p t)) ∧
      (∀ t, P 0 t = 0) ∧
      (∀ t ∈ Set.Icc (0:ℝ) T, ∀ k : Lattice,
        Summable (fun p : Lattice =>
          pressureCell (embedMode k) (V p t) (V (k-p) t))) ∧
      (∀ t ∈ Set.Icc (0:ℝ) T, ∀ k : Lattice, k ≠ 0 → ∀ i : Fin 3,
        modeForceSeries k (fun p => V p t) i =
          (∑' p : Lattice, -rawConvection (embedMode k) (V p t) (V (k-p) t) i) -
          Complex.I * (embedMode k i : ℂ) * P k t) := by
  refine ⟨fun k t => originalPressureSeries k (fun p => V p t),
    fun _ _ => rfl, fun t => original_pressure_zero_mode _, ?_, ?_⟩
  · intro t ht k
    exact original_pressure_series_summable_all k _ B (hE t ht)
  · intro t ht k hk i
    exact original_modal_raw_pressure_split k hk _ B (hE t ht) i

end
end DASHI.NavierStokes.PhysicalMixed
