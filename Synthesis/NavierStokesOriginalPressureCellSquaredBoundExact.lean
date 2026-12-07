import Synthesis.NavierStokesOriginalPressureBilinearSeriesDifferenceExact

/-! Exact quadratic bound for the original longitudinal pressure cell.
This is a pointwise carrier theorem, independent of time, cutoffs,
and any strong-limit estimate. Complex phase is preserved via normSq. -/
namespace DASHI.NavierStokes.EuclideanMidpoint
noncomputable section

theorem original_pressure_cell_squared_bound (k : Vec3) (u v : CVec3) :
    Complex.normSq (pressureCell k u v) ≤ phaseMass u * phaseMass v := by
  by_cases hk : massSq k = 0
  · have hk0 : k = 0 := by
      funext i
      have h := massSq_nonnegative k
      simp only [massSq, Fin.sum_univ_three] at hk
      have hi : k i ^ 2 = 0 := by
        fin_cases i <;> nlinarith [sq_nonneg (k 0),sq_nonneg (k 1),sq_nonneg (k 2)]
      exact sq_eq_zero_iff.mp hi
    rw [pressureCell_zero k u v hk0]
    simp [mul_nonneg (phaseMass_nonneg u) (phaseMass_nonneg v)]
  · have hm : 0 < massSq k := lt_of_le_of_ne (massSq_nonnegative k) (Ne.symm hk)
    have hu : phaseDotSq k u ≤ massSq k * phaseMass u := phaseDotSq_le k u
    have hv : phaseDotSq k v ≤ massSq k * phaseMass v := phaseDotSq_le k v
    have hnv : 0 ≤ phaseDotSq k v := by
      rw [phaseDotSq_eq_complex_normSq]
      exact Complex.normSq_nonneg _
    have hmu : 0 ≤ massSq k * phaseMass u :=
      mul_nonneg hm.le (phaseMass_nonneg u)
    have hprod :
        phaseDotSq k u * phaseDotSq k v ≤
          (massSq k)^2 * (phaseMass u * phaseMass v) := by
      calc
        _ ≤ (massSq k * phaseMass u) * phaseDotSq k v :=
          mul_le_mul_of_nonneg_right hu hnv
        _ ≤ (massSq k * phaseMass u) * (massSq k * phaseMass v) :=
          mul_le_mul_of_nonneg_left hv hmu
        _ = _ := by ring
    have he :
        Complex.normSq (pressureCell k u v) =
          (phaseDotSq k u * phaseDotSq k v) / (massSq k)^2 := by
      simp [pressureCell, Complex.normSq_div, Complex.normSq_mul,
        Complex.normSq_neg, Complex.normSq_ofReal,
        phaseDotSq_eq_complex_normSq, outputDot]
    rw [he]
    apply (div_le_iff₀ (sq_pos_of_pos hm)).2
    nlinarith only [hprod]

end
end DASHI.NavierStokes.EuclideanMidpoint
