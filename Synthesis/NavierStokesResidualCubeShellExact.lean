import Synthesis.NavierStokes369CayleyRateMomentExact

/-!
Physical signed Waleffe transfer and Fourier-mask face defects, followed by
the additive residual coherence of a three-axis linear operator cube.
Classical algebra; DASHI application to the actual R93/R102/R135 and
R136 source. No assumption that nonlinear evolution commutes with cutoffs.
No continuum or kernel acceptance claimed.
-/
namespace DASHI.NavierStokes.ResidualCube

/-- Two adjacent-swap paths from ABC to CBA carry the same total
transported residual; the individual commutators need not vanish. -/
theorem three_axis_residual_coherence {R : Type*} [Ring R] (a b c : R) :
    c*(b*a-a*b)+(c*a-a*c)*b+a*(c*b-b*c) =
      (c*b-b*c)*a+b*(c*a-a*c)+(b*a-a*b)*c := by
  noncomm_ring

theorem three_axis_residual_endpoint {R : Type*} [Ring R] (a b c : R) :
    c*(b*a-a*b)+(c*a-a*c)*b+a*(c*b-b*c) = c*b*a-a*b*c := by
  noncomm_ring

/-- A Fourier mask must be applied to the reopened physical output
and both actual inputs. This is the coefficient of the bilinear
nonlinear projection defect, not a claim of factorization. -/
theorem fourier_mask_cell_residual {R : Type*} [CommRing R]
    (wk wp wq cell : R) :
    wk*cell-(wp*wq)*cell = (wk-wp*wq)*cell := by ring

/-- Actual R93 three-leg signed transfer. The constant weight helicity
term is exactly zero, so the localized cutoff derivative is a
difference-of-weights commutator, not a sign of the helicity itself. -/
theorem localized_waleffe_face (lk lp lq A ck cp cq c : ℝ) :
    ck*lk*((lq-lp)*A)+cp*lp*((lk-lq)*A)+cq*lq*((lp-lk)*A) =
      (ck-c)*lk*((lq-lp)*A)+(cp-c)*lp*((lk-lq)*A)+
        (cq-c)*lq*((lp-lk)*A) := by ring

/-- The physical low-minority radius coefficient is small from the
triangle difference, before any shell enumeration. The geometric
amplitude bound remains a distinct actual source fact. -/
theorem low_minority_radius_gain (l p q A : ℝ)
    (hl : 0 ≤ l) (hd : |q-p| ≤ l) :
    |2*l*(q-p)*A| ≤ 2*l*l*|A| := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*l)) (abs_nonneg A)

/-- A finite shell allocation uses the smaller of the two energy
amplitudes, while retaining the sum of the actual dissipations. -/
theorem local_mixed_shell_budget (e f d g m : ℝ)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hm : min e f ≤ m) :
    min (e*g) (f*d) ≤ m*(d+g) := by
  by_cases h : e ≤ f
  · have hem : e ≤ m := by simpa [min_eq_left h] using hm
    calc
      min (e*g) (f*d) ≤ e*g := min_le_left _ _
      _ ≤ m*g := mul_le_mul_of_nonneg_right hem hg
      _ ≤ m*(d+g) := by
        have hm0 := le_trans he hem
        nlinarith [mul_nonneg hm0 hd]
  · have hfe : f ≤ e := le_of_lt (lt_of_not_ge h)
    have hfm : f ≤ m := by simpa [min_eq_right hfe] using hm
    calc
      min (e*g) (f*d) ≤ f*d := min_le_right _ _
      _ ≤ m*d := mul_le_mul_of_nonneg_right hfm hd
      _ ≤ m*(d+g) := by
        have hm0 := le_trans hf hfm
        nlinarith [mul_nonneg hm0 hg]

#print axioms three_axis_residual_coherence
#print axioms localized_waleffe_face
#print axioms local_mixed_shell_budget

end DASHI.NavierStokes.ResidualCube
