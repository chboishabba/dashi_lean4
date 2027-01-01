import YangMills.LiteralSU3CollarConditionalCancellation

/-!
# Quantitative normalized collar conditional bound

This module consumes the exact normalized Wilson conditional expectation already
constructed on the collar carrier. The estimate is the elementary but
source-native positivity estimate: a bounded observable remains bounded after
normalization by the positive Wilson partition function. It is uniform in the
external fields and in the lattice volume wherever the existing collar object
is defined.

This is not the Gaussian comparison, a Peierls contour estimate, or a
multiscale RG statement. Those require additional quantitative input and are
kept outside this theorem.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

/-- A normalized positive Wilson conditional expectation is an L-infinity contraction.

The numerator and Wilson weight are the exact objects in
su3CollarInternalConditionalExpectation. Integrability is stated explicitly
so this theorem applies without changing the existing measurable carrier. -/
theorem su3_collar_internal_conditional_abs_le
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (M : ℝ) (hF_bnd : ∀ u_in, |F u_in| ≤ M)
    (hW_int :
      Integrable
        (fun u_in =>
          Real.exp (-(su3CollarInAction L x₀ R
            (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)))
        (su3CollarInternalHaar L x₀ R))
    (hNum_int :
      Integrable
        (fun u_in =>
          F u_in * Real.exp (-(su3CollarInAction L x₀ R
            (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)))
        (su3CollarInternalHaar L x₀ R)) :
    |su3CollarInternalConditionalExpectation L x₀ R β u_col F| ≤ M := by
  let μ : Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
    su3CollarInternalHaar L x₀ R
  let w : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ :=
    fun u_in =>
      Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
  let Z : ℝ := ∫ u_in, w u_in ∂μ
  let N : ℝ := ∫ u_in, F u_in * w u_in ∂μ
  have hZ : 0 < Z := by
    dsimp [Z, μ, w]
    exact su3_collar_internal_partition_pos L x₀ R β hβ u_col
  have hW0 : Integrable w μ := by
    simpa [w, μ] using hW_int
  have hN0 : Integrable (fun u_in => F u_in * w u_in) μ := by
    simpa [w, μ] using hNum_int
  have hM : 0 ≤ M := by
    let u₀ : SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix := default
    exact le_trans (abs_nonneg (F u₀)) (hF_bnd u₀)
  have hlow_pt : ∀ u_in, (-M) * w u_in ≤ F u_in * w u_in := by
    intro u_in
    have hf : -M ≤ F u_in := (abs_le.mp (hF_bnd u_in)).1
    exact mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
  have hupp_pt : ∀ u_in, F u_in * w u_in ≤ M * w u_in := by
    intro u_in
    have hf : F u_in ≤ M := (abs_le.mp (hF_bnd u_in)).2
    exact mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
  have hlow :
      (-M) * Z ≤ N := by
    calc
      (-M) * Z = ∫ u_in, (-M) * w u_in ∂μ := by
        rw [integral_const_mul]
      _ ≤ ∫ u_in, F u_in * w u_in ∂μ :=
        integral_mono (hW0.const_mul (-M)) hN0 hlow_pt
  have hupp :
      N ≤ M * Z := by
    calc
      N = ∫ u_in, F u_in * w u_in ∂μ := rfl
      _ ≤ ∫ u_in, M * w u_in ∂μ :=
        integral_mono hN0 (hW0.const_mul M) hupp_pt
      _ = M * Z := by
        rw [integral_const_mul]
  have hlow_q : -M ≤ N / Z := (le_div_iff₀ hZ).2 hlow
  have hupp_q : N / Z ≤ M := (div_le_iff₀ hZ).2 hupp
  have habs : |N / Z| ≤ M := (abs_le).2 ⟨hlow_q, hupp_q⟩
  simpa [su3CollarInternalConditionalExpectation, N, Z, w, μ] using habs


/-- The same bound before exterior cancellation, for the exact full conditional object. -/
theorem su3_collar_full_conditional_abs_le
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ)
    (M : ℝ) (hF_bnd : ∀ u_in, |F u_in| ≤ M)
    (hW_int :
      Integrable
        (fun u_in =>
          Real.exp (-(su3CollarInAction L x₀ R
            (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)))
        (su3CollarInternalHaar L x₀ R))
    (hNum_int :
      Integrable
        (fun u_in =>
          F u_in * Real.exp (-(su3CollarInAction L x₀ R
            (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)))
        (su3CollarInternalHaar L x₀ R)) :
    |su3CollarFullConditionalExpectation L x₀ R β u_col u_ext F| ≤ M := by
  rw [su3_collar_conditional_expectation_cancel_exterior
    L x₀ R β u_col u_ext F]
  exact su3_collar_internal_conditional_abs_le
    L x₀ R β hβ u_col F M hF_bnd hW_int hNum_int

end RequestProject.YangMills
