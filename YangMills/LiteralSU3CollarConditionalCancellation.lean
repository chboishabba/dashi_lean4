import YangMills.LiteralSU3CollarGaussianConditional

/-!
# Literal SU(3) collar conditional normalization

## Source Attribution

The finite Wilson factorization follows the literal Wilson action and
maximal-tree decomposition used by Wilson (DOI `10.1103/PhysRevD.10.2445`)
and Osterwalder--Seiler (DOI `10.1016/0003-4916(78)90039-8`).  The declarations
below are a DASHI formal reconstruction on the already verified finite
`SU3Matrix` carrier; they do not assert a continuum or renormalization-group
estimate.

The shared object is the normalized conditional expectation of a bounded
internal tree-gauge observable at fixed collar and exterior non-tree fields.
The exact action split makes the exterior factor cancel from numerator and
denominator.
-/

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

noncomputable def su3CollarInternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

noncomputable def su3CollarBoundaryHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

noncomputable def su3CollarExternalHaar
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) :
    Measure (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) :=
  Measure.pi fun _ => (compactGroupNativeHaar SU3Matrix : Measure SU3Matrix)

def su3CollarFullConditionalExpectation
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) : ℝ :=
  (∫ u_in, F u_in *
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R)) /
    (∫ u_in,
      Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))
      ∂(su3CollarInternalHaar L x₀ R))

def su3CollarInternalPartition
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) : ℝ :=
  ∫ u_in,
    Real.exp (-(su3CollarInAction L x₀ R
      (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
    ∂(su3CollarInternalHaar L x₀ R)

def su3CollarInternalConditionalExpectation
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) : ℝ :=
  (∫ u_in, F u_in *
      Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))
      ∂(su3CollarInternalHaar L x₀ R)) /
    su3CollarInternalPartition L x₀ R β u_col

theorem su3_collar_conditional_expectation_cancel_exterior
    (L : ℕ) [NeZero L] (x₀ : FourDimensionalTorusSite L) (R : ℕ) (β : ℝ)
    (u_col : SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix)
    (u_ext : SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix)
    (F : (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) → ℝ) :
    su3CollarFullConditionalExpectation L x₀ R β u_col u_ext F =
      su3CollarInternalConditionalExpectation L x₀ R β u_col F := by
  unfold su3CollarFullConditionalExpectation
    su3CollarInternalConditionalExpectation su3CollarInternalPartition
  let c : ℝ := Real.exp (-(su3CollarRestAction L x₀ R
    (su3CollarInsertOnes x₀ R (fun _ => 1) u_col u_ext) β))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hnum :
      (fun u_in => F u_in * Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) =
      (fun u_in => (F u_in * Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β))) * c) := by
    funext u_in
    rw [su3_collar_action_split L x₀ R, neg_add, Real.exp_add,
      su3_collar_inAction_indep_ext L x₀ R u_in u_col u_ext (fun _ => 1) β,
      su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
    ring
  have hden :
      (fun u_in => Real.exp (-(fourDimensionalClassAction L su3ClassCost
        (su3CollarInsertOnes x₀ R u_in u_col u_ext) β))) =
      (fun u_in => Real.exp (-(su3CollarInAction L x₀ R
        (su3CollarInsertOnes x₀ R u_in u_col (fun _ => 1)) β)) * c) := by
    funext u_in
    rw [su3_collar_action_split L x₀ R, neg_add, Real.exp_add,
      su3_collar_inAction_indep_ext L x₀ R u_in u_col u_ext (fun _ => 1) β,
      su3_collar_restAction_indep_in L x₀ R u_in (fun _ => 1) u_col u_ext β]
  rw [hnum, hden, integral_mul_const, integral_mul_const,
    mul_div_mul_right _ _ hc_ne]

end RequestProject.YangMills
