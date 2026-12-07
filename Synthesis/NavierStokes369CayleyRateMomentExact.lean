import Synthesis.NavierStokes369PhaseMeasureWeldExact

/-! Original positive physical Cauchy pair-rate kernel from R389/R538/R596.
Classical Cayley transform and finite geometric-series identity; DASHI
application to signed coherent rate moments. No new PDE carrier.
No continuum estimate, sign promotion or native acceptance claimed. -/
namespace DASHI.NavierStokes.EuclideanMidpoint

open scoped BigOperators

def rateCayley (a r : ℝ) : ℝ := (r-a)/(r+a)

theorem rate_geometric_telescoping (x : ℝ) (n : ℕ) :
    (1-x) * (∑ j ∈ Finset.range n, x^j) = 1-x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- The original pair denominator, not an approximation to the rate. -/
theorem rate_cayley_factor (a r s : ℝ) (ha : 0 < a)
    (hr : 0 < r) (hs : 0 < s) :
    (2*a / ((r+a)*(s+a))) * (r+s) =
      1 - rateCayley a r * rateCayley a s := by
  unfold rateCayley
  field_simp [ne_of_gt (add_pos hr ha), ne_of_gt (add_pos hs ha)]
  <;> ring

/-- Exact finite expansion with signed remainder, at every positive
physical rate. Products of the j-th scalar features give the terms. -/
theorem rate_cayley_finite (a r s : ℝ) (n : ℕ) (ha : 0 < a)
    (hr : 0 < r) (hs : 0 < s) :
    1/(r+s) =
      (2*a / ((r+a)*(s+a))) *
        (∑ j ∈ Finset.range n, (rateCayley a r * rateCayley a s)^j) +
      (rateCayley a r * rateCayley a s)^n/(r+s) := by
  let x := rateCayley a r * rateCayley a s
  let c := 2*a / ((r+a)*(s+a))
  have hsum : r+s ≠ 0 := ne_of_gt (add_pos hr hs)
  have hc : c*(r+s) = 1-x := rate_cayley_factor a r s ha hr hs
  change 1/(r+s) = c*(∑ j ∈ Finset.range n, x^j)+x^n/(r+s)
  apply (div_eq_iff hsum).2
  calc
    (1 : ℝ) = (1-x)*(∑ j ∈ Finset.range n, x^j)+x^n := by
      rw [rate_geometric_telescoping]
      ring
    _ = (c*(∑ j ∈ Finset.range n, x^j)+x^n/(r+s))*(r+s) := by
      rw [← hc]
      field_simp [hsum]
      <;> ring

/-- A factor-three positive rate band has a contraction of at most 1/2. -/
theorem rate_cayley_abs_le_half (a r : ℝ) (ha : 0 < a)
    (hlo : a/3 ≤ r) (hhi : r ≤ 3*a) :
    |rateCayley a r| ≤ (1/2 : ℝ) := by
  have hr : 0 < r+a := by linarith
  unfold rateCayley
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hr).2
    linarith
  · apply (div_le_iff₀ hr).2
    linarith

theorem rate_cayley_pair_abs_le_quarter (a r s : ℝ) (ha : 0 < a)
    (hr : a/3 ≤ r) (hr' : r ≤ 3*a)
    (hs : a/3 ≤ s) (hs' : s ≤ 3*a) :
    |rateCayley a r * rateCayley a s| ≤ (1/4 : ℝ) := by
  rw [abs_mul]
  have h := mul_le_mul (rate_cayley_abs_le_half a r ha hr hr')
    (rate_cayley_abs_le_half a s ha hs hs')
    (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
  norm_num at h
  exact h

/-- The exact Cauchy kernel remainder is geometrically bounded.
The rate band is an actual hypothesis, not an assertion about all outputs. -/
theorem rate_cayley_remainder_bound (a r s : ℝ) (n : ℕ) (ha : 0 < a)
    (hr : a/3 ≤ r) (hr' : r ≤ 3*a)
    (hs : a/3 ≤ s) (hs' : s ≤ 3*a) :
    |1/(r+s) - (2*a / ((r+a)*(s+a))) *
      (∑ j ∈ Finset.range n, (rateCayley a r * rateCayley a s)^j)| ≤
      (1/4 : ℝ)^n/(r+s) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have h := rate_cayley_finite a r s n ha hr0 hs0
  have he : 1/(r+s) - (2*a / ((r+a)*(s+a))) *
      (∑ j ∈ Finset.range n, (rateCayley a r * rateCayley a s)^j) =
      (rateCayley a r * rateCayley a s)^n/(r+s) := by linarith only [h]
  rw [he, abs_div, abs_pow, abs_of_pos (add_pos hr0 hs0)]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (rate_cayley_pair_abs_le_quarter
      a r s ha hr hr' hs hs') n) (le_of_lt (add_pos hr0 hs0))

#print axioms rate_cayley_finite
#print axioms rate_cayley_remainder_bound

end DASHI.NavierStokes.EuclideanMidpoint
