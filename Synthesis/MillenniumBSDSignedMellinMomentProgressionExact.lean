import Mathlib

/-!
# Signed Mellin moment progression on the actual two-crossing chart

The selected 234446.a1 source has positive/negative/positive density and
vanishing zeroth moment. This file proves the *unbounded degree* algebraic
factorization used to compare consecutive Mellin moments. It neither
assumes nor proves the missing second complex derivative vanishes.
-/

namespace DASHI.BSD.SignedCrossing

/-- Complete homogeneous polynomial of degree n in the two crossing addresses. -/
def h (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a * h a b n + b^(n+1)

theorem h_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ h a b n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    exact add_nonneg (mul_nonneg ha ih) (pow_nonneg hb _)

theorem h_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < h a b n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    exact add_pos (mul_pos ha ih) (pow_pos hb _)

theorem h_recurrence (a b : ℝ) (n : ℕ) :
    h a b (n+2) = (a+b)*h a b (n+1) - a*b*h a b n := by
  calc
    h a b (n+2) = a*h a b (n+1) + b^(n+2) := rfl
    _ = a*h a b (n+1) + b*(h a b (n+1)-a*h a b n) := by
      rw [show h a b (n+1)-a*h a b n = b^(n+1) by
        rw [show h a b (n+1) = a*h a b n+b^(n+1) from rfl]
        ring]
      rw [show b^(n+2) = b^(n+1)*b by rw [pow_succ]]
      ring
    _ = _ := by ring

/-- Quotient by the original two-crossing polynomial; no division at either
crossing and all coefficients retain their signs. Index n corresponds to j=n+1. -/
def quotient (a b x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a*b*quotient a b x n + h a b (n+1)*x^(n+1)

theorem quotient_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (n : ℕ) : 0 < quotient a b x n := by
  induction n with
  | zero => simp [quotient]
  | succ n ih =>
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos ha hb) ih)
      (mul_nonneg (h_nonneg ha.le hb.le _) (pow_nonneg hx _))

def signedPolynomial (a b x : ℝ) (n : ℕ) : ℝ :=
  h a b n * x^(n+2) - h a b (n+1) * x^(n+1) + (a*b)^(n+1)

theorem signedPolynomial_factor (a b x : ℝ) (n : ℕ) :
    signedPolynomial a b x n = (x-a)*(x-b)*quotient a b x n := by
  induction n with
  | zero => simp [signedPolynomial, h, quotient]; ring
  | succ n ih =>
    have hr : signedPolynomial a b x (n+1) =
        a*b*signedPolynomial a b x n +
          (x-a)*(x-b)*h a b (n+1)*x^(n+1) := by
      unfold signedPolynomial
      rw [h_recurrence]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, pow_succ]
      ring
    rw [hr, ih]
    change _ = (x-a)*(x-b)*(a*b*quotient a b x n + h a b (n+1)*x^(n+1))
    ring

/-- Every degree has the original pointwise signed geometry, including zero
density at crossing points. -/
theorem density_times_signedPolynomial_nonneg
    {a b x f : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hs : 0 ≤ f*(x-a)*(x-b)) (n : ℕ) :
    0 ≤ f*signedPolynomial a b x n := by
  rw [signedPolynomial_factor]
  calc
    0 ≤ (f*(x-a)*(x-b))*quotient a b x n :=
      mul_nonneg hs (quotient_pos ha hb hx n).le
    _ = _ := by ring

theorem density_times_signedPolynomial_pos
    {a b x f : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hs : 0 < f*(x-a)*(x-b)) (n : ℕ) :
    0 < f*signedPolynomial a b x n := by
  rw [signedPolynomial_factor]
  calc
    0 < (f*(x-a)*(x-b))*quotient a b x n :=
      mul_pos hs (quotient_pos ha hb hx n)
    _ = _ := by ring

/-- Once the actual integrated signed polynomial is strictly positive and
the zeroth mass is exactly zero, a nonnegative moment forces the next moment
strictly positive. Integration and source positivity must be supplied by
the original two-crossing Mellin measure, not inferred from fixtures. -/
theorem next_moment_pos {a b m0 mj mj1 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (hz : m0 = 0) (hm : 0 ≤ mj)
    (hp : 0 < h a b n * mj1 - h a b (n+1) * mj + (a*b)^(n+1)*m0) :
    0 < mj1 := by
  rw [hz, mul_zero, add_zero] at hp
  have hh := h_pos ha hb n
  have hm' := mul_nonneg (h_nonneg ha.le hb.le (n+1)) hm
  have hp' : 0 < h a b n * mj1 := by linarith
  exact pos_of_mul_pos_left hp' hh.le


/-- The actual B-M7s outward Mellin interval gives a strict comparison
on the circle |z| = 7/50000000. The tail bound comes from the original
coefficient majorant 2/(c*t)^2, with c > 1/80. This is the arithmetic
input to Rouché, not a native complex zero-count theorem. -/
def centralDiskRadius : ℝ := 7 / 50000000

theorem centralDiskMarginExact :
    (13 / 10^12 : ℝ) +
      25600 * centralDiskRadius^4 / (1 - centralDiskRadius^2) <
      (8270793387711404 / 10^12 : ℝ) * centralDiskRadius^2 / 12 := by
  norm_num [centralDiskRadius]

theorem centralDiskBoundaryDominance (m1 m2 tail : ℝ)
    (h1 : |m1| ≤ 13 / 10^12)
    (h2 : 8270793387711404 / 10^12 ≤ m2)
    (htail : tail ≤ 25600 * centralDiskRadius^4 / (1 - centralDiskRadius^2)) :
    |m1| + tail < m2 * centralDiskRadius^2 / 12 := by
  calc
    |m1| + tail ≤ (13 / 10^12 : ℝ) +
        25600 * centralDiskRadius^4 / (1 - centralDiskRadius^2) :=
      add_le_add h1 htail
    _ < (8270793387711404 / 10^12 : ℝ) * centralDiskRadius^2 / 12 :=
      centralDiskMarginExact
    _ ≤ m2 * centralDiskRadius^2 / 12 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by norm_num)

theorem centralDiskSquaredRootError :
    12 * (25600 * centralDiskRadius^4 / (1 - centralDiskRadius^2)) /
        (8270793387711404 / 10^12 : ℝ) < 2 / 10^26 := by
  norm_num [centralDiskRadius]


/-- Squared central coordinate w=z² retains the sign. The Mellin
tail in w has coefficients bounded by 25600 starting at degree 2. -/
def centralSquaredRadius : ℝ := centralDiskRadius ^ 2

def centralQuadraticLower : ℝ := 8270793387711404 / (12 * 10^12)

def centralContractionBound : ℝ :=
  25600 * (2 * centralSquaredRadius - centralSquaredRadius^2) /
    (centralQuadraticLower * (1-centralSquaredRadius)^2)

theorem centralContractionBound_small :
    0 < centralContractionBound ∧ centralContractionBound < 1 / 10^11 := by
  norm_num [centralContractionBound, centralSquaredRadius, centralDiskRadius,
    centralQuadraticLower]

theorem centralSquared_self_map :
    (13 / 10^12 + 25600 * centralSquaredRadius^2 /
      (1-centralSquaredRadius)) / centralQuadraticLower <
        centralSquaredRadius := by
  norm_num [centralSquaredRadius, centralDiskRadius, centralQuadraticLower]

/-- Difference estimate for every degree, used in the absolutely
convergent tail rather than a finite Taylor truncation. -/
theorem norm_pow_sub_pow_bound {x y : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (n : ℕ) :
    ‖x^(n+1)-y^(n+1)‖ ≤ (n+1 : ℝ)*R^n*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdecomp : x^(n+1+1)-y^(n+1+1) =
        x*(x^(n+1)-y^(n+1))+(x-y)*y^(n+1) := by
      rw [pow_succ x, pow_succ y]
      ring
    rw [hdecomp]
    calc
      ‖x*(x^(n+1)-y^(n+1))+(x-y)*y^(n+1)‖ ≤
          ‖x*(x^(n+1)-y^(n+1))‖+‖(x-y)*y^(n+1)‖ := norm_add_le _ _
      _ ≤ R*((n+1 : ℝ)*R^n*‖x-y‖)+‖x-y‖*R^(n+1) := by
        rw [norm_mul, norm_mul, norm_pow]
        exact add_le_add
          (mul_le_mul hx ih (norm_nonneg _) hR)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _))
      _ = _ := by
        push_cast
        rw [pow_succ]
        ring

/-- Algebraic fixed-point identity: no claim that a numerically small
signed scalar is exactly zero. -/
theorem signed_squared_fixed_point_iff
    (m a w tail : ℂ) (ha : a ≠ 0) :
    w = -(m+tail)/a ↔ m+a*w+tail=0 := by
  constructor
  · intro h
    have h' := (eq_div_iff ha).mp h
    linear_combination h'
  · intro h
    apply (eq_div_iff ha).mpr
    linear_combination h


/-- Reuse the actual unbounded-degree moment progression: once a
positive-index moment is nonnegative, every strictly later one is
positive. The original integrated positivity remains the source premise. -/
theorem signedMoment_positive_tail (a b : ℝ) (M : ℕ → ℝ)
    (ha : 0<a) (hb : 0<b) (hz : M 0=0)
    (hp : ∀ n, 0 < h a b n*M (n+2) -
      h a b (n+1)*M (n+1) + (a*b)^(n+1)*M 0)
    (n : ℕ) (hn : 0 ≤ M (n+1)) (k : ℕ) :
    0 < M (n+2+k) := by
  induction k with
  | zero =>
    simpa using next_moment_pos ha hb n hz hn (hp n)
  | succ k ih =>
    have hh := next_moment_pos ha hb (n+1+k) hz
      (show 0 ≤ M ((n+1+k)+1) by
        convert ih.le using 1 <;> omega) (hp (n+1+k))
    convert hh using 1 <;> omega

/-- Negative constant and positive higher coefficient give a strict
increase after dividing by the first positive power on x>0. This
scalar leaf is used by the real-axis uniqueness proof, not by a
numerical assertion that the central moment vanishes. -/
theorem signed_negative_power_increases (c x y : ℝ)
    (hc : c<0) (hx : 0<x) (hxy : x<y) :
    c/x < c/y := by
  apply (div_lt_div_iff₀ hx (lt_trans hx hxy)).2
  exact mul_lt_mul_of_neg_left hxy hc

#print axioms signedMoment_positive_tail
#print axioms signed_negative_power_increases


/-- Relative, rather than merely absolute, error for the actual
signed squared-root fixed point. No nonzero assumption on m. -/
theorem squared_root_relative_error (m a w tail κ : ℝ)
    (ha : 0<a) (hk : 0 ≤ κ) (hk1 : κ<1)
    (he : m+a*w+tail=0) (ht : |tail| ≤ κ*a*|w|) :
    (1-κ)*a*|w| ≤ |m| ∧ |a*w+m| ≤ κ*a*|w| := by
  have hsum : a*w = -m-tail := by linarith
  have htri : |a*w| ≤ |m|+|tail| := by
    rw [hsum, show -m-tail = -(m+tail) by ring, abs_neg]
    exact abs_add_le _ _
  rw [abs_mul, abs_of_pos ha] at htri
  constructor
  · nlinarith only [htri,ht]
  · rw [show a*w+m = -tail by linarith, abs_neg]
    exact ht

#print axioms squared_root_relative_error


/-- Imaginary-axis evaluation of the actual even signed Mellin
transform bounds the unobserved first moment.  Here p contains all
retained Taylor terms except the linear term in the squared variable,
and e is the certified Taylor remainder. -/
theorem first_moment_imaginary_axis_budget
    (m t p f e V R : ℝ) (ht : 0<t)
    (he : f=p-m*t^2/2+e) (hf : |f|≤V) (hr : |e|≤R) :
    |m-2*p/t^2| ≤ 2*(V+R)/t^2 := by
  have ht2 : 0<t^2 := sq_pos_of_pos ht
  apply (le_div_iff₀ ht2).2
  have h : (m-2*p/t^2)*t^2=2*(e-f) := by
    field_simp [ne_of_gt ht2] <;> nlinarith [he]
  have hab : |e-f|≤|e|+|f| := by
    simpa [sub_eq_add_neg,abs_neg] using abs_add_le e (-f)
  calc
    |m-2*p/t^2|*t^2 = |(m-2*p/t^2)*t^2| := by rw [abs_mul,abs_of_pos ht2]
    _ = 2*|e-f| := by rw [h,abs_mul]; norm_num
    _ ≤ 2*(V+R) := by linarith

#print axioms first_moment_imaginary_axis_budget


/-- Recover the original first moment from the higher-moment damped
probe. The analytic Laplace and Taylor budgets are supplied by the
original signed measure, not by this scalar receiver. -/
theorem first_moment_damped_budget (m p a e V R : ℝ)
    (h : m=p+a+e) (ha : |a|≤V) (he : |e|≤R) :
    |m-p|≤V+R := by
  rw [show m-p=a+e by linarith]
  exact (abs_add_le a e).trans (add_le_add ha he)

#print axioms first_moment_damped_budget


/-- Original rank-four cusp-tail exponential budget after bounding
log(t)^2 by 3 sqrt(t). The scalar square is exact for all signs. -/
theorem cusp_exponential_square_budget (s lam : ℝ) :
    3*lam*s ≤ s^2/200+450*lam^2 := by
  nlinarith [sq_nonneg (s-300*lam)]

#print axioms cusp_exponential_square_budget


/-- Wronskian derivative algebra for the original two-crossing
Laplace transform G and its homogeneous Green kernel K. The
analytic differentiation and positive crossing source are separate. -/
theorem crossing_wronskian_derivative
    (g dg ddg k dk ddk a b H : ℝ)
    (hg : ddg=(a+b)*dg-a*b*g+H)
    (hk : ddk=(a+b)*dk-a*b*k) :
    ddg*k-g*ddk=(a+b)*(dg*k-g*dk)+H*k := by
  rw [hg,hk]
  ring

theorem strict_quotient_receiver (g dg k dk : ℝ)
    (hk : k≠0) (h : dg*k-g*dk>0) :
    0 < (dg*k-g*dk)/k^2 := by
  exact div_pos h (sq_pos_of_ne_zero hk)

#print axioms crossing_wronskian_derivative
#print axioms strict_quotient_receiver


/-- The actual crossing recurrence propagates positivity of the
second difference after it has become positive. -/
theorem crossing_moment_difference_step (a b m0 m1 m2 H : ℝ)
    (h : m2-(a+b)*m1+a*b*m0=H) :
    m2-b*m1=a*(m1-b*m0)+H := by
  linarith only [h]

theorem crossing_moment_positive_step (a b m0 m1 m2 H : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hm : 0≤m1)
    (hd : 0≤m1-b*m0) (hH : 0<H)
    (h : m2-(a+b)*m1+a*b*m0=H) :
    0<m2-b*m1 ∧ 0<m2 := by
  have hd' : 0<m2-b*m1 := by
    rw [crossing_moment_difference_step a b m0 m1 m2 H h]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hd) hH
  exact ⟨hd', by linarith [mul_nonneg hb hm]⟩

#print axioms crossing_moment_difference_step
#print axioms crossing_moment_positive_step


/-- Exact strict disk-margin receiver for the actual reduced completed
L-function after separating its constant and linear terms in h². -/
theorem reduced_jet_disk_margin (a b r tail : ℝ)
    (h : |a| + tail < b*r) :
    0 < b*r - |a| - tail := by
  linarith

#print axioms reduced_jet_disk_margin

end DASHI.BSD.SignedCrossing
