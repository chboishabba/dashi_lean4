import Mathlib

/-! W108 rational-owner mirror. No analytic PDE or interval admission. -/
namespace AgdaMirror.F8SubsidiaryBudget

theorem robinCoercivity (E u g : ℝ) (h : u^2 ≤ E) :
    (E+g^2)/2 ≤ E+u*g+g^2 := by
  nlinarith [sq_nonneg (u+g)]

theorem robinWork (u ut g gt : ℝ) :
    (u*gt+ut*g+2*g*gt)-ut*g = u*gt+2*g*gt := by ring

theorem bernsteinPartition (x : ℝ) :
    (1-x)^3+3*x*(1-x)^2+3*x^2*(1-x)+x^3=1 := by ring

theorem bernsteinHull (x a b c d lo hi : ℝ)
    (hx : 0 ≤ x) (hy : x ≤ 1)
    (ha : lo ≤ a) (hb : lo ≤ b) (hc : lo ≤ c) (hd : lo ≤ d)
    (ha' : a ≤ hi) (hb' : b ≤ hi) (hc' : c ≤ hi) (hd' : d ≤ hi) :
    lo ≤ (1-x)^3*a+3*x*(1-x)^2*b+3*x^2*(1-x)*c+x^3*d ∧
    (1-x)^3*a+3*x*(1-x)^2*b+3*x^2*(1-x)*c+x^3*d ≤ hi := by
  have hx' : 0 ≤ 1-x := sub_nonneg.mpr hy
  have h0 : 0 ≤ (1-x)^3 := by positivity
  have h1 : 0 ≤ 3*x*(1-x)^2 := by positivity
  have h2 : 0 ≤ 3*x^2*(1-x) := by positivity
  have h3 : 0 ≤ x^3 := by positivity
  have part := bernsteinPartition x
  constructor
  · calc
      lo = ((1-x)^3+3*x*(1-x)^2+3*x^2*(1-x)+x^3)*lo := by rw [part, one_mul]
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left ha h0, mul_le_mul_of_nonneg_left hb h1,
          mul_le_mul_of_nonneg_left hc h2, mul_le_mul_of_nonneg_left hd h3]
  · calc
      _ ≤ ((1-x)^3+3*x*(1-x)^2+3*x^2*(1-x)+x^3)*hi := by
        linarith [mul_le_mul_of_nonneg_left ha' h0, mul_le_mul_of_nonneg_left hb' h1,
          mul_le_mul_of_nonneg_left hc' h2, mul_le_mul_of_nonneg_left hd' h3]
      _ = hi := by rw [part, one_mul]

theorem physicalGap (raw reduced declared actual : ℝ) :
    (reduced-raw+declared)+(actual-declared)=actual+(reduced-raw) := by ring

end AgdaMirror.F8SubsidiaryBudget
