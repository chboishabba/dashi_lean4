import Mathlib

/-! Exact real inequalities for W109. Not a formal PDE or physical admission. -/
namespace AgdaMirror.F8CalibratedBudget

theorem sharpCoercivity (E u g : ℝ) (h : u^2 ≤ E) :
    3*E/4 ≤ E+u*g+g^2 := by
  nlinarith [sq_nonneg (g+u/2)]

theorem forcingWorkReserve (E u g : ℝ) (h : u^2 ≤ E) (he : 0 ≤ E) :
    (u+2*g)^2 ≤ 4*(E+u*g+g^2) := by
  nlinarith

theorem youngWork (x y : ℝ) :
    x*y ≤ x^2/4+y^2 := by
  nlinarith [sq_nonneg (x/2-y)]

theorem rateSlack : (47 : ℚ) - (34*(4/3)+1) = 2/3 := by norm_num

theorem gradientSlack : (64 : ℚ) - 2*(1+3*(25/4)) = 49/2 := by norm_num

theorem calibratedRate (E E0 Fsq Gsq dE : ℝ)
    (hE : 0 ≤ E) (hc : 3*E0 ≤ 4*E)
    (hd : dE ≤ 34*E0+Fsq/2+E+Gsq) :
    dE ≤ 47*E+Fsq/2+Gsq := by linarith

end AgdaMirror.F8CalibratedBudget
