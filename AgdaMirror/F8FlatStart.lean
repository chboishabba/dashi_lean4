import Mathlib

/-! W110 rational source spline correction algebra.
Analytic spline uniqueness and actual original zero jets are separate. -/
namespace AgdaMirror.F8FlatStart

theorem samplePreservation (y d : ℝ) : y-d*0=y := by ring
theorem flatDerivative (d : ℝ) : d-d*1=0 := by ring
theorem firstBernsteinControl (y h d : ℝ) :
    y+h*(d-d*1)/3=y := by ring
theorem signedSeam (q s d e r : ℝ) :
    (q-s)-(d-e)*r=(q-d*r)-(s-e*r) := by ring

end AgdaMirror.F8FlatStart
