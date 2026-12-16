import Mathlib

/-! W107 rational/real algebra mirror. No analytic normal-graph or
variable-time physical stability theorem is asserted. -/
namespace AgdaMirror.F8TransverseRejection

theorem frozenDiscriminant (x : ℝ) :
    4 * (x*x-x+1) = (2*x-1)^2+3 := by ring

theorem harmonicLeading (z b x : ℝ) :
    -(z+4*b)*x+b*x = -(z+3*b)*x := by ring

theorem rootProductReal (b s : ℝ) :
    (-b/2)*(7*b/2)-(s*b/2)^2 =
      -5*b*b/2-b*b*(s*s-3)/4 := by ring

theorem rootProductImag (b s : ℝ) :
    (-b/2)*(s*b/2)+(s*b/2)*(7*b/2) = 3*s*b*b/2 := by ring

theorem eulerRechart (y dy ddy : ℝ) :
    dy+ddy-(y+dy)+y = ddy := by ring

end AgdaMirror.F8TransverseRejection
