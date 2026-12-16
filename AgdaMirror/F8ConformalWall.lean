import Mathlib

/-!
Exact algebra mirror of the golden Agda owner
`DASHI.Physics.Gravity.EngineeredGravityF8ConformalWallExact`.
The original F8 chart is P = t p, tau = log t. The source and analytic
PDE estimates belong to the Agda repository W104 proof. These real
polynomial identities and cone inequalities do not assert physical
admission, a causal PDE theorem, or kernel acceptance.
-/
namespace AgdaMirror.F8ConformalWall

def clockPair (r : ℝ) : ℝ :=
  (-r / 2) * (-10 * r) + 3 * ((-r / 2) * (-2 * r)) - 6

def acousticPair (r : ℝ) : ℝ :=
  r * (-6 * r) + (-1 / 2) * (-6) + 3 * ((-1 / 6) * (-2))

theorem clockPairExact (r : ℝ) : clockPair r = 8*r^2 - 6 := by
  unfold clockPair
  ring

theorem acousticPairExact (r : ℝ) : acousticPair r = 4 - 6*r^2 := by
  unfold acousticPair
  ring

theorem clockReadsAcoustic (r w : ℝ) :
    (-r/2)*(-6*w) + 3*((-r/2)*(-2*w)) - 6*w*r = 0 := by ring

theorem acousticReadsClock (r K : ℝ) :
    (-1/2)*(-10*K*r) + 3*((-1/6)*(-2*K*r)) - 6*K*r = 0 := by ring

theorem signedWork (g o k s : ℝ) :
    g*(g^2-o^2+s*k^2)-o*(2*g*o) = g*(g^2-3*o^2+s*k^2) := by ring

theorem clockPairMargin (r : ℝ) :
    clockPair r = 4/3 + 8*(r^2-11/12) := by unfold clockPair; ring

theorem acousticPairMargin (r : ℝ) :
    acousticPair r = 3/2 + 6*(5/12-r^2) := by unfold acousticPair; ring

theorem clockWorkMargin (r g : ℝ) :
    -(g^2-3*r^2+1) = 27/16 + 3*(r^2-11/12) + (1/16-g^2) := by ring

theorem acousticWorkMargin (r g : ℝ) :
    -(g^2-3*r^2+1/3) = 17/48 + 3*(r^2-1/4) + (1/16-g^2) := by ring

theorem clockConePair (r : ℝ) (hr : (11:ℝ)/12 ≤ r^2) :
    (4:ℝ)/3 ≤ clockPair r := by
  rw [clockPairMargin]
  linarith

theorem acousticConePair (r : ℝ) (hr : r^2 ≤ (5:ℝ)/12) :
    (3:ℝ)/2 ≤ acousticPair r := by
  rw [acousticPairMargin]
  linarith

theorem clockConeWork (r g : ℝ) (hr : (11:ℝ)/12 ≤ r^2)
    (hg : g^2 ≤ (1:ℝ)/16) :
    g^2-3*r^2+1 ≤ -(27:ℝ)/16 := by linarith

theorem acousticConeWork (r g : ℝ) (hr : (1:ℝ)/4 ≤ r^2)
    (hg : g^2 ≤ (1:ℝ)/16) :
    g^2-3*r^2+1/3 ≤ -(17:ℝ)/48 := by linarith

theorem clockLower (U u l j L J c : ℝ) :
    -(3+c)*U-3*u-(L-l+J-j)/2-(3+c/2)*l+U =
    -(L+J)/2-(2+c)*U-3*u+(l+j)/2-(3+c/2)*l := by ring

theorem fluidLower (X x V v : ℝ) :
    X-x+V-v+V = X+2*V-v-x := by ring

end AgdaMirror.F8ConformalWall
