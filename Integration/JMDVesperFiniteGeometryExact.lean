import Integration.EisensteinWeierstrassRamifiedExact
import Mathlib.Tactic

/-! JMD's Vesper Legendre and qualia geometry, source revision
820c230bc729a892d69abdd79eb7018f41dba361 (meta-introspector/vesper-studio).
Classical Legendre and Vélu identities; DASHI supplies the explicit
proof-facing weld. The earlier Eisenstein ramification owner is retained,
not identified with this degree-two map. -/
namespace Integration.JMDVesperFiniteGeometryExact

section Quotient
variable {R : Type*} [CommRing R]

def cross (t u : R) : R :=
  t^2 * (1-t)^2 * (1-u+u^2)^3 -
    u^2 * (1-u)^2 * (1-t+t^2)^3

theorem cross_factor (t u : R) :
    cross t u =
      -((u-t)*(u-(1-t))*(t*u-1)*((1-t)*u-1)*
        ((t-1)*u-t)*(t*u-(t-1))) := by
  unfold cross
  ring

end Quotient

section Field
variable {K : Type*} [Field K]

def normalizedJ (t : K) : K :=
  (1-t+t^2)^3 / (t^2*(1-t)^2)

/-- Denominator-free reverse recognition; the six alternatives preserve
exceptional stabilizers because they need not be distinct. -/
theorem cross_zero_iff (t u : K) :
    cross t u = 0 ↔
      (((((u = t ∨ u = 1-t) ∨ t*u = 1) ∨ (1-t)*u = 1) ∨
        (t-1)*u = t) ∨ t*u = t-1) := by
  rw [cross_factor]
  simp only [neg_eq_zero, mul_eq_zero, sub_eq_zero]

theorem normalizedJ_eq_cross_zero (t u : K)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (hu : u ≠ 0) (hu1 : u ≠ 1) :
    normalizedJ u = normalizedJ t ↔ cross t u = 0 := by
  have dt : t^2 * (1-t)^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht)
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ht1)))
  have du : u^2 * (1-u)^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hu)
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hu1)))
  unfold normalizedJ
  rw [div_eq_div_iff du dt]
  constructor
  · intro h
    unfold cross
    linear_combination h
  · intro h
    unfold cross at h
    linear_combination h

/-- Exact equivalence on the nonsingular Legendre parameter chart.
The normalization is j/256 in characteristics other than two. -/
theorem normalizedJ_fibre (t u : K)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (hu : u ≠ 0) (hu1 : u ≠ 1) :
    normalizedJ u = normalizedJ t ↔
      (((((u = t ∨ u = 1-t) ∨ t*u = 1) ∨ (1-t)*u = 1) ∨
        (t-1)*u = t) ∨ t*u = t-1) :=
  (normalizedJ_eq_cross_zero t u ht ht1 hu hu1).trans (cross_zero_iff t u)

end Field

section Qualia
variable {R : Type*} [CommRing R]

/-- Two-circle intersection gives the linear relation 4(x-1)=0.
Over F31 the factor 4 is invertible; the remaining equation is y²=3. -/
theorem circle_difference (x y : R) :
    (x^2+y^2-4) - ((x-2)^2+y^2-4) = 4*(x-1) := by ring

def veluXNum (x : R) : R := x*(x-1)+2
def veluYFactor (x : R) : R := (x-1)^2-2

/-- Cleared-denominator identity for JMD's original p=31 qualia map.
The target coefficients -11,-14 reduce to 20,17. -/
theorem qualia_cleared (x y : R) :
    y^2 * veluYFactor x ^ 2 -
      (veluXNum x ^ 3 * (x-1) -
        11 * veluXNum x * (x-1)^3 - 14 * (x-1)^4) =
    (y^2-(x^3-x))*veluYFactor x ^ 2 := by
  unfold veluXNum veluYFactor
  ring

theorem qualia_on_curve_cleared (x y : R) (h : y^2 = x^3-x) :
    y^2 * veluYFactor x ^ 2 =
      veluXNum x ^ 3 * (x-1) -
        11 * veluXNum x * (x-1)^3 - 14 * (x-1)^4 := by
  apply sub_eq_zero.mp
  rw [qualia_cleared, h, sub_self, zero_mul]

end Qualia
end Integration.JMDVesperFiniteGeometryExact
