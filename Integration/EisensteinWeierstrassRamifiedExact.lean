import Integration.EisensteinCMOrderActionExact
import Integration.EisensteinRamifiedThreeExact
import Mathlib.Tactic

/-! Ramification on the original j=0 point group. Classical CM/isogeny
geometry; DASHI owns this source composition, not the classical identities.
The affine identities below are cleared-denominator identities, not yet
an identification of a global algebraic-curve morphism or its degree. -/
namespace Integration.EisensteinWeierstrassRamifiedExact

open EisensteinJZeroCMConcreteExact

section Ring
variable {S : Type*} [Ring S]

theorem ramified_square (R : S) (h : R * R + R + 1 = 0) :
    (1 - R) * (1 - R) = -(R + R + R) := by
  calc
    (1 - R) * (1 - R) = (R * R + R + 1) - (R + R + R) := by noncomm_ring
    _ = -(R + R + R) := by rw [h, zero_sub]

theorem ramified_dual (R : S) (h : R * R + R + 1 = 0)
    (hc : R * R * R = 1) :
    (1 - R * R) * (1 - R) = 1 + 1 + 1 := by
  calc
    (1 - R * R) * (1 - R) = 1 - R - R * R + R * R * R := by noncomm_ring
    _ = 1 + 1 + 1 - (R * R + R + 1) := by rw [hc]; noncomm_ring
    _ = 1 + 1 + 1 := by rw [h, sub_zero]

theorem ramified_even_power (R : S) (h : R * R + R + 1 = 0) (n : Nat) :
    (1 - R) ^ (2 * n) = (-(R + R + R)) ^ n := by
  rw [pow_mul, pow_two, ramified_square R h]

end Ring

noncomputable section
abbrev Point := eisensteinJZeroCurve.Point
abbrev End := AddMonoid.End Point

def rotation : End := eisensteinCMEndomorphism
def ramified : End := 1 - rotation
def conjugateRamified : End := 1 - rotation * rotation

theorem rotation_quadratic : rotation * rotation + rotation + (1 : End) = 0 := by
  ext P
  change eisensteinCMEndomorphism (eisensteinCMEndomorphism P) +
    eisensteinCMEndomorphism P + P = 0
  exact Integration.jZeroRotationEndomorphism_quadraticRelation
    eisensteinJZeroCurve eisensteinOmega rfl rfl rfl rfl
    eisensteinOmega_cube eisensteinOmega_ne_one P

theorem rotation_cube : rotation * rotation * rotation = (1 : End) := by
  ext P
  change eisensteinCMEndomorphism (eisensteinCMEndomorphism
    (eisensteinCMEndomorphism P)) = P
  exact eisensteinCMEndomorphism_orderThree P

theorem ramified_on_point (P : Point) : ramified P = P - rotation P := rfl

theorem ramified_kernel_iff_fixed (P : Point) :
    ramified P = 0 ↔ P = rotation P := by
  rw [ramified_on_point, sub_eq_zero]

theorem ramified_square_on_group :
    ramified * ramified = -(rotation + rotation + rotation) :=
  ramified_square rotation rotation_quadratic

theorem ramified_dual_on_group :
    conjugateRamified * ramified = (1 : End) + 1 + 1 :=
  ramified_dual rotation rotation_quadratic rotation_cube

theorem ramified_even_power_on_group (n : Nat) :
    ramified ^ (2 * n) = (-(rotation + rotation + rotation)) ^ n :=
  ramified_even_power rotation rotation_quadratic n

/-- Equality of actual point-group images is exactly a kernel-difference
condition. No surjectivity on the arithmetic field is asserted. -/
theorem ramified_same_fibre_iff (P Q : Point) :
    ramified P = ramified Q ↔ ramified (P - Q) = 0 := by
  rw [map_sub, sub_eq_zero]

/-- On the original concrete point group, affine kernel points are precisely
those with x-coordinate zero. -/
theorem ramified_kernel_some_iff {x y : EisensteinField}
    (h : eisensteinJZeroCurve.Nonsingular x y) :
    ramified (.some h) = 0 ↔ x = 0 := by
  rw [ramified_kernel_iff_fixed]
  change (.some h : Point) = Integration.jZeroRotatePoint
    eisensteinJZeroCurve eisensteinOmega rfl rfl rfl rfl
    eisensteinOmega_cube (.some h) ↔ x = 0
  simp only [Integration.jZeroRotatePoint_some,
    WeierstrassCurve.Affine.Point.some.injEq, and_true]
  constructor
  · intro hx
    have hp : (1 - eisensteinOmega) * x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr
      (Ne.symm eisensteinOmega_ne_one))
  · intro hx
    simp [hx]

end

section Affine
variable {K : Type*} [Field K]

/-- Numerator of the chord formula for P - R(P). -/
theorem affine_x_numerator (x y w l : K)
    (hc : y^2 = x^3 + 1) (hl : (1+w)*l^2 = 3) :
    4*y^2 - (1+w)*x*(l^2*x^2) = x^3+4 := by
  calc
    _ = 4*y^2 - ((1+w)*l^2)*x^3 := by ring
    _ = _ := by rw [hc, hl]; ring

theorem affine_y_numerator (x y l : K) (hl : 2*l^2-l^3 = 3) :
    -y*l^3*x^3 + 2*y*(l^2*x^3-(x^3+4)) = y*(x^3-8) := by
  calc
    _ = y*((2*l^2-l^3-2)*x^3-8) := by ring
    _ = _ := by rw [hl]; ring

theorem affine_curve_numerator (x y : K) (hc : y^2 = x^3+1) :
    y^2*(x^3-8)^2-(x^3+4)^3 = -27*x^6 := by
  rw [hc]
  ring

theorem inverse_x_polynomial (x X l : K)
    (h : l^2*x^2*X = x^3+4) :
    x^3-l^2*X*x^2+4 = 0 := by
  calc
    _ = x^3+4-l^2*x^2*X := by ring
    _ = 0 := sub_eq_zero.mpr h.symm

/-- Reverse reconstruction identity: the target equation and the inverse
x-polynomial force the square of the proposed y numerator. -/
theorem inverse_y_square_numerator (x X Y l : K)
    (hX : l^2*x^2*X = x^3+4) (hY : Y^2 = X^3+1)
    (hl : l^6 = -27) :
    (l^3*x^3*Y)^2 = (x^3+1)*(x^3-8)^2 := by
  calc
    _ = (l^2*x^2*X)^3 + l^6*x^6 := by rw [hY]; ring
    _ = (x^3+4)^3-27*x^6 := by rw [hX, hl]; ring
    _ = _ := by ring

/-- Generic inverse: a root together with the retained target y-coordinate
reconstructs a point on the original cubic. -/
theorem inverse_y_recovers_curve (x X Y l : K)
    (hX : l^2*x^2*X = x^3+4) (hY : Y^2 = X^3+1)
    (hl : l^6 = -27) (hd : x^3-8 ≠ 0) :
    (l^3*x^3*Y/(x^3-8))^2 = x^3+1 := by
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hd)]
  exact inverse_y_square_numerator x X Y l hX hY hl

/-- A nonzero target y forbids the exceptional inverse denominator, provided
the inverse x and lambda are nonzero. -/
theorem inverse_denominator_ne_zero (x X Y l : K)
    (hX : l^2*x^2*X = x^3+4) (hY : Y^2 = X^3+1)
    (hl : l^6 = -27) (hx : x ≠ 0) (hL : l ≠ 0) (hy : Y ≠ 0) :
    x^3-8 ≠ 0 := by
  intro hd
  have h := inverse_y_square_numerator x X Y l hX hY hl
  rw [hd, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact (pow_ne_zero 2 (mul_ne_zero
    (mul_ne_zero (pow_ne_zero 3 hL) (pow_ne_zero 3 hx)) hy)) h

/-- At a target with y=0, put v=lambda^2*X/3. Then v^3=1,
and the repeated x root is not a lost elliptic point. -/
theorem exceptional_inverse_factor (x v : K) (hv : v^3 = 1) :
    x^3-3*v*x^2+4 = (x-2*v)^2*(x+v) := by
  calc
    _ = (x-2*v)^2*(x+v) + 4*(1-v^3) := by ring
    _ = _ := by rw [hv]; ring

/-- The single-root lift has y=0; the double-root lifts have y=±3.
The two signs must remain distinct in characteristic zero. -/
theorem exceptional_inverse_points (v : K) (hv : v^3 = 1) :
    (0 : K)^2 = (-v)^3+1 ∧
    (3 : K)^2 = (2*v)^3+1 ∧
    (-3 : K)^2 = (2*v)^3+1 := by
  constructor
  · calc
      (0 : K)^2 = -v^3+1 := by rw [hv]; ring
      _ = (-v)^3+1 := by ring
  constructor
  · calc
      (3 : K)^2 = 8*v^3+1 := by rw [hv]; ring
      _ = (2*v)^3+1 := by ring
  · calc
      (-3 : K)^2 = 8*v^3+1 := by rw [hv]; ring
      _ = (2*v)^3+1 := by ring

/-- Explicit cubic discriminant expression (the standard discriminant
formula for x^3-t*x^2+4). It equals -432*Y^2. -/
theorem inverse_cubic_discriminant (X Y l : K)
    (hY : Y^2 = X^3+1) (hl : l^6 = -27) :
    16*(l^2*X)^3-432 = -432*Y^2 := by
  calc
    _ = 16*l^6*X^3-432 := by ring
    _ = -432*Y^2 := by rw [hl, hY]; ring

/-- The exceptional target has a cube-root-of-unity parameter. -/
theorem exceptional_parameter {K : Type*} [Field K] [CharZero K]
    (X l : K) (hX : X^3+1 = 0) (hl : l^6 = -27) :
    (l^2*X/3)^3 = 1 := by
  have hx : X^3 = -1 := by linear_combination hX
  rw [div_pow, mul_pow, ← pow_mul, show (2*3 : Nat) = 6 by decide, hl, hx]
  norm_num

end Affine
end Integration.EisensteinWeierstrassRamifiedExact
