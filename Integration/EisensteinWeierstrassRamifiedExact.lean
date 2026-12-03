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

end Affine
end Integration.EisensteinWeierstrassRamifiedExact
