import Synthesis.MillenniumHodgeDicksonOriginalBoundaryAnnihilatorExact

/-!
Section64: exact power saturation at EVERY original projective
coordinate, including the possibly nonregular h=0 boundary.
No field-point reduction, no cancellation of unknown zero divisors.
This is the correct quotient-equality test for denominators which
are powers of an original projective generator.
-/
namespace DASHI.Hodge.DicksonCoupled
open Polynomial
noncomputable section

theorem original_polynomial_X_pow_regular
    (p : Polynomial ActualSourceOpen) (n : ℕ)
    (h : Polynomial.X^n * p = 0) : p = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      apply ih
      apply actualCone_X_regular
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

/-- At a general projective coordinate x_i, the precise obstruction to
multiplicative cancellation is the annihilator of a_i^n in the ORIGINAL
possibly nonreduced source ring. -/
theorem original_cone_coordinate_power_annihilator
    (i : OriginalCoord) (p : ProjectiveAmbientPoly) (n : ℕ) :
    (MvPolynomial.X (some i))^n * p ∈ actualConeIdeal ↔
      Polynomial.C (originalOpenCoord i)^n * actualConeMap p = 0 := by
  change actualConeMap ((MvPolynomial.X (some i))^n * p) = 0 ↔ _
  rw [map_mul,map_pow,actualConeMap_coord]
  rw [mul_pow]
  constructor
  · intro h
    apply original_polynomial_X_pow_regular _ n
    calc
      Polynomial.X^n *
        (Polynomial.C (originalOpenCoord i)^n * actualConeMap p) =
          (Polynomial.C (originalOpenCoord i)^n * Polynomial.X^n) *
            actualConeMap p := by ring
      _ = 0 := h
  · intro h
    calc
      (Polynomial.C (originalOpenCoord i)^n * Polynomial.X^n) *
        actualConeMap p =
          Polynomial.X^n *
            (Polynomial.C (originalOpenCoord i)^n * actualConeMap p) := by ring
      _ = 0 := by rw [h,mul_zero]

/-- Localization equality, expressed *before* constructing a Proj
scheme chart: two original numerators become equal after an actual
power of x_i precisely when their cone images have a_i-power torsion.
The existential power is retained and not silently set to zero. -/
theorem original_cone_coordinate_localization_kernel
    (i : OriginalCoord) (p q : ProjectiveAmbientPoly) :
    (∃ n : ℕ,
      (MvPolynomial.X (some i))^n * (p-q) ∈ actualConeIdeal) ↔
    (∃ n : ℕ,
      Polynomial.C (originalOpenCoord i)^n *
        (actualConeMap p-actualConeMap q) = 0) := by
  simp only [original_cone_coordinate_power_annihilator,map_sub]

/-- The h chart has no extra torsion for any power. This is precisely
the existing actualCone_h_saturated donor, now presented in the same
denominator language as all the boundary charts. -/
theorem original_cone_h_localization_kernel
    (p q : ProjectiveAmbientPoly) :
    (∃ n : ℕ, (MvPolynomial.X none)^n * (p-q) ∈ actualConeIdeal) ↔
      p-q ∈ actualConeIdeal := by
  constructor
  · rintro ⟨n,h⟩
    exact (actualCone_h_saturated (p-q) n).mp h
  · intro hp
    exact ⟨0,by simpa using hp⟩

end
end DASHI.Hodge.DicksonCoupled
