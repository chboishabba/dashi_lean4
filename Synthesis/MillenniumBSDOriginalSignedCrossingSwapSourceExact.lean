import Synthesis.MillenniumBSDOriginalTwoCrossingSymmetricMomentFloorExact

/-!
Section42 — ORIGINAL signed two-crossing Mellin polynomial is
independent of the arbitrary naming/order of its two crossing
addresses. The original quotient recurrence and complete
homogeneous coefficient h are preserved under a <-> b.

This is NOT the missing complex L-derivative/Mellin identification.
It is a source-intrinsic crossing-orientation glue for any eventual
analytic identification, and works at every degree, not only a
finite numerical example. Native Lean elaboration pending.
-/
namespace DASHI.BSD.SignedCrossing

/-- The original complete homogeneous two-crossing coefficients
are strictly symmetric even though their recursive definition
uses the first crossing a asymmetrically. -/
theorem original_h_swap_crossing_addresses (a b : ℝ) :
    ∀ n : ℕ, h a b n = h b a n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      h a b (n+1) = b*h a b n + a^(n+1) :=
        original_two_crossing_h_reverse_recurrence a b n
      _ = b*h b a n + a^(n+1) := by rw [ih]
      _ = h b a (n+1) := rfl

/-- The EXACT original signed polynomial used in the signed
Mellin density is invariant under swapping the true crossings. -/
theorem original_signedPolynomial_crossing_swap
    (a b x : ℝ) (n : ℕ) :
    signedPolynomial a b x n = signedPolynomial b a x n := by
  unfold signedPolynomial
  rw [original_h_swap_crossing_addresses a b n,
      original_h_swap_crossing_addresses a b (n+1)]
  ring

/-- The ORIGINAL positive polynomial quotient is also symmetric.
This matters because future source positivity cannot be attached
to only one arbitrarily oriented chart. -/
theorem original_quotient_crossing_swap
    (a b x : ℝ) :
    ∀ n : ℕ, quotient a b x n = quotient b a x n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change
      a*b*quotient a b x n + h a b (n+1)*x^(n+1) =
      b*a*quotient b a x n + h b a (n+1)*x^(n+1)
    rw [ih, original_h_swap_crossing_addresses a b (n+1)]
    ring

/-- The true source positivity test is unchanged when the two
crossings are reversed. No independent signed measure is supplied. -/
theorem original_signedMellin_positive_source_swap
    (a b x f : ℝ) (n : ℕ)
    (hpositive : 0 < f*signedPolynomial a b x n) :
    0 < f*signedPolynomial b a x n := by
  rwa [original_signedPolynomial_crossing_swap a b x n] at hpositive

end DASHI.BSD.SignedCrossing
