import Synthesis.MillenniumBSDOriginalSignedCrossingSwapSourceExact

/-!
Section43: the original signed Mellin MOMENT inequality itself, not
merely the pointwise signed polynomial, is independent of the naming
of its two actual crossing addresses.

The source defect is exactly the original all-degree finite Mellin
moment expression h_n*m_(n+2)-h_(n+1)*m_(n+1)+(ab)^(n+1)*m0.
No analytic integral or L-derivative source is fabricated: a future
selected Mellin density must still establish its integrated positivity
and its equality to the selected complex L-jet.

The original witness is identical under (a,b) ↔ (b,a) for every n.
Native Lean/Lake kernel and axiom audit not yet executed.
-/
namespace DASHI.BSD.SignedCrossing

/-- The actual signed source moment polynomial expression. -/
def originalCrossingMomentDefect
    (a b : ℝ) (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  h a b n * m (n+2) -
    h a b (n+1) * m (n+1) +
    (a*b)^(n+1) * m 0

/-- The same ORIGINAL moment defect is unchanged by switching the
true two crossing addresses, with no extra numerical selection. -/
theorem original_crossing_moment_defect_swap
    (a b : ℝ) (m : ℕ → ℝ) (n : ℕ) :
    originalCrossingMomentDefect a b m n =
      originalCrossingMomentDefect b a m n := by
  unfold originalCrossingMomentDefect
  rw [original_h_swap_crossing_addresses a b n,
      original_h_swap_crossing_addresses a b (n+1)]
  ring

/-- The full ALL-DEGREE positive-source premise is a genuine
orientation-free property of the original signed moments. -/
theorem original_crossing_all_degree_positive_source_swap_iff
    (a b : ℝ) (m : ℕ → ℝ) :
    (∀ n, 0 < originalCrossingMomentDefect a b m n) ↔
      (∀ n, 0 < originalCrossingMomentDefect b a m n) := by
  constructor
  · intro h n
    rw [← original_crossing_moment_defect_swap a b m n]
    exact h n
  · intro h n
    rw [original_crossing_moment_defect_swap a b m n]
    exact h n

/-- At the source interface used by the old Mellin positivity
theorems, preserve exact original h and the additive term, not a
weaker approximation or an assumed selected L-function identity. -/
theorem original_signed_moment_positive_under_reversed_crossings
    (a b : ℝ) (m : ℕ → ℝ)
    (hpositive : ∀ n, 0 <
      h a b n * m (n+2) -
        h a b (n+1) * m (n+1) +
        (a*b)^(n+1) * m 0) :
    ∀ n, 0 <
      h b a n * m (n+2) -
        h b a (n+1) * m (n+1) +
        (b*a)^(n+1) * m 0 := by
  intro n
  change 0 < originalCrossingMomentDefect b a m n
  exact (original_crossing_all_degree_positive_source_swap_iff
    a b m).mp (by simpa [originalCrossingMomentDefect] using hpositive) n

end DASHI.BSD.SignedCrossing
