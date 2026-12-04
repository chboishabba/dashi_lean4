import Mathlib

/-! Section110. Exact finite refresh accounting, prefix provenance and
spatial support ceiling. The approximate-majority sample construction,
ordinary-machine cost and asymptotic circuit-code enumeration remain
separate mathematical obligations. -/
namespace PNPMajorityRefreshExact
open scoped BigOperators

-- A nonrare predicted bit has strictly more than one quarter of the
-- current version space. A mismatching actual bit leaves at most 3/4.
theorem mismatchShrinks (total agree disagree next : Nat)
    (split : agree + disagree = total)
    (nonrare : total < 4 * agree) (subset : next ≤ disagree) :
    4 * next ≤ 3 * total := by omega

theorem predictedBranchLive (total agree : Nat)
    (nonrare : total < 4 * agree) : 0 < agree := by omega

-- Actual version-space sizes at each paid refresh, not a physical
-- clock. The sequence may be extended by zeros after an empty result.
theorem geometricRefresh (size : Nat → Nat)
    (step : ∀ i, 4 * size (i+1) ≤ 3 * size i) (k : Nat) :
    4^k * size k ≤ 3^k * size 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      4^(k+1) * size (k+1) = 4^k * (4 * size (k+1)) := by
        rw [pow_succ]
        ring
      _ ≤ 4^k * (3 * size k) := Nat.mul_le_mul_left _ (step k)
      _ = 3 * (4^k * size k) := by ring
      _ ≤ 3 * (3^k * size 0) := Nat.mul_le_mul_left _ ih
      _ = 3^(k+1) * size 0 := by
        rw [pow_succ]
        ring

theorem refreshBudget (size : Nat → Nat)
    (step : ∀ i, 4 * size (i+1) ≤ 3 * size i) (k : Nat)
    (large : 3^k * size 0 < 4^k) : size k = 0 := by
  by_contra h
  have pos : 1 ≤ size k := by omega
  have hp : 4^k ≤ 4^k * size k := by
    simpa using Nat.mul_le_mul_left (4^k) pos
  exact (not_lt_of_ge (hp.trans (geometricRefresh size step k))) large

-- A compressed prefix is exact on the consumed interval. A majority
-- predictor is not assumed itself to be a member of the circuit class.
def Prefix (candidate original : Nat → Bool) (k : Nat) : Prop :=
  ∀ j < k, candidate j = original j

theorem extendPrefix (candidate original prediction : Nat → Bool)
    (k l : Nat) (order : k ≤ l)
    (prior : Prefix candidate original k)
    (segment : ∀ j, k ≤ j → j < l → candidate j = prediction j)
    (observed : ∀ j, k ≤ j → j < l → prediction j = original j) :
    Prefix candidate original l := by
  intro j hj
  by_cases h : j < k
  · exact prior j h
  · have hk : k ≤ j := by omega
    exact (segment j hk hj).trans (observed j hk hj)

theorem appendMismatch (candidate original : Nat → Bool) (k : Nat)
    (prior : Prefix candidate original k)
    (bitExact : candidate k = original k) :
    Prefix candidate original (k+1) := by
  intro j hj
  by_cases h : j < k
  · exact prior j h
  · have e : j = k := by omega
    simpa [e] using bitExact

/-- All matching predictions do not imply actual realization. The
final independent membership check supplies this witness. -/
theorem finalWitness {C : Type} (allowed : C → Prop)
    (eval : C → Nat → Bool) (original : Nat → Bool) (N : Nat)
    (final : ∃ c, allowed c ∧ Prefix (eval c) original N) :
    ∃ c, allowed c ∧ ∀ j < N, eval c j = original j := final

-- A donor law supported on a compact visited span cannot yield
-- arbitrarily many nonzero physical-cut demands. This is an upper
-- bound on the observer; it is NOT a lower bound on ordinary time.
theorem supportCeiling {C : Type} [Fintype C] [DecidableEq C]
    (S : Finset C) (demand : C → ℝ) (H : ℝ)
    (outside : ∀ c, c ∉ S → demand c = 0)
    (inside : ∀ c ∈ S, demand c ≤ H) :
    (∑ c, demand c) ≤ (S.card : ℝ) * H := by
  calc
    (∑ c, demand c) = ∑ c ∈ S, demand c := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro c _ hc
      exact outside c hc
    _ ≤ ∑ c ∈ S, H := Finset.sum_le_sum fun c hc => inside c hc
    _ = (S.card : ℝ) * H := by simp

end PNPMajorityRefreshExact
