import Mathlib
import Welds.PNPSameRunReadFootprintExact

/-!
Original Boolean SAT truth on the full input space, with a total
finite enumerator. This proves semantic completeness of unrestricted
exhaustive search, NOT a polynomial running-time bound. The precise
Fin n → Bool carrier is shared with original causal-read proofs.
A read-footprint lower bound cannot exclude an implementation that
first acquires the entire n-bit input and then performs arbitrary
internal shared computation.
-/
namespace PNPOriginalExhaustiveSAT
open PNPSameRunReadFootprint

/-- Original n-variable Boolean formula, not an oracle and not a
representation of a compressed residual certificate. -/
abbrev Formula (n : Nat) := (Fin n → Bool) → Bool

def satisfiable {n : Nat} (φ : Formula n) : Prop :=
  ∃ x : Fin n → Bool, φ x = true

def exhaustiveSAT {n : Nat} (φ : Formula n) : Bool :=
  (Finset.univ : Finset (Fin n → Bool)).sup φ

theorem exhaustiveSAT_correct {n : Nat} (φ : Formula n) :
    exhaustiveSAT φ = true ↔ satisfiable φ := by
  simp [exhaustiveSAT, satisfiable, Finset.sup_eq_true_iff]

theorem exhaustiveSAT_unsat {n : Nat} (φ : Formula n) :
    exhaustiveSAT φ = false ↔ ∀ x : Fin n → Bool, φ x = false := by
  simp [exhaustiveSAT, Finset.sup_eq_false_iff]

/-- Every original assignment is in the enumeration; all 2^n
assignments are explicitly charged, with no hidden polynomial bound. -/
theorem all_assignments_count (n : Nat) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- The read-bound donor charges a single actual path only. Its
linear ceiling is fully compatible with 2^n assignment enumeration. -/
theorem full_input_read_not_exponential_work_lower_bound
    (n k : Nat) (h : n ≤ k) :
    n ≤ k ∧ Fintype.card (Fin n → Bool) = 2 ^ n := by
  exact ⟨h, all_assignments_count n⟩

end PNPOriginalExhaustiveSAT
