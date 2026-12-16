import Welds.PNPOriginalCNFSyntaxExhaustiveSATExact

/-!
Section61: literal evaluation work is charged on ORIGINAL CNF syntax.

Unlike the earlier semantic oracle Formula n, each visit here follows
a syntactic signed literal of the concrete CNF. To make sharing and
short circuit assumptions explicit, the costed evaluator visits
EVERY literal and clause. Its counted work is the exact number of
literal and clause visits on this evaluator; it is NOT a lower bound
for arbitrary machine algorithms, or bit-level TM time.
-/
namespace PNPOriginalCNFSyntax

/-- Full traversal (no short circuit) of one actual clause, recording
the Boolean value and the exact number of visited signed literals. -/
def evalClauseCount {n : Nat} (x : Fin n → Bool) :
    Clause n → Bool × Nat
  | [] => (false, 0)
  | l :: ls =>
      let r := evalClauseCount x ls
      (evalLiteral l x || r.1, r.2 + 1)

/-- Full traversal of the concrete CNF. The second component charges
one clause dispatch plus its number of visited literals. -/
def evalCNFCount {n : Nat} (x : Fin n → Bool) :
    CNF n → Bool × Nat
  | [] => (true, 0)
  | c :: cs =>
      let r := evalClauseCount x c
      let s := evalCNFCount x cs
      (r.1 && s.1, r.2 + s.2 + 1)

/-- Semantic alignment with the original executable clause evaluator;
the counted receiver has no alternative truth semantics. -/
theorem evalClauseCount_value {n : Nat} (x : Fin n → Bool)
    (c : Clause n) :
    (evalClauseCount x c).1 = evalClause c x := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp [evalClauseCount, evalClause, ih, List.any_cons]

/-- Exactly one literal visit is charged per actual source literal. -/
theorem evalClauseCount_cost {n : Nat} (x : Fin n → Bool)
    (c : Clause n) :
    (evalClauseCount x c).2 = c.length := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp [evalClauseCount, ih]

def cnfLiteralCount {n : Nat} (φ : CNF n) : Nat :=
  (φ.map List.length).sum

/-- Exact full-tree cost: one dispatch per clause plus one per literal.
It is linear in the explicitly represented CNF tree. -/
theorem evalCNFCount_cost {n : Nat} (x : Fin n → Bool)
    (φ : CNF n) :
    (evalCNFCount x φ).2 = φ.length + cnfLiteralCount φ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
      simp [evalCNFCount, cnfLiteralCount, evalClauseCount_cost, ih]
      omega

/-- Full traversal computes the same original CNF truth value. -/
theorem evalCNFCount_value {n : Nat} (x : Fin n → Bool)
    (φ : CNF n) :
    (evalCNFCount x φ).1 = evalCNF φ x := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
      simp [evalCNFCount, evalCNF, evalClauseCount_value, ih,
        List.all_cons]

/-- The cost is input-independent precisely BECAUSE this particular
evaluator uses full traversal and no sharing shortcuts. -/
theorem evalCNFCount_cost_input_invariant {n : Nat}
    (φ : CNF n) (x y : Fin n → Bool) :
    (evalCNFCount x φ).2 = (evalCNFCount y φ).2 := by
  rw [evalCNFCount_cost, evalCNFCount_cost]

/-- The number of candidate assignments remains exponential even
though each source-CNF evaluation uses a linear number of AST visits. -/
theorem exhaustiveCNF_full_traversal_budget (n : Nat) (φ : CNF n) :
    Fintype.card (Fin n → Bool) * (φ.length + cnfLiteralCount φ) =
      2 ^ n * (φ.length + cnfLiteralCount φ) := by
  rw [cnf_assignment_count]

end PNPOriginalCNFSyntax
