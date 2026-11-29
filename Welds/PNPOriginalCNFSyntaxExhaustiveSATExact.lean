import Welds.PNPOriginalExhaustiveSATUniformBoundaryExact

/-!
Section 60: genuine finite CNF syntax, not an oracle-formula carrier.

The previous Formula n = (Fin n → Bool) → Bool is semantic.
This module gives literal indices, signed polarity, lists of clauses,
and an executable evaluator. The original complete Boolean search
is instantiated on this concrete source grammar. This proves the
correctness of exhaustive search, not polynomial complexity;
enumeration explicitly ranges over 2^n assignments. Uniform syntax
length/encoding, efficient evaluation and machine-step accounting
remain distinct formal resource obligations.
-/
namespace PNPOriginalCNFSyntax
open PNPOriginalExhaustiveSAT

structure Literal (n : Nat) where
  variable : Fin n
  positive : Bool
  deriving DecidableEq, Repr

abbrev Clause (n : Nat) := List (Literal n)
abbrev CNF (n : Nat) := List (Clause n)

def evalLiteral {n : Nat} (l : Literal n) (x : Fin n → Bool) : Bool :=
  if l.positive then x l.variable else !(x l.variable)

def evalClause {n : Nat} (c : Clause n)
    (x : Fin n → Bool) : Bool :=
  c.any (fun l => evalLiteral l x)

def evalCNF {n : Nat} (φ : CNF n)
    (x : Fin n → Bool) : Bool :=
  φ.all (fun c => evalClause c x)

/-- The concrete CNF decision procedure is the original total
finite search instantiated with the actual syntactic evaluator. -/
def decideCNF {n : Nat} (φ : CNF n) : Bool :=
  exhaustiveSAT (evalCNF φ)

/-- For every source CNF syntax tree, decision is equivalent to an
actual satisfying Boolean assignment. No semantic oracle premise. -/
theorem decideCNF_correct {n : Nat} (φ : CNF n) :
    decideCNF φ = true ↔
      ∃ x : Fin n → Bool, evalCNF φ x = true := by
  exact exhaustiveSAT_correct (evalCNF φ)

/-- Unsatisfiability is exact on the original syntax too. -/
theorem decideCNF_unsat {n : Nat} (φ : CNF n) :
    decideCNF φ = false ↔
      ∀ x : Fin n → Bool, evalCNF φ x = false := by
  exact exhaustiveSAT_unsat (evalCNF φ)

/-- Assignment enumeration has precisely 2^n candidates. This is not
a proof of a lower bound against any other SAT decision algorithm. -/
theorem cnf_assignment_count (n : Nat) :
    Fintype.card (Fin n → Bool) = 2 ^ n :=
  all_assignments_count n

/-- Empty conjunction is true on every assignment. -/
theorem empty_cnf_eval {n : Nat} (x : Fin n → Bool) :
    evalCNF ([] : CNF n) x = true := by
  rfl

/-- An empty disjunction is false on every assignment. -/
theorem empty_clause_eval {n : Nat} (x : Fin n → Bool) :
    evalClause ([] : Clause n) x = false := by
  rfl

end PNPOriginalCNFSyntax
