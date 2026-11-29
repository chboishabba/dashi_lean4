import Welds.PNPOriginalCNFCostedEvaluationExact

/-!
Section62 original CNF: a second, adaptive early-exit evaluator with
genuinely charged visits. This is a countercontrol to the full-scan
cost used in Section61. Both run on the SAME syntax and assignments.

All saved work is local to this evaluator; no general machine lower
bound or sharing model is claimed.
-/
namespace PNPOriginalCNFSyntax

/-- Short circuit a clause when its first true literal is found.
The visit count charges every inspected signed literal, including
the successful last inspected literal. -/
def evalClauseEarly {n : Nat} (x : Fin n → Bool) :
    Clause n → Bool × Nat
  | [] => (false, 0)
  | l :: ls =>
      if evalLiteral l x then (true, 1)
      else
        let r := evalClauseEarly x ls
        (r.1, r.2 + 1)

theorem evalClauseEarly_value {n : Nat}
    (x : Fin n → Bool) (c : Clause n) :
    (evalClauseEarly x c).1 = evalClause c x := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      by_cases h : evalLiteral l x = true
      · simp [evalClauseEarly, evalClause, h]
      · have hf : evalLiteral l x = false := Bool.eq_false_iff.mpr h
        simp [evalClauseEarly, evalClause, hf, ih]

theorem evalClauseEarly_cost_le {n : Nat}
    (x : Fin n → Bool) (c : Clause n) :
    (evalClauseEarly x c).2 ≤ c.length := by
  induction c with
  | nil => simp [evalClauseEarly]
  | cons l ls ih =>
      by_cases h : evalLiteral l x = true
      · simp [evalClauseEarly, h]
      · have hf : evalLiteral l x = false := Bool.eq_false_iff.mpr h
        simp [evalClauseEarly, hf]
        omega

/-- Successful first literal avoids all later reads on this actual
run, even when the clause has arbitrary length. -/
theorem evalClauseEarly_first_hit {n : Nat}
    (x : Fin n → Bool) (l : Literal n) (ls : Clause n)
    (h : evalLiteral l x = true) :
    evalClauseEarly x (l :: ls) = (true, 1) := by
  simp [evalClauseEarly, h]

/-- Early-exit CNF evaluation: stop on the first false clause. -/
def evalCNFEarly {n : Nat} (x : Fin n → Bool) :
    CNF n → Bool × Nat
  | [] => (true, 0)
  | c :: cs =>
      let r := evalClauseEarly x c
      if r.1 then
        let s := evalCNFEarly x cs
        (s.1, r.2 + s.2 + 1)
      else (false, r.2 + 1)

theorem evalCNFEarly_value {n : Nat}
    (x : Fin n → Bool) (φ : CNF n) :
    (evalCNFEarly x φ).1 = evalCNF φ x := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
      have hc := evalClauseEarly_value x c
      cases h : (evalClauseEarly x c).1
      · have he : evalClause c x = false := by simpa [h] using hc.symm
        simp [evalCNFEarly, evalCNF, h, he]
      · have he : evalClause c x = true := by simpa [h] using hc.symm
        simp [evalCNFEarly, evalCNF, h, he, ih]

theorem evalCNFEarly_cost_le {n : Nat}
    (x : Fin n → Bool) (φ : CNF n) :
    (evalCNFEarly x φ).2 ≤
      φ.length + cnfLiteralCount φ := by
  induction φ with
  | nil => simp [evalCNFEarly, cnfLiteralCount]
  | cons c cs ih =>
      have hc := evalClauseEarly_cost_le x c
      cases h : (evalClauseEarly x c).1
      · simp [evalCNFEarly, h, cnfLiteralCount]
        omega
      · simp [evalCNFEarly, h, cnfLiteralCount]
        omega

/-- A false first clause suppresses all later clause dispatches
in this algorithm (unlike the original full-traversal ledger). -/
theorem evalCNFEarly_first_reject {n : Nat}
    (x : Fin n → Bool) (c : Clause n) (cs : CNF n)
    (h : (evalClauseEarly x c).1 = false) :
    evalCNFEarly x (c :: cs) =
      (false, (evalClauseEarly x c).2 + 1) := by
  simp [evalCNFEarly, h]

/-- The new and old evaluators return IDENTICAL Boolean truth on the
original syntactic CNF while their actual charged costs may differ. -/
theorem early_full_semantic_agreement {n : Nat}
    (x : Fin n → Bool) (φ : CNF n) :
    (evalCNFEarly x φ).1 = (evalCNFCount x φ).1 := by
  rw [evalCNFEarly_value, evalCNFCount_value]

theorem early_le_full_traversal_cost {n : Nat}
    (x : Fin n → Bool) (φ : CNF n) :
    (evalCNFEarly x φ).2 ≤ (evalCNFCount x φ).2 := by
  rw [evalCNFCount_cost]
  exact evalCNFEarly_cost_le x φ

end PNPOriginalCNFSyntax
