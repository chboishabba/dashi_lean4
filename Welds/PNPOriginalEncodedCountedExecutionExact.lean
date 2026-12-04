import Welds.PNPOriginalEncodedSATDecisionExact
import Welds.PNPOriginalEncodedEvaluationWorkWeldExact

/-!
Section69 — actual encoded CNF input and counted evaluation receipts.

No new SAT semantics: decodeCNF consumes the ORIGINAL List Bool source;
evalCNFCount and evalCNFEarly are the original Section61/62 interpreters.
The receipts expose evaluation visits *separately* from input length and
parser fuel. Parser fuel is NOT asserted to be executed machine steps.
This is a concrete source-interpreter simulation, not a universal TM
simulation or an unrestricted P versus NP complexity theorem.
-/
namespace PNPOriginalCNFSyntax

/-- A canonical raw encoded CNF is parsed and the decoded source is
evaluated by the existing complete full-traversal interpreter. -/
def evalEncodedCNFCount (n : Nat) (bits : List Bool)
    (x : Fin n → Bool) : Option (Bool × Nat) :=
  (decodeCNF n bits).map (evalCNFCount x)

/-- The same binary source is also accepted by the original adaptive
early-exit evaluator, retaining its real per-assignment visit count. -/
def evalEncodedCNFEarly (n : Nat) (bits : List Bool)
    (x : Fin n → Bool) : Option (Bool × Nat) :=
  (decodeCNF n bits).map (evalCNFEarly x)

theorem evalEncodedCNFCount_encode {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    evalEncodedCNFCount n (encodeCNF φ) x =
      some (evalCNFCount x φ) := by
  simp [evalEncodedCNFCount, decodeCNF_encode]

theorem evalEncodedCNFEarly_encode {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    evalEncodedCNFEarly n (encodeCNF φ) x =
      some (evalCNFEarly x φ) := by
  simp [evalEncodedCNFEarly, decodeCNF_encode]

/-- Every valid full-traversal receipt must have the SAME canonical
bytes and the SAME decoded original formula; no arbitrary receipt
or semantic Boolean-function oracle may be substituted. -/
theorem evalEncodedCNFCount_sound (n : Nat) (bits : List Bool)
    (x : Fin n → Bool) (value : Bool × Nat) :
    evalEncodedCNFCount n bits x = some value ↔
      ∃ φ : CNF n, encodeCNF φ = bits ∧
        value = evalCNFCount x φ := by
  constructor
  · intro h
    cases hd : decodeCNF n bits with
    | none =>
        simp [evalEncodedCNFCount, hd] at h
    | some φ =>
        have hv : value = evalCNFCount x φ := by
          simpa [evalEncodedCNFCount, hd] using h.symm
        exact ⟨φ, decodeCNF_sound n bits φ hd, hv⟩
  · rintro ⟨φ, hbits, rfl⟩
    subst bits
    exact evalEncodedCNFCount_encode φ x

/-- The exact same converse is true of the adaptive run: it cannot
claim acceptance on malformed input or invent a shorter receipt. -/
theorem evalEncodedCNFEarly_sound (n : Nat) (bits : List Bool)
    (x : Fin n → Bool) (value : Bool × Nat) :
    evalEncodedCNFEarly n bits x = some value ↔
      ∃ φ : CNF n, encodeCNF φ = bits ∧
        value = evalCNFEarly x φ := by
  constructor
  · intro h
    cases hd : decodeCNF n bits with
    | none =>
        simp [evalEncodedCNFEarly, hd] at h
    | some φ =>
        have hv : value = evalCNFEarly x φ := by
          simpa [evalEncodedCNFEarly, hd] using h.symm
        exact ⟨φ, decodeCNF_sound n bits φ hd, hv⟩
  · rintro ⟨φ, hbits, rfl⟩
    subst bits
    exact evalEncodedCNFEarly_encode φ x

/-- The source input length bounds evaluation VISITS for every
canonical complete run; parsing and random-access variable lookup
are NOT included in the bound. -/
theorem encoded_full_visit_budget {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (evalCNFCount x φ).2 ≤ (encodeCNF φ).length :=
  full_eval_visits_le_encoded_bits φ x

theorem encoded_early_visit_budget {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (evalCNFEarly x φ).2 ≤ (encodeCNF φ).length :=
  early_eval_visits_le_encoded_bits φ x

/-- Both original interpreters agree on the Boolean answer for one
actual input while preserving their distinct charged visit totals. -/
theorem encoded_evaluators_agree {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (evalCNFEarly x φ).1 = (evalCNFCount x φ).1 ∧
    (evalCNFEarly x φ).2 ≤ (evalCNFCount x φ).2 ∧
    evalEncodedCNFCount n (encodeCNF φ) x =
      some (evalCNFCount x φ) ∧
    evalEncodedCNFEarly n (encodeCNF φ) x =
      some (evalCNFEarly x φ) := by
  exact ⟨early_full_semantic_agreement x φ,
    early_le_full_traversal_cost x φ,
    evalEncodedCNFCount_encode φ x,
    evalEncodedCNFEarly_encode φ x⟩

end PNPOriginalCNFSyntax
