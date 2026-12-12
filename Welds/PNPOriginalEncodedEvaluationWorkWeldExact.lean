import Welds.PNPOriginalCNFWholeBitstreamInverseExact

/-!
Section67: exact original CNF representation -> execution accounting.

The source is the SAME signed CNF syntax, canonical serialized bits and
costed full/early evaluators. No new oracle formula is introduced. This
proves the original AST visitor's work is bounded by the source's
literal encoded length, and that decoding the canonical bitstream
preserves the exact SAT decision. It does NOT bound arbitrary machine
time, parsing overhead, sharing, caches or proof search.
-/
namespace PNPOriginalCNFSyntax

/-- One complete full traversal of the concrete source tree performs
no more literal/clause visits than its canonical serialized bit length.
This is an UPPER bound for THIS evaluator, not any SAT lower bound. -/
theorem full_eval_visits_le_encoded_bits {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (evalCNFCount x φ).2 ≤ (encodeCNF φ).length := by
  rw [evalCNFCount_cost]
  have h := cnf_source_length_pays_visits φ
  omega

/-- Early exit is never more expensive than canonical source length;
the same original syntax and original assignments are consumed. -/
theorem early_eval_visits_le_encoded_bits {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (evalCNFEarly x φ).2 ≤ (encodeCNF φ).length := by
  exact (early_le_full_traversal_cost x φ).trans
    (full_eval_visits_le_encoded_bits φ x)

/-- Canonical serialization and genuine bitstream parsing return the
same SAT answer, with the original source formula as witness. -/
theorem original_encoded_sat_decision_weld {n : Nat}
    (φ : CNF n) :
    ∃ decoded : CNF n,
      decodeCNF n (encodeCNF φ) = some decoded ∧
      (decideCNF decoded = true ↔
        ∃ x : Fin n → Bool, evalCNF φ x = true) := by
  refine ⟨φ, decodeCNF_encode φ, ?_⟩
  exact decideCNF_correct φ

/-- Neither early termination nor full traversal changes the
original propositional meaning after canonical bit serialization. -/
theorem original_encoding_early_full_semantics
    {n : Nat} (φ : CNF n) (x : Fin n → Bool) :
    (evalCNFEarly x φ).1 =
      (evalCNFCount x φ).1 ∧
    decodeCNF n (encodeCNF φ) = some φ := by
  exact ⟨early_full_semantic_agreement x φ, decodeCNF_encode φ⟩

end PNPOriginalCNFSyntax
