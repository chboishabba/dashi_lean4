import Welds.PNPOriginalCNFUnaryDecoderInverseExact

/-!
Section66 complete original CNF bitstream inverse.

The decoder is the ACTUAL finite List Bool parser, not a semantic
Boolean-function oracle or a list-of-tokens shortcut. The induction
carries the full source clause/literal count and variable-index bound
to discharge both nested recursive fuel obligations. Source-written
proof: native Lean elaboration is a separate mandatory gate.
-/
namespace PNPOriginalCNFSyntax

/-- The original decoder consumes precisely all bits of a source CNF.
Its outer recursion spends one fuel unit per clause; the inner decoder
is paid by source literal count plus the declared Fin n bound. -/
theorem decodeCNFFuel_encode {n : Nat}
    (φ : CNF n) (fuel : Nat)
    (hf : cnfLiteralCount φ + φ.length + n + 1 < fuel) :
    decodeCNFFuel n fuel (encodeCNF φ) = some φ := by
  induction φ generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ f =>
          simp [encodeCNF, decodeCNFFuel]
  | cons c cs ih =>
      cases fuel with
      | zero => omega
      | succ f =>
          have hc :
              c.length + n + 1 < f + 1 := by
            simp only [cnfLiteralCount, List.map_cons,
              List.sum_cons, List.length_cons] at hf
            omega
          have hcs :
              cnfLiteralCount cs + cs.length + n + 1 < f := by
            simp only [cnfLiteralCount, List.map_cons,
              List.sum_cons, List.length_cons] at hf ⊢
            omega
          have hclause :=
            decodeClauseFuel_encode c (encodeCNF cs) (f+1) hc
          have htail := ih f hcs
          simpa [encodeCNF, List.flatMap_cons, List.append_assoc,
            decodeCNFFuel, hclause, htail]

/-- Source encoding length dominates the number of literal visits
and clause dispatches, with the end-of-CNF marker counted exactly. -/
theorem cnf_source_length_pays_visits {n : Nat} (φ : CNF n) :
    cnfLiteralCount φ + φ.length + 1 ≤ (encodeCNF φ).length := by
  induction φ with
  | nil =>
      simp [encodeCNF,cnfLiteralCount]
  | cons c cs ih =>
      have hclause : c.length ≤ (encodeClause c).length - 1 := by
        rw [clause_encoding_length]
        induction c with
        | nil => simp
        | cons l ls ihl =>
            simp only [List.map_cons,List.sum_cons,List.length_cons]
            have hh : 1 ≤ l.index.val + 4 := by omega
            omega
      simp only [cnfLiteralCount,List.map_cons,List.sum_cons,
        List.length_cons] at ih ⊢
      simp only [encodeCNF,List.flatMap_cons,List.length_append] at ih ⊢
      omega

/-- Full roundtrip on EVERY well-formed original CNF syntax tree.
No assumptions about formula satisfiability, output truth or
independent decoders. Malformed-stream rejection is separate. -/
theorem decodeCNF_encode {n : Nat} (φ : CNF n) :
    decodeCNF n (encodeCNF φ) = some φ := by
  unfold decodeCNF
  apply decodeCNFFuel_encode
  have h := cnf_source_length_pays_visits φ
  omega

/-- The decoder is injective on original canonical CNF encodings,
even for empty clauses and arbitrary signed literals. -/
theorem encodeCNF_injective {n : Nat} :
    Function.Injective (encodeCNF (n := n)) := by
  intro φ ψ h
  have hh := congrArg (decodeCNF n) h
  rw [decodeCNF_encode, decodeCNF_encode] at hh
  exact Option.some.inj hh

end PNPOriginalCNFSyntax
