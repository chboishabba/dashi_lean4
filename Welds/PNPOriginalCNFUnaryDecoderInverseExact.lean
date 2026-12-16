import Welds.PNPOriginalCNFBitstreamDecoderExact

/-!
Section65: the first exact inverse lemmas for the ACTUAL bitstream
decoder (not a token-list reinterpretation). The unary source run
preserves the untouched suffix. The literal source consumes exactly
its own encoding, retaining sign and Fin n variable bounds.

The mutually nested clause/CNF fuel accounting is a separate lemma;
no unjustified whole-formula roundtrip theorem is assumed.
-/
namespace PNPOriginalCNFSyntax

/-- A unary source run followed by its explicit false delimiter is
accepted with exact remaining suffix whenever fuel exceeds the run.
This is independent of surrounding formula syntax. -/
theorem readUnary_encoded_run (m fuel : Nat)
    (suffix : List Bool) (hf : m < fuel) :
    readUnary fuel (List.replicate m true ++ false :: suffix) =
      some (m,suffix) := by
  induction m generalizing fuel with
  | zero =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [readUnary]
  | succ m ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hsmaller : m < fuel := by omega
          simp [List.replicate_succ, readUnary, ih fuel hsmaller]

/-- The original signed-literal bit sequence has no semantic-oracle
gap: parsing exactly one encoded literal returns that SAME literal
and consumes no suffix bits. -/
theorem decodeLiteral_encode {n fuel : Nat}
    (l : Literal n) (suffix : List Bool)
    (hf : l.index.val + 1 < fuel) :
    decodeLiteral n fuel (encodeLiteral l ++ suffix) =
      some (l,suffix) := by
  have hu := readUnary_encoded_run (l.index.val+1) fuel suffix hf
  have hi : (l.index.val+1)-1 < n := by
    simpa using l.index.isLt
  simp [decodeLiteral, encodeLiteral, hu, hi,
    Nat.add_sub_cancel, Literal.mk.injEq, Fin.ext_iff]

/-- One whole source CLAUSE is recovered exactly with unchanged trailing
bits. Fuel explicitly pays every recursive literal visit plus the
largest possible unary index. The stronger fuel invariant is needed
for the next complete-CNF induction. -/
theorem decodeClauseFuel_encode {n : Nat}
    (c : Clause n) (suffix : List Bool) (fuel : Nat)
    (hf : c.length + n + 1 < fuel) :
    decodeClauseFuel n fuel (encodeClause c ++ suffix) =
      some (c,suffix) := by
  induction c generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [encodeClause, decodeClauseFuel]
  | cons l ls ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hindex : l.index.val+1 < fuel+1 := by
            have hi := l.index.isLt
            simp only [List.length_cons] at hf
            omega
          have hrest : ls.length+n+1 < fuel := by
            simp only [List.length_cons] at hf
            omega
          have hl := decodeLiteral_encode l
            (encodeClause ls ++ suffix) (fuel+1) hindex
          have ht := ih fuel hrest
          simpa [encodeClause, List.flatMap_cons,
            List.append_assoc, decodeClauseFuel, hl, ht]

/-- The two-bit prefix cannot be mistaken for a false clause marker.
Malformed signed literals are rejected at their actual first bit. -/
theorem decodeLiteral_false_marker {n fuel : Nat}
    (polarity : Bool) (suffix : List Bool) :
    decodeLiteral n fuel (false :: polarity :: suffix) = none := by
  rfl

end PNPOriginalCNFSyntax
