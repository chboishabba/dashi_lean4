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
          simpa [List.replicate_succ, readUnary] using
            congrArg (fun x : Option (Nat × List Bool) =>
              x.map (fun r => (r.1 + 1,r.2)))
              (ih fuel hsmaller)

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

/-- The two-bit prefix cannot be mistaken for a false clause marker.
Malformed signed literals are rejected at their actual first bit. -/
theorem decodeLiteral_false_marker {n fuel : Nat}
    (polarity : Bool) (suffix : List Bool) :
    decodeLiteral n fuel (false :: polarity :: suffix) = none := by
  rfl

end PNPOriginalCNFSyntax
