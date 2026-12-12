import Welds.PNPOriginalCNFUnaryBitEncodingExact

/-!
Section64: actual bitstream parser for the existing signed, unary-index
CNF serialization. It consumes List Bool, NOT semantic Formula or a
pre-tokenized list. Every recursive call is fuel-bounded, permitting
malformed streams, out-of-range variable indices and missing end markers
to be rejected rather than conflated with satisfiability.

The inverse proof for arbitrary CNF remains a separate native obligation.
-/
namespace PNPOriginalCNFSyntax

/-- Read one run of positive unary bits, stopping at its first false
delimiter. Return the count and untouched suffix, or reject a missing
terminator. Fuel bounds the recursive scan of hostile input. -/
def readUnary : Nat → List Bool → Option (Nat × List Bool)
  | 0, _ => none
  | _+1, [] => none
  | fuel+1, false :: rest => some (0,rest)
  | fuel+1, true :: rest => do
      let (m, tail) ← readUnary fuel rest
      pure (m+1,tail)

/-- The source literal marker must be true; its next bit is polarity.
The unary index is positive and is decoded back to Fin n, rejecting
an index outside the declared source-variable set. -/
def decodeLiteral (n fuel : Nat) : List Bool → Option (Literal n × List Bool)
  | true :: polarity :: rest => do
      let (unary, tail) ← readUnary fuel rest
      if h : 0 < unary ∧ unary - 1 < n then
        some (⟨⟨unary - 1,h.2⟩,polarity⟩,tail)
      else none
  | _ => none

/-- One clause scan: marker false ends the clause, while true begins
the next literal. The result includes the remainder after the actual
clause separator. -/
def decodeClauseFuel (n : Nat) : Nat → List Bool →
    Option (Clause n × List Bool)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false :: tail => some ([],tail)
  | fuel+1, bits@(true :: _) => do
      let (l,tail) ← decodeLiteral n (fuel+1) bits
      let (ls,remainder) ← decodeClauseFuel n fuel tail
      some (l::ls,remainder)

/-- Read an entire original CNF serialization, preserving empty
clauses. A single final false marker terminates the formula; more
markers can encode empty clauses. The outer recursion decreases fuel
even when an input clause is empty. -/
def decodeCNFFuel (n : Nat) : Nat → List Bool → Option (CNF n)
  | 0, _ => none
  | _+1, [] => none
  | _+1, [false] => some []
  | fuel+1, bits => do
      let (c, tail) ← decodeClauseFuel n (fuel+1) bits
      let cs ← decodeCNFFuel n fuel tail
      some (c::cs)

/-- Canonical parser budget is derived from the ACTUAL bitstream
length and the declared variable bound (which pays the unary-index
proof invariant), rather than external SAT execution claims, not an external target execution oracle. -/
def decodeCNF (n : Nat) (bits : List Bool) : Option (CNF n) :=
  decodeCNFFuel n (bits.length+n+2) bits

theorem decodeCNF_empty (n : Nat) :
    decodeCNF n [false] = some [] := by
  simp [decodeCNF,decodeCNFFuel]

theorem decodeCNF_reject_empty_stream (n : Nat) :
    decodeCNF n [] = none := by
  simp [decodeCNF,decodeCNFFuel]

theorem decodeLiteral_reject_missing_marker (n fuel : Nat)
    (p : Bool) (tail : List Bool) :
    decodeLiteral n fuel (false :: p :: tail) = none := by
  rfl

/-- No blanket round-trip theorem is smuggled in as a hypothesis.
It must be proved against these exact parser definitions, including
empty clauses, variable bound checks and fuel sufficiency. -/
end PNPOriginalCNFSyntax
