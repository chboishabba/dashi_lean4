import Welds.PNPOriginalCNFBitstreamSoundnessExact

/-!
Section68. One original binary source, one concrete SAT decision.

The input is the actual canonical List Bool encoding of signed CNF
clauses, not an arbitrary semantic Boolean oracle. Invalid source
bitstreams return none. A decoded false result means UNSAT for exactly
that encoded CNF; a decoded true result has an actual assignment.

The source evaluator is exponential enumeration. These statements
show correctness and representation adequacy, NOT a polynomial-time
algorithm or a lower bound against any other algorithm.
-/
namespace PNPOriginalCNFSyntax

/-- Actual bitstream-level decision: reject malformed encoding,
otherwise evaluate the exact typed source CNF by its existing
complete finite exhaustive search. -/
def decideEncodedCNF (n : Nat) (bits : List Bool) : Option Bool :=
  (decodeCNF n bits).map decideCNF

/-- Every canonical encoded input has exactly the source's original
SAT result (no alternative semantics introduced by decoding). -/
theorem decideEncodedCNF_encode {n : Nat} (φ : CNF n) :
    decideEncodedCNF n (encodeCNF φ) = some (decideCNF φ) := by
  simp [decideEncodedCNF, decodeCNF_encode]

/-- True means precisely: the input encodes an actual concrete CNF
whose signed literals are satisfied by an actual Boolean assignment. -/
theorem decideEncodedCNF_true_iff (n : Nat) (bits : List Bool) :
    decideEncodedCNF n bits = some true ↔
      ∃ φ : CNF n, encodeCNF φ = bits ∧
        ∃ x : Fin n → Bool, evalCNF φ x = true := by
  constructor
  · intro h
    cases hd : decodeCNF n bits with
    | none =>
        simp [decideEncodedCNF, hd] at h
    | some φ =>
        have ht : decideCNF φ = true := by
          simpa [decideEncodedCNF, hd] using h
        exact ⟨φ, decodeCNF_sound n bits φ hd,
          (decideCNF_correct φ).mp ht⟩
  · rintro ⟨φ, hbits, hx⟩
    subst bits
    simp [decideEncodedCNF, decodeCNF_encode,
      (decideCNF_correct φ).mpr hx]

/-- False means an actual well-formed encoded CNF with no satisfying
assignment; parser rejection cannot be mistaken for UNSAT. -/
theorem decideEncodedCNF_false_iff (n : Nat) (bits : List Bool) :
    decideEncodedCNF n bits = some false ↔
      ∃ φ : CNF n, encodeCNF φ = bits ∧
        ∀ x : Fin n → Bool, evalCNF φ x = false := by
  constructor
  · intro h
    cases hd : decodeCNF n bits with
    | none =>
        simp [decideEncodedCNF, hd] at h
    | some φ =>
        have ht : decideCNF φ = false := by
          simpa [decideEncodedCNF, hd] using h
        exact ⟨φ, decodeCNF_sound n bits φ hd,
          (decideCNF_unsat φ).mp ht⟩
  · rintro ⟨φ, hbits, hx⟩
    subst bits
    simp [decideEncodedCNF, decodeCNF_encode,
      (decideCNF_unsat φ).mpr hx]

/-- Malformed input has a third, explicit output (none), not false.
The biconditional consumes the actual parser soundness and inverse. -/
theorem decideEncodedCNF_none_iff (n : Nat) (bits : List Bool) :
    decideEncodedCNF n bits = none ↔
      ¬∃ φ : CNF n, encodeCNF φ = bits := by
  constructor
  · intro h ⟨φ, hbits⟩
    subst bits
    simp [decideEncodedCNF_encode] at h
  · intro h
    cases hd : decodeCNF n bits with
    | none =>
        simp [decideEncodedCNF, hd]
    | some φ =>
        exact (h ⟨φ, decodeCNF_sound n bits φ hd⟩).elim

end PNPOriginalCNFSyntax
