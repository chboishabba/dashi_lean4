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


/-! CSLib Frontier eb60e0d5, Matthew Doty / Samuel Schlesinger:
ClauseCode.lean and DPLL/Program.lean use zero-based variable indices,
low-bit polarity and length-prefixed clauses. This is the literal
source-side encoding, not a claim that CSLib's word RAM is our tape. -/
namespace PNPOriginalCNFSyntax

def cslibLiteralWord {n : Nat} (l : Literal n) : Nat :=
  2 * l.index.val + l.positive.toNat

def cslibClauseWords {n : Nat} (c : Clause n) : List Nat :=
  c.length :: c.map cslibLiteralWord

def cslibCNFWords {n : Nat} (F : CNF n) : List Nat :=
  n :: F.flatMap cslibClauseWords

def originalBitsToCSLibWords (n : Nat) (bits : List Bool) : Option (List Nat) :=
  (decodeCNF n bits).map cslibCNFWords

theorem originalBitsToCSLibWords_exact {n : Nat} (F : CNF n) :
    originalBitsToCSLibWords n (encodeCNF F) = some (cslibCNFWords F) := by
  simp [originalBitsToCSLibWords, decodeCNF_encode]

theorem cslibLiteralWord_index {n : Nat} (l : Literal n) :
    cslibLiteralWord l / 2 = l.index.val := by
  unfold cslibLiteralWord
  cases h : l.positive <;> simp [h] <;> omega

theorem cslibLiteralWord_sign {n : Nat} (l : Literal n) :
    cslibLiteralWord l % 2 = l.positive.toNat := by
  unfold cslibLiteralWord
  cases h : l.positive <;> simp [h] <;> omega

theorem cslibClauseWords_length {n : Nat} (c : Clause n) :
    (cslibClauseWords c).length = c.length + 1 := by
  simp [cslibClauseWords]

theorem cslibCNFWords_length {n : Nat} (F : CNF n) :
    (cslibCNFWords F).length = 1 + (F.map (fun c => c.length + 1)).sum := by
  unfold cslibCNFWords
  simp only [List.length_cons]
  have h : (F.flatMap cslibClauseWords).length =
      (F.map (fun c => c.length + 1)).sum := by
    induction F with
    | nil => rfl
    | cons c cs ih =>
      simp [List.flatMap_cons, cslibClauseWords_length, ih]
  omega

-- A positive model must satisfy the original literal verifier.
-- No raw negative output is promoted to a refutation.
def receiveCSLibWitness {n : Nat} (F : CNF n) (x : Fin n → Bool) : Option (Fin n → Bool) :=
  if evalCNF F x then some x else none

theorem receiveCSLibWitness_sound {n : Nat} (F : CNF n) (x y : Fin n → Bool)
    (h : receiveCSLibWitness F x = some y) : evalCNF F y = true := by
  unfold receiveCSLibWitness at h
  split at h
  · rename_i hx
    have e := Option.some.inj h
    subst y
    simpa using hx
  · simp at h

#print axioms originalBitsToCSLibWords_exact
#print axioms cslibCNFWords_length
#print axioms receiveCSLibWitness_sound
end PNPOriginalCNFSyntax
