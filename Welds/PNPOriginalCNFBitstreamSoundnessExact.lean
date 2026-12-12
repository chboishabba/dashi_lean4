import Welds.PNPOriginalCNFWholeBitstreamInverseExact

/-!
Section68. Reverse-solve the ACTUAL decoder, rather than assume
canonicality from the successful encoding direction.

A successful parser trace must account for every bit of the input,
including the unary index delimiter, clause terminator, and final CNF
terminator. The proofs retain the original Fin n index and polarity.
This is independent of satisfiability or evaluator complexity.
-/
namespace PNPOriginalCNFSyntax

/-- An accepted unary run has exactly the consumed original prefix.
This converse of readUnary_encoded_run preserves arbitrary suffix. -/
theorem readUnary_sound (fuel : Nat) (bits : List Bool)
    (m : Nat) (tail : List Bool)
    (h : readUnary fuel bits = some (m,tail)) :
    bits = List.replicate m true ++ false :: tail := by
  induction fuel generalizing bits m tail with
  | zero =>
      simp [readUnary] at h
  | succ fuel ih =>
      cases bits with
      | nil =>
          simp [readUnary] at h
      | cons bit rest =>
          cases bit with
          | false =>
              have hh : (0,rest) = (m,tail) := by
                exact Option.some.inj (by simpa [readUnary] using h)
              have hm : m = 0 := (congrArg Prod.fst hh).symm
              have ht : tail = rest := (congrArg Prod.snd hh).symm
              subst m
              subst tail
              rfl
          | true =>
              cases hr : readUnary fuel rest with
              | none =>
                  simp [readUnary, hr] at h
              | some pair =>
                  obtain ⟨m',tail'⟩ := pair
                  have hh : (m'+1,tail') = (m,tail) := by
                    exact Option.some.inj (by simpa [readUnary, hr] using h)
                  have hm : m = m'+1 := (congrArg Prod.fst hh).symm
                  have ht : tail = tail' := (congrArg Prod.snd hh).symm
                  subst m
                  subst tail
                  have hs := ih rest m' tail' hr
                  simp [hs, List.replicate_succ]

/-- Successful signed-literal decoding reconstructs precisely the
original typed literal prefix and leaves the suffix untouched. -/
theorem decodeLiteral_sound {n fuel : Nat}
    (bits : List Bool) (l : Literal n) (tail : List Bool)
    (h : decodeLiteral n fuel bits = some (l,tail)) :
    bits = encodeLiteral l ++ tail := by
  cases bits with
  | nil =>
      simp [decodeLiteral] at h
  | cons marker rest =>
      cases marker with
      | false =>
          simp [decodeLiteral] at h
      | true =>
          cases rest with
          | nil =>
              simp [decodeLiteral] at h
          | cons polarity unaryBits =>
              cases hr : readUnary fuel unaryBits with
              | none =>
                  simp [decodeLiteral, hr] at h
              | some pair =>
                  obtain ⟨count,suffix⟩ := pair
                  by_cases hv : 0 < count ∧ count - 1 < n
                  · have hh :
                        (⟨⟨count-1,hv.2⟩,polarity⟩ : Literal n, suffix) =
                          (l,tail) := by
                      exact Option.some.inj
                        (by simpa [decodeLiteral, hr, hv] using h)
                    have hl : l = ⟨⟨count-1,hv.2⟩,polarity⟩ :=
                      (congrArg Prod.fst hh).symm
                    have ht : tail = suffix :=
                      (congrArg Prod.snd hh).symm
                    subst l
                    subst tail
                    have hs := readUnary_sound fuel unaryBits count suffix hr
                    simp [encodeLiteral, hs, Nat.sub_add_cancel hv.1]
                  · simp [decodeLiteral, hr, hv] at h

/-- Clause-level parsing soundness: no consumed bit can be lost or
silently promoted into a fabricated signed literal. -/
theorem decodeClauseFuel_sound (n : Nat) (fuel : Nat)
    (bits : List Bool) (c : Clause n) (tail : List Bool)
    (h : decodeClauseFuel n fuel bits = some (c,tail)) :
    bits = encodeClause c ++ tail := by
  induction fuel generalizing bits c tail with
  | zero =>
      simp [decodeClauseFuel] at h
  | succ fuel ih =>
      cases bits with
      | nil =>
          simp [decodeClauseFuel] at h
      | cons marker rest =>
          cases marker with
          | false =>
              have hh : (([] : Clause n),rest) = (c,tail) := by
                exact Option.some.inj
                  (by simpa [decodeClauseFuel] using h)
              have hc : c = [] := (congrArg Prod.fst hh).symm
              have ht : tail = rest := (congrArg Prod.snd hh).symm
              subst c
              subst tail
              rfl
          | true =>
              cases hl : decodeLiteral n (fuel+1) (true::rest) with
              | none =>
                  simp [decodeClauseFuel, hl] at h
              | some pair =>
                  obtain ⟨lit,remaining⟩ := pair
                  cases htail : decodeClauseFuel n fuel remaining with
                  | none =>
                      simp [decodeClauseFuel, hl, htail] at h
                  | some next =>
                      obtain ⟨cs,suffix⟩ := next
                      have hh : ((lit::cs : Clause n),suffix) = (c,tail) := by
                        exact Option.some.inj
                          (by simpa [decodeClauseFuel, hl, htail] using h)
                      have hc : c = lit::cs := (congrArg Prod.fst hh).symm
                      have ht : tail = suffix := (congrArg Prod.snd hh).symm
                      subst c
                      subst tail
                      have hbits :=
                        decodeLiteral_sound (true::rest) lit remaining hl
                      have hcs := ih remaining cs suffix htail
                      simp [encodeClause, List.flatMap_cons,
                        hbits, hcs, List.append_assoc]

/-- Every accepted WHOLE bitstream is exactly canonical syntax.
Together with Section66 decodeCNF_encode, this makes the source
parser an actual partial inverse rather than a mere recognizer. -/
theorem decodeCNFFuel_sound (n : Nat) (fuel : Nat)
    (bits : List Bool) (φ : CNF n)
    (h : decodeCNFFuel n fuel bits = some φ) :
    bits = encodeCNF φ := by
  induction fuel generalizing bits φ with
  | zero =>
      simp [decodeCNFFuel] at h
  | succ fuel ih =>
      by_cases hlast : bits = [false]
      · subst bits
        have hh : φ = [] := by
          have ht : some ([] : CNF n) = some φ := by
            simpa [decodeCNFFuel] using h
          exact Option.some.inj ht |>.symm
        subst φ
        rfl
      · cases hc : decodeClauseFuel n (fuel+1) bits with
        | none =>
            simp [decodeCNFFuel, hlast, hc] at h
        | some pair =>
            obtain ⟨clause,remaining⟩ := pair
            cases ht : decodeCNFFuel n fuel remaining with
            | none =>
                simp [decodeCNFFuel, hlast, hc, ht] at h
            | some cs =>
                have hpair : clause::cs = φ := by
                  exact Option.some.inj
                    (by simpa [decodeCNFFuel, hlast, hc, ht] using h)
                subst φ
                have hclause :=
                  decodeClauseFuel_sound n (fuel+1) bits clause remaining hc
                have hrest := ih remaining cs ht
                simp [encodeCNF, List.flatMap_cons,
                  hclause, hrest, List.append_assoc]

theorem decodeCNF_sound (n : Nat) (bits : List Bool)
    (φ : CNF n) (h : decodeCNF n bits = some φ) :
    encodeCNF φ = bits := by
  exact (decodeCNFFuel_sound n (bits.length+n+2) bits φ h).symm

/-- Bi-implication on the exact encoded domain, with no semantically
equivalent but distinct input syntax silently identified. -/
theorem decodeCNF_iff_canonical (n : Nat) (bits : List Bool)
    (φ : CNF n) :
    decodeCNF n bits = some φ ↔ encodeCNF φ = bits := by
  constructor
  · exact decodeCNF_sound n bits φ
  · intro h
    rw [← h]
    exact decodeCNF_encode φ

end PNPOriginalCNFSyntax
