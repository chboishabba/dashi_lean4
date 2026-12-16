import Welds.PNPOriginalCNFInstructionMachineExact

/-!
Section70 correctness weld for the ORIGINAL concrete machine.
Unlike a separate predicate oracle or arbitrary arbitrary state trace,
this simulation starts at the exact initial state, reads the original
Fin n variables, closes each source clause, and halts.

The formal interpretation of instructions is a deliberately simple
abstract-register model. Cost in actual bit-level TM transitions,
workspace and random-access assignment lookups remains OPEN.
-/
namespace PNPOriginalCNFSyntax

open OriginalCNFInstruction

private theorem originalMachineReadBlock_allHit {n : Nat}
    (x : Fin n → Bool) (c : Clause n)
    (s : OriginalCNFMachineState) :
    ((c.map OriginalCNFInstruction.read).foldl
      (originalCNFStep x) s).allHit = s.allHit := by
  induction c generalizing s with
  | nil => rfl
  | cons l ls ih =>
      simpa [List.map_cons, List.foldl_cons, originalCNFStep] using
        ih (originalCNFStep x s (.read l))

private theorem originalMachineReadBlock_clauseHit {n : Nat}
    (x : Fin n → Bool) (c : Clause n)
    (s : OriginalCNFMachineState) :
    ((c.map OriginalCNFInstruction.read).foldl
      (originalCNFStep x) s).clauseHit =
        s.clauseHit || evalClause c x := by
  induction c generalizing s with
  | nil => simp [evalClause]
  | cons l ls ih =>
      have hh := ih (originalCNFStep x s (.read l))
      simpa [List.map_cons, List.foldl_cons,
        originalCNFStep, evalClause, Bool.or_assoc] using hh

private theorem originalMachineCloseBlock_allHit {n : Nat}
    (x : Fin n → Bool) (c : Clause n)
    (s : OriginalCNFMachineState) :
    ((c.map OriginalCNFInstruction.read ++
      [.closeClause]).foldl (originalCNFStep x) s).allHit =
        s.allHit && (s.clauseHit || evalClause c x) := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [originalCNFStep, originalMachineReadBlock_allHit,
    originalMachineReadBlock_clauseHit]

private theorem originalMachineCloseBlock_clauseHit {n : Nat}
    (x : Fin n → Bool) (c : Clause n)
    (s : OriginalCNFMachineState) :
    ((c.map OriginalCNFInstruction.read ++
      [.closeClause]).foldl (originalCNFStep x) s).clauseHit =
        false := by
  simp [List.foldl_append, originalCNFStep]

/-- The complete compiled program preserves the ORIGINAL CNF Boolean
semantics, even with empty clauses, contradictory signed literals,
and repeated occurrences. -/
theorem originalCNFRun_semantics {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (originalCNFRun φ x).allHit = evalCNF φ x := by
  have hblocks (cs : CNF n) (s : OriginalCNFMachineState)
      (hfalse : s.clauseHit = false) :
      ((cs.flatMap (fun c =>
        c.map OriginalCNFInstruction.read ++
          [.closeClause])).foldl (originalCNFStep x) s).allHit =
        s.allHit && evalCNF cs x := by
    induction cs generalizing s with
    | nil =>
        simp [evalCNF]
    | cons c cs ih =>
        let next := (c.map OriginalCNFInstruction.read ++
          [.closeClause]).foldl (originalCNFStep x) s
        have hn : next.clauseHit = false := by
          exact originalMachineCloseBlock_clauseHit x c s
        have hrec := ih next hn
        have hc := originalMachineCloseBlock_allHit x c s
        simp only [List.flatMap_cons, List.foldl_append, evalCNF,
          List.all_cons]
        change ((cs.flatMap (fun c =>
          c.map OriginalCNFInstruction.read ++
          [.closeClause])).foldl (originalCNFStep x) next).allHit =
            s.allHit && (evalClause c x && evalCNF cs x)
        rw [hrec, hc]
        simp [next, Bool.and_assoc]
  unfold originalCNFRun originalCNFRunProgram compileOriginalCNF
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h := hblocks φ ({} : OriginalCNFMachineState) rfl
  simpa [originalCNFStep] using h

/-- The compiled instruction machine also has an explicit HALT,
not merely a Boolean result with an unspecified execution clock. -/
theorem originalCNFRun_halted {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (originalCNFRun φ x).halted = true := by
  unfold originalCNFRun originalCNFRunProgram compileOriginalCNF
  simp [List.foldl_append, originalCNFStep]

/-- Every accepted canonical raw input retains the SAME original
Boolean value, with its complete literal/branch control transcript. -/
theorem originalEncodedCNFRun_semantics {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    ∃ state : OriginalCNFMachineState,
      originalEncodedCNFRun n (encodeCNF φ) x = some state ∧
      state.allHit = evalCNF φ x ∧
      state.halted = true ∧
      state.instructions = cnfLiteralCount φ + φ.length + 1 := by
  refine ⟨originalCNFRun φ x,
    originalEncodedCNFRun_encode φ x,
    originalCNFRun_semantics φ x,
    originalCNFRun_halted φ x,
    originalCNFRun_step_count φ x⟩

end PNPOriginalCNFSyntax
