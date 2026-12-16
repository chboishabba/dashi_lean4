import Welds.PNPOriginalEncodedCountedExecutionExact

/-!
Section70: concrete source-CNF abstract machine with explicit instruction
trace. This is deliberately NOT a claim about Turing-machine bit cost.

The compiled program is made from the ORIGINAL signed literal CNF.
One instruction reads one original assignment variable; one closes
each clause; one halts. The machine tracks reads, clause dispatches,
instructions, and working truth flags separately. Unlike a semantic
oracle, the state transition is an executable function of its concrete
input instruction and original assignment.
-/
namespace PNPOriginalCNFSyntax

inductive OriginalCNFInstruction (n : Nat)
  | read (l : Literal n)
  | closeClause
  | halt
  deriving DecidableEq, Repr

open OriginalCNFInstruction

/-- Program preserves literal and clause order. Even empty clauses
emit a closeClause instruction, so their falsity is not erased. -/
def compileOriginalCNF {n : Nat} (φ : CNF n) :
    List (OriginalCNFInstruction n) :=
  φ.flatMap (fun c => c.map OriginalCNFInstruction.read ++
    [OriginalCNFInstruction.closeClause]) ++
    [OriginalCNFInstruction.halt]

structure OriginalCNFMachineState where
  clauseHit : Bool := false
  allHit : Bool := true
  literalReads : Nat := 0
  clauseChecks : Nat := 0
  instructions : Nat := 0
  halted : Bool := false
  deriving Repr, DecidableEq

/-- One precise small step. The transition counter is charged even
on the halt instruction. The machine never reads more than one original
literal per read instruction. -/
def originalCNFStep {n : Nat} (x : Fin n → Bool)
    (s : OriginalCNFMachineState) :
    OriginalCNFInstruction n → OriginalCNFMachineState
  | .read l =>
      {s with
        clauseHit := s.clauseHit || evalLiteral l x
        literalReads := s.literalReads + 1
        instructions := s.instructions + 1}
  | .closeClause =>
      {s with
        allHit := s.allHit && s.clauseHit
        clauseHit := false
        clauseChecks := s.clauseChecks + 1
        instructions := s.instructions + 1}
  | .halt =>
      {s with halted := true
        instructions := s.instructions + 1}

def originalCNFRunProgram {n : Nat}
    (x : Fin n → Bool) (program : List (OriginalCNFInstruction n)) :
    OriginalCNFMachineState :=
  program.foldl (originalCNFStep x) {}

def originalCNFRun {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    OriginalCNFMachineState :=
  originalCNFRunProgram x (compileOriginalCNF φ)

/-- A raw canonical byte input is parsed first; invalid bytes have no
machine state receipt and cannot be silently called unsatisfiable. -/
def originalEncodedCNFRun (n : Nat) (bits : List Bool)
    (x : Fin n → Bool) : Option OriginalCNFMachineState :=
  (decodeCNF n bits).map (fun φ => originalCNFRun φ x)

theorem originalEncodedCNFRun_encode {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    originalEncodedCNFRun n (encodeCNF φ) x =
      some (originalCNFRun φ x) := by
  simp [originalEncodedCNFRun, decodeCNF_encode]

/-- Unlike the earlier visitor ledger, these are actual transition
COUNTS in the particular compiled instruction interpreter. -/
theorem originalCNFRunProgram_instruction_count {n : Nat}
    (x : Fin n → Bool) (program : List (OriginalCNFInstruction n)) :
    (originalCNFRunProgram x program).instructions = program.length := by
  unfold originalCNFRunProgram
  have h (s : OriginalCNFMachineState)
      (xs : List (OriginalCNFInstruction n)) :
      (xs.foldl (originalCNFStep x) s).instructions =
        s.instructions + xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons op ops ih =>
        have hop (s : OriginalCNFMachineState) (op : OriginalCNFInstruction n) :
            (originalCNFStep x s op).instructions = s.instructions + 1 := by
          cases op <;> rfl
        simpa [List.foldl, hop, Nat.add_assoc] using
          ih (originalCNFStep x s op)
  simpa using h ({} : OriginalCNFMachineState) program

/-- Exact program length: one literal read per original occurrence,
one clause-close per original clause, one final halt. -/
theorem compileOriginalCNF_length {n : Nat} (φ : CNF n) :
    (compileOriginalCNF φ).length =
      cnfLiteralCount φ + φ.length + 1 := by
  induction φ with
  | nil => simp [compileOriginalCNF, cnfLiteralCount]
  | cons c cs ih =>
      simp only [compileOriginalCNF, List.flatMap_cons,
        List.length_append, List.length_cons, List.length_nil,
        List.length_map, cnfLiteralCount, List.map_cons,
        List.sum_cons] at ih ⊢
      omega

/-- Exact certified work count of THIS explicit machine, including
halt, rather than only the older AST evaluator visit counter. -/
theorem originalCNFRun_step_count {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (originalCNFRun φ x).instructions =
      cnfLiteralCount φ + φ.length + 1 := by
  rw [originalCNFRun, originalCNFRunProgram_instruction_count,
      compileOriginalCNF_length]

/-- The original input encoding has room for all of these compiled
machine instructions. This is an upper bound for this implementation,
not any unrestricted algorithm lower bound. -/
theorem originalCNFRun_steps_le_encoded_bits {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (originalCNFRun φ x).instructions ≤
      (encodeCNF φ).length := by
  rw [originalCNFRun_step_count]
  exact cnf_source_length_pays_visits φ

end PNPOriginalCNFSyntax
