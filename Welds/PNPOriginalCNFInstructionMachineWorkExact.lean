import Welds.PNPOriginalCNFInstructionMachineSemanticWeldExact

/-!
Section70 exact source-work decomposition for the original compiled
CNF abstract machine. Every read, clause close, and halt is an
explicit instruction. These are interpreter transitions; they are
NOT a claimed cost for a universal Turing machine with bit tapes.
-/
namespace PNPOriginalCNFSyntax
open OriginalCNFInstruction

def originalReadCharge {n : Nat} : OriginalCNFInstruction n → Nat
  | .read _ => 1
  | _ => 0

def originalClauseCharge {n : Nat} : OriginalCNFInstruction n → Nat
  | .closeClause => 1
  | _ => 0

/-- Proves literal-read counter is the exact sum of executed READ
instructions for any arbitrary program and initial machine state. -/
theorem originalCNFProgram_read_count {n : Nat}
    (x : Fin n → Bool)
    (s : OriginalCNFMachineState)
    (program : List (OriginalCNFInstruction n)) :
    (program.foldl (originalCNFStep x) s).literalReads =
      s.literalReads + (program.map originalReadCharge).sum := by
  induction program generalizing s with
  | nil => simp
  | cons op rest ih =>
      have hop :
          (originalCNFStep x s op).literalReads =
            s.literalReads + originalReadCharge op := by
        cases op <;> rfl
      have hh := ih (originalCNFStep x s op)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hh, hop]
      omega

/-- Proves clause-dispatch counter exactly matches actual CLOSE
instructions, including those produced for empty clauses. -/
theorem originalCNFProgram_clause_count {n : Nat}
    (x : Fin n → Bool)
    (s : OriginalCNFMachineState)
    (program : List (OriginalCNFInstruction n)) :
    (program.foldl (originalCNFStep x) s).clauseChecks =
      s.clauseChecks + (program.map originalClauseCharge).sum := by
  induction program generalizing s with
  | nil => simp
  | cons op rest ih =>
      have hop :
          (originalCNFStep x s op).clauseChecks =
            s.clauseChecks + originalClauseCharge op := by
        cases op <;> rfl
      have hh := ih (originalCNFStep x s op)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hh, hop]
      omega

theorem originalCNFCompile_read_charges {n : Nat} (φ : CNF n) :
    ((compileOriginalCNF φ).map originalReadCharge).sum =
      cnfLiteralCount φ := by
  induction φ with
  | nil => simp [compileOriginalCNF, cnfLiteralCount, originalReadCharge]
  | cons c cs ih =>
      have hc :
          ((c.map OriginalCNFInstruction.read).map
            originalReadCharge).sum = c.length := by
        induction c with
        | nil => rfl
        | cons l ls ihc =>
            simp [originalReadCharge, ihc]
      simp only [compileOriginalCNF, List.flatMap_cons,
        List.append_assoc, List.map_append, List.sum_append,
        cnfLiteralCount, List.map_cons, List.sum_cons] at ih ⊢
      simp [originalReadCharge, hc, ih]

theorem originalCNFCompile_clause_charges {n : Nat} (φ : CNF n) :
    ((compileOriginalCNF φ).map originalClauseCharge).sum =
      φ.length := by
  induction φ with
  | nil => simp [compileOriginalCNF, originalClauseCharge]
  | cons c cs ih =>
      have hc :
          ((c.map OriginalCNFInstruction.read).map
            originalClauseCharge).sum = 0 := by
        induction c with
        | nil => rfl
        | cons l ls ihc =>
            simp [originalClauseCharge, ihc]
      simp only [compileOriginalCNF, List.flatMap_cons,
        List.append_assoc, List.map_append, List.sum_append,
        List.length_cons] at ih ⊢
      simp [originalClauseCharge, hc, ih]
      omega

/-- Full interpreter work now has three independent, exact receipts:
literal reads, clause dispatches and total instruction transitions. -/
theorem originalCNFRun_exact_work {n : Nat}
    (φ : CNF n) (x : Fin n → Bool) :
    (originalCNFRun φ x).literalReads = cnfLiteralCount φ ∧
    (originalCNFRun φ x).clauseChecks = φ.length ∧
    (originalCNFRun φ x).instructions =
      cnfLiteralCount φ + φ.length + 1 := by
  constructor
  · unfold originalCNFRun originalCNFRunProgram
    rw [originalCNFProgram_read_count, originalCNFCompile_read_charges]
    rfl
  constructor
  · unfold originalCNFRun originalCNFRunProgram
    rw [originalCNFProgram_clause_count, originalCNFCompile_clause_charges]
    rfl
  · exact originalCNFRun_step_count φ x

/-- Invalid byte input never produces either a semantic answer or
a machine execution receipt: rejection is not UNSAT. -/
theorem originalEncodedCNFRun_rejects_malformed (n : Nat)
    (bits : List Bool) (x : Fin n → Bool) :
    originalEncodedCNFRun n bits x = none ↔
      ¬∃ φ : CNF n, encodeCNF φ = bits := by
  constructor
  · intro h ⟨φ,hbits⟩
    have hp : decodeCNF n bits = some φ := by
      rw [← hbits]
      exact decodeCNF_encode φ
    simp [originalEncodedCNFRun, hp] at h
  · intro h
    cases hd : decodeCNF n bits with
    | none =>
        simp [originalEncodedCNFRun, hd]
    | some φ =>
        exact (h ⟨φ, decodeCNF_sound n bits φ hd⟩).elim

end PNPOriginalCNFSyntax
