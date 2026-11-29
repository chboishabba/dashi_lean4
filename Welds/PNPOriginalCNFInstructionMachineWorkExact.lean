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
    simpa using
      (originalCNFProgram_read_count x
        ({} : OriginalCNFMachineState) (compileOriginalCNF φ)).trans
          (by simp [originalCNFCompile_read_charges])
  constructor
  · unfold originalCNFRun originalCNFRunProgram
    simpa using
      (originalCNFProgram_clause_count x
        ({} : OriginalCNFMachineState) (compileOriginalCNF φ)).trans
          (by simp [originalCNFCompile_clause_charges])
  · exact originalCNFRun_step_count φ x

/-- If a raw byte sequence does not canonically encode an actual
original CNF, no evaluation state or cost receipt is manufactured. -/
theorem originalEncodedCNFRun_rejects_malformed (n : Nat)
    (bits : List Bool) (x : Fin n → Bool) :
    originalEncodedCNFRun n bits x = none ↔
      ¬∃ φ : CNF n, encodeCNF φ = bits := by
  unfold originalEncodedCNFRun
  cases h : decodeCNF n bits with
  | none =>
      simp [h]
      intro φ hφ
      have hi : decodeCNF n bits = some φ := by
        rw [← hφ]
        exact decodeCNF_encode φ
      rw [h] at hi
      cases hi
  | some φ =>
      simp [h]
      exact False.elim ((by
        intro hh
        exact hh ⟨φ, decodeCNF_sound n bits φ h⟩) rfl)

end PNPOriginalCNFSyntax
