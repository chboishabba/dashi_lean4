import Welds.PNPOriginalCNFEarlyExitCostComparisonExact

/-!
Section 63 — original CNF syntax to concrete finite Boolean code words.

Unlike a semantic predicate oracle, this codec emits a literal marker
and an explicit index payload for each source literal. Each clause is
delimited by a zero marker and a final zero denotes end-of-formula.
We intentionally use a UNARY variable index so the exact emitted
source length is easy to account for and no compressed-index cost is
silently assumed. The emitted stream is not yet a proven injective
parser (literal index zero and separator ambiguity must be excluded
by a separate typed decoding argument); it is a witnessed concrete
execution input, not a uniform polynomial-time machine proof.
-/
namespace PNPOriginalCNFSyntax

/-- A signed literal has a marker 1, sign bit, unary index and a
terminating zero. The marker distinguishes literal start from
a clause separator; the 2 following bits ensure a parseable field. -/
def encodeLiteral {n : Nat} (l : Literal n) : List Bool :=
  [true, l.positive] ++
    List.replicate (l.index.val + 1) true ++ [false]

def encodeClause {n : Nat} (c : Clause n) : List Bool :=
  c.flatMap encodeLiteral ++ [false]

def encodeCNF {n : Nat} (φ : CNF n) : List Bool :=
  φ.flatMap encodeClause ++ [false]

theorem literal_encoding_length {n : Nat} (l : Literal n) :
    (encodeLiteral l).length = l.index.val + 4 := by
  simp [encodeLiteral]

theorem clause_encoding_length {n : Nat} (c : Clause n) :
    (encodeClause c).length =
      (c.map (fun l => l.index.val + 4)).sum + 1 := by
  induction c with
  | nil => simp [encodeClause]
  | cons l ls ih =>
      simp [encodeClause, List.flatMap_cons, ih,
        literal_encoding_length, List.length_append]
      omega

/-- The total bit length charges every literal, every unary index,
each clause delimiter and one end-of-CNF marker. -/
def sourceBitBudget {n : Nat} (φ : CNF n) : Nat :=
  ((φ.map (fun c => (c.map (fun l => l.index.val + 4)).sum + 1)).sum) + 1

theorem cnf_encoding_length {n : Nat} (φ : CNF n) :
    (encodeCNF φ).length = sourceBitBudget φ := by
  induction φ with
  | nil => simp [encodeCNF, sourceBitBudget]
  | cons c cs ih =>
      simp [encodeCNF, sourceBitBudget, List.flatMap_cons,
        clause_encoding_length, ih, List.length_append]
      omega

/-- The literal grammar is finite, and its concrete code length is
bounded by (n+3) bits per literal plus each clause/end marker.
The bound does NOT imply a running-time lower bound for SAT. -/
theorem cnf_encoding_length_bound {n : Nat} (φ : CNF n) :
    (encodeCNF φ).length ≤
      (n+3) * cnfLiteralCount φ + φ.length + 1 := by
  rw [cnf_encoding_length]
  induction φ with
  | nil => simp [sourceBitBudget, cnfLiteralCount]
  | cons c cs ih =>
      simp only [sourceBitBudget, cnfLiteralCount, List.map_cons,
        List.sum_cons, List.length_cons]
      have hl (l : Literal n) : l.index.val + 4 ≤ n + 3 := by
        omega
      have hc : (c.map (fun l => l.index.val + 4)).sum ≤
          (n+3) * c.length := by
        calc
          _ ≤ (c.map (fun _ => n+3)).sum :=
            List.sum_le_sum (by
              intro x hx
              obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
              exact hl l)
          _ = _ := by simp [List.map_const]
      omega

end PNPOriginalCNFSyntax
