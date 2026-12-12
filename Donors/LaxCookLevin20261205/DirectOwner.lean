import Lax429075Proofs.CircuitMachine
import Lax429075Proofs.Encoding
import Lax429075Proofs.Tseitin
import Lax429075.SATHard

/-!
Source-pinned direct-owner audit; separate Lean v4.33.0 toolchain.
Édouard Bonnet, cook-levin 905f2da2698d5b38002676f74632aa716e731389.
This composes actual proof declarations instead of the concept axioms
SATEncoding.correct, TseitinCorrect.correct and SATHard.hardness.
It does NOT assert that the remaining verifier compilation dependency
closure is axiom-free, or that the recipient machine transport is paid.
-/
namespace DashiLaxCookOwner

open Lax429075 Lax429075.CNF Lax429075.Encoding Lax429075.Satisfiability
open Lax429075.Reductions Lax429075Proofs
open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime

theorem encodedSatDirect (F : Formula) :
    encodeCNF F ∈ SAT ↔ CNF.Satisfiable F := by
  change (∃ H, encodeCNF H = encodeCNF F ∧ CNF.Satisfiable H) ↔ CNF.Satisfiable F
  constructor
  · rintro ⟨H, he, hs⟩
    have hh : some H = some F := by
      calc
        some H = decodeCNF (encodeCNF H) := (encoding_roundtrip H).symm
        _ = decodeCNF (encodeCNF F) := congrArg decodeCNF he
        _ = some F := encoding_roundtrip F
    exact Option.some.inj hh ▸ hs
  · intro h
    exact ⟨F, rfl, h⟩

-- Adapt donor tseitin_correct body: directly invoke its actual gate proof
-- instead of the concept-layer GateCorrect.correct axiom.
theorem tseitinDirect (C : Circuits.Circuit) :
    CNF.Satisfiable (Tseitin.encode C) ↔ Circuits.Satisfiable C := by
  have h (ρ : Assignment) : eval (Tseitin.encode C) ρ = Circuits.check C ρ := by
    unfold Tseitin.encode
    rw [eval_append, eval_flatMap]
    simp_rw [gate_correct]
    simp [eval, Literal.eval, Tseitin.positive, Circuits.check]
  simp only [CNF.Satisfiable, Circuits.Satisfiable, h]

theorem satHardDirect (A : Language) : A ∈ NP → ManyOne A SAT := by
  rintro ⟨V, hV, p, hA⟩
  obtain ⟨circuits, htime, hcircuits⟩ := Streaming.circuit_machine V hV p
  refine ⟨fun x => encodeCNF (Tseitin.encode (circuits x)), htime, ?_⟩
  intro x
  rw [encodedSatDirect, tseitinDirect, hcircuits, hA]

#print axioms encodedSatDirect
#print axioms tseitinDirect
#print axioms Streaming.circuit_machine
#print axioms satHardDirect

end DashiLaxCookOwner
