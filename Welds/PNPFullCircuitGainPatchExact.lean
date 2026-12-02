-- Attribution: Tseitin definitional CNF; G122 source gain localization;
-- master partial Kleene no-go and literal resource closure owners.
import Mathlib
import Welds.PNPBooleanBallComponentExact

namespace PNPFullCircuitGain

def gateClauses (a b z : Bool) : Bool :=
  (!z || a) && (!z || b) && (z || !a || !b)

theorem gateExact (a b z : Bool) :
    gateClauses a b z = true ↔ z = (a && b) := by
  cases a <;> cases b <;> cases z <;> decide

/-- Pairwise sign constraints for a Horn renaming: each clause pair
has at least one negative literal after the gauge. -/
theorem pairNegative (a b : Bool) :
    (a || b) = true ↔ ¬ (a = false ∧ b = false) := by
  cases a <;> cases b <;> decide

end PNPFullCircuitGain

namespace PNPBoundedGainPatch
open PNPFixedSourceGain

def patch {n : Nat} (fallback : CNF n → Option (Assignment n))
    (F : CNF n) (l : Literal n) (G : CNF n) :
    Option (Assignment n) :=
  if G = F then fallback (F ++ [[l]]) else fallback G

theorem childDifferent {n : Nat} (F : CNF n) (l : Literal n) :
    F ++ [[l]] ≠ F := by
  intro h
  have hlen := congrArg List.length h
  simp at hlen

theorem patchChild {n : Nat} (fallback : CNF n → Option (Assignment n))
    (F : CNF n) (l : Literal n) :
    patch fallback F l (F ++ [[l]]) = fallback (F ++ [[l]]) := by
  simp [patch, childDifferent F l]

theorem childWitnessProjects {n : Nat} (F : CNF n) (l : Literal n)
    (x : Assignment n) (h : Sat (F ++ [[l]]) x) : Sat F x := by
  intro c hc
  exact h c (List.mem_append.mpr (Or.inl hc))

theorem patchSound {n : Nat} (fallback : CNF n → Option (Assignment n))
    (sound : ∀ G x, fallback G = some x → Sat G x)
    (F : CNF n) (l : Literal n) (G : CNF n) (x : Assignment n)
    (h : patch fallback F l G = some x) : Sat G x := by
  by_cases e : G = F
  · subst G
    have hy : fallback (F ++ [[l]]) = some x := by simpa [patch] using h
    exact childWitnessProjects F l x (sound _ x hy)
  · exact sound G x (by simpa [patch,e] using h)

/-- A gain returned inside its own patch clock cannot be genuine. -/
theorem noGainAtPatch {n : Nat} (fallback : CNF n → Option (Assignment n))
    (F : CNF n) (l : Literal n) (x : Assignment n)
    (miss : patch fallback F l F = none)
    (hit : patch fallback F l (F ++ [[l]]) = some x) : False := by
  have a : fallback (F ++ [[l]]) = none := by simpa [patch] using miss
  rw [patchChild, a] at hit
  simp at hit

/-- Repairing one syntax cannot repair two distinct missed sources. -/
theorem patchStillMiss {n : Nat} (fallback : CNF n → Option (Assignment n))
    (F A B : CNF n) (l : Literal n)
    (different : A ≠ B) (a : fallback A = none) (b : fallback B = none)
    (xa xb : Assignment n) (ha : Sat A xa) (hb : Sat B xb) :
    ∃ G x, Sat G x ∧ patch fallback F l G = none := by
  by_cases e : A = F
  · have ne : B ≠ F := by
      intro h
      exact different (e.trans h.symm)
    exact ⟨B,xb,hb,by simp [patch,ne,b]⟩
  · exact ⟨A,xa,ha,by simp [patch,e,a]⟩

/-- For literal tableau closure a deliberately padded quadratic
candidate cannot fit into the very same positive tableau horizon.
This does not cover every succinct or semantic simulation. -/
theorem quadraticClockBarrier (T L : Nat) (positive : 0 < T)
    (length : T ≤ L) (nontrivial : 2 ≤ L) :
    T < L*L := by
  have hmul : 2*L ≤ L*L := Nat.mul_le_mul_right L nontrivial
  have h : L < L*L := by omega
  exact lt_of_le_of_lt length h

end PNPBoundedGainPatch
