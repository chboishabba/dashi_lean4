import Mathlib
import Welds.PNPFixedSourceGainExact

/-! Cut50 donor: quotient soundness does not imply affordable canonical
reflection. An exact semantic key for even always-inhabited CNFs would
decide original SAT via the guarded equality reduction. No complexity
separation is assumed; the cost consequence is in Section108. -/
namespace PNPGuardedCanonicalReflection
open PNPFixedSourceGain

def guarded {n : Nat} (F : CNF n) : CNF (n+1) :=
  F.map (fun c => (0,false) :: c.map (fun p => (p.1.succ,p.2)))

def guardBase (n : Nat) : CNF (n+1) := [[(0,false)]]

theorem baseSat {n : Nat} (y : Assignment (n+1)) :
    Sat (guardBase n) y ↔ y 0 = false := by
  constructor
  · intro h
    obtain ⟨p,hp,hv⟩ := h [(0,false)] (by simp [guardBase])
    have e : p = (0,false) := by simpa using hp
    subst p
    exact hv
  · intro h c hc
    have e : c = [(0,false)] := by simpa [guardBase] using hc
    subst c
    exact ⟨(0,false),by simp,h⟩

theorem guardedSat {n : Nat} (F : CNF n) (y : Assignment (n+1)) :
    Sat (guarded F) y ↔ y 0 = false ∨ Sat F (fun i => y i.succ) := by
  constructor
  · intro h
    by_cases hy : y 0 = false
    · exact Or.inl hy
    · have ht : y 0 = true := by
        cases he : y 0 <;> simp_all
      right
      intro c hc
      have hm : (0,false) :: c.map (fun p : Literal n => (p.1.succ,p.2)) ∈ guarded F :=
        List.mem_map.mpr ⟨c,hc,rfl⟩
      obtain ⟨p,hp,hv⟩ := h _ hm
      rcases List.mem_cons.mp hp with e | hp
      · subst p
        simp [ht] at hv
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
        exact ⟨l,hl,hv⟩
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    rcases h with h | h
    · exact ⟨(0,false),by simp,h⟩
    · obtain ⟨p,hp,hv⟩ := h d hd
      exact ⟨(p.1.succ,p.2),List.mem_cons.mpr
        (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)),hv⟩

theorem guardedAnchor {n : Nat} (F : CNF n) :
    Sat (guarded F) (fun _ => false) ∧
    Sat (guardBase n) (fun _ => false) :=
  ⟨(guardedSat F _).2 (Or.inl rfl), (baseSat _).2 rfl⟩

theorem guardedReflection {n : Nat} (F : CNF n) :
    (∀ y, Sat (guarded F) y ↔ Sat (guardBase n) y) ↔
      ¬ ∃ x : Assignment n, Sat F x := by
  constructor
  · intro h hs
    obtain ⟨x,hx⟩ := hs
    let y : Assignment (n+1) := Fin.cases true x
    have hy : Sat (guarded F) y := by
      apply (guardedSat F y).2
      right
      simpa [y] using hx
    have e := (baseSat y).1 ((h y).1 hy)
    simp [y] at e
  · intro h y
    rw [guardedSat,baseSat]
    constructor
    · rintro (hf | hx)
      · exact hf
      · exact False.elim (h ⟨_,hx⟩)
    · exact Or.inl

/-- Even an exact key restricted to these easy-anchor inputs has the
original UNSAT decision as a special case. Inhabitation is no escape
from complete semantic reflection. -/
theorem keyReflection {n : Nat} {K : Type}
    (F : CNF n) (key : CNF (n+1) → K)
    (exactKey : key (guarded F) = key (guardBase n) ↔
      ∀ y, Sat (guarded F) y ↔ Sat (guardBase n) y) :
    key (guarded F) = key (guardBase n) ↔
      ¬ ∃ x : Assignment n, Sat F x :=
  exactKey.trans (guardedReflection F)

/-- Sound-only quotient is enough for deleting an OR-frontier duplicate
once a source-preserving lift has been proved. No complete key assumed. -/
theorem soundDedup {R K : Type} (key : R → K) (good : R → Prop)
    (sound : ∀ a b, key a = key b → (good a ↔ good b))
    (a b : R) (e : key a = key b) : (good a ∨ good b) ↔ good a := by
  constructor
  · rintro (ha | hb)
    · exact ha
    · exact (sound a b e).2 hb
  · exact Or.inl

end PNPGuardedCanonicalReflection
