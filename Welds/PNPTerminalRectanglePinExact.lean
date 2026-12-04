import Mathlib
import Welds.PNPOptimalOwnerTailGainExact

namespace PNPTerminalRectangle

structure Frame (Q H V : Type) where
  stateOK : Q → Prop
  cellOK : H → V → Prop

def admits {Q H V : Type} (A : Frame Q H V) (s : Q × (H → V)) : Prop :=
  A.stateOK s.1 ∧ ∀ j, A.cellOK j (s.2 j)

def advance {Q H V X : Type} [DecidableEq H]
    (local : Q → V → X → Q × V) (h : H) (x : X) (s : Q × (H → V)) :
    Q × (H → V) :=
  let z := local s.1 (s.2 h) x
  (z.1, fun j => if j = h then z.2 else s.2 j)

/-- At the actual fixed head position, update just the touched cell.
Every input in the admitted rectangle reaches the next product frame. -/
theorem localSound {Q H V X : Type} [DecidableEq H]
    (local : Q → V → X → Q × V) (h : H) (x : X)
    (A B : Frame Q H V) (s : Q × (H → V))
    (on : ∀ q v, A.stateOK q → A.cellOK h v →
       B.stateOK (local q v x).1 ∧ B.cellOK h (local q v x).2)
    (off : ∀ j v, j ≠ h → A.cellOK j v → B.cellOK j v)
    (hs : admits A s) : admits B (advance local h x s) := by
  have u := on s.1 (s.2 h) hs.1 (hs.2 h)
  refine ⟨u.1, ?_⟩
  intro j
  by_cases e : j = h
  · subst j
    simpa [advance] using u.2
  · simpa [advance,e] using off j (s.2 j) e (hs.2 j)

/-- Full time-indexed composition of independently checked local
obligations. Step functions carry actual fixed head/cursor guards. -/
theorem throughFrames {S : Type} (step : Nat → S → S)
    (P : Nat → S → Prop) (start : S)
    (safe : ∀ t s, P t s → P (t+1) (step t s))
    (initial : P 0 start) :
    ∀ t, P t (Nat.rec start (fun i s => step i s) t) := by
  intro t
  induction t with
  | zero => exact initial
  | succ i ih => exact safe i _ ih

end PNPTerminalRectangle

namespace PNPPinBall
open PNPFixedSourceGain

def appendPins {n : Nat} (F : CNF n) (p : List (Literal n)) : CNF n :=
  F ++ p.map (fun l => [l])

theorem forgetPins {n : Nat} (F : CNF n) (p : List (Literal n))
    (x : Assignment n) (h : Sat (appendPins F p) x) : Sat F x := by
  intro c hc
  exact h c (List.mem_append.mpr (Or.inl hc))

/-- All ordered pin strings of exactly d, including repetitions.
Candidate behaviour on equivalent CNF syntax need not agree. -/
def pinWords (n : Nat) : Nat → List (List (Literal n))
  | 0 => [[]]
  | d+1 => (List.finRange n).flatMap fun i =>
    [false,true].flatMap fun b => (pinWords n d).map fun p => (i,b)::p

theorem pinWords_complete {n : Nat} (p : List (Literal n)) :
    p ∈ pinWords n p.length := by
  induction p with
  | nil => simp [pinWords]
  | cons l ls ih =>
    rcases l with ⟨i,b⟩
    simp only [List.length_cons,pinWords,List.mem_flatMap,List.mem_map]
    exact ⟨i, by simp, b, by cases b <;> simp, ls, ih, rfl⟩

def ball (n r : Nat) : List (List (Literal n)) :=
  (List.range (r+1)).flatMap (pinWords n)

theorem ball_complete {n r : Nat} (p : List (Literal n)) (h : p.length ≤ r) :
    p ∈ ball n r := by
  exact List.mem_flatMap.mpr ⟨p.length,List.mem_range.mpr (by omega),pinWords_complete p⟩

def search {n : Nat} (raw : CNF n → Option (Assignment n)) (F : CNF n) :
    List (List (Literal n)) → Option (Assignment n)
  | [] => none
  | p::ps =>
    match run raw (appendPins F p) with
    | some x => some x
    | none => search raw F ps

theorem search_sound {n : Nat} (raw : CNF n → Option (Assignment n)) (F : CNF n)
    (ps : List (List (Literal n))) (x : Assignment n) (h : search raw F ps = some x) :
    Sat F x := by
  induction ps with
  | nil => simp [search] at h
  | cons p ps ih =>
    cases e : run raw (appendPins F p) with
    | none => exact ih (by simpa [search,e] using h)
    | some y =>
      have hy : y = x := Option.some.inj (by simpa [search,e] using h)
      subst y
      exact forgetPins F p x (run_sound raw _ x e)

theorem search_covers {n : Nat} (raw : CNF n → Option (Assignment n)) (F : CNF n)
    (p : List (Literal n)) (x : Assignment n)
    (good : run raw (appendPins F p) = some x)
    (ps : List (List (Literal n))) (hp : p ∈ ps) :
    ∃ y, search raw F ps = some y := by
  induction ps with
  | nil => simp at hp
  | cons a as ih =>
    rcases List.mem_cons.mp hp with e | mem
    · subst a
      exact ⟨x,by simp [search,good]⟩
    · cases h : run raw (appendPins F a) with
      | some y => exact ⟨y,by simp [search,h]⟩
      | none =>
        obtain ⟨y,hy⟩ := ih mem
        exact ⟨y,by simp [search,h,hy]⟩

/-- Failure of the complete bounded neighbourhood forbids a verified
exit of this particular candidate anywhere in that neighbourhood.
It does not forbid a satisfying assignment. -/
theorem missBall {n r : Nat} (raw : CNF n → Option (Assignment n)) (F : CNF n)
    (miss : search raw F (ball n r) = none)
    (p : List (Literal n)) (hp : p.length ≤ r) :
    run raw (appendPins F p) = none := by
  cases e : run raw (appendPins F p) with
  | none => rfl
  | some x =>
    obtain ⟨y,hy⟩ := search_covers raw F p x e (ball n r) (ball_complete p hp)
    rw [miss] at hy
    simp at hy

end PNPPinBall
