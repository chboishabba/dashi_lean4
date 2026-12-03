import Mathlib
import Welds.PNPFixedSourceGainExact
import Welds.PNPCostedFrontierClosureExact
import Welds.PNPWitnessDominanceExact

namespace PNPTetrationalDemand
open PNPFixedSourceGain

def Level : Nat → Type
  | 0 => Unit
  | h+1 => Level h → Fin 9

def anchor : (h : Nat) → Level h
  | 0 => ()
  | h+1 => fun _ => 0

def liftDigit (h : Nat) (d : Fin 9) : Level (h+1) := fun _ => d
def readDigit (h : Nat) (f : Level (h+1)) : Fin 9 := f (anchor h)

theorem digitRoundtrip (h : Nat) (d : Fin 9) :
    readDigit h (liftDigit h d) = d := rfl

-- An explicit address chart, with no implicit search or full enumeration.
def pull {n : Nat} {I : Type} (F : CNF n)
    (decode : I → Assignment n) (i : I) : Bool := eval F (decode i)

theorem sourceRecovery {n : Nat} {I : Type} (F : CNF n)
    (decode : I → Assignment n) (encode : Assignment n → I)
    (rt : ∀ x, decode (encode x) = x) :
    (∃ i, pull F decode i = true) ↔ ∃ x, Sat F x := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨decode i, (eval_exact F _).1 hi⟩
  · rintro ⟨x,hx⟩
    refine ⟨encode x, ?_⟩
    unfold pull
    rw [rt x]
    exact (eval_exact F x).2 hx

theorem sourceHit {n : Nat} {I : Type} (F : CNF n)
    (decode : I → Assignment n) (i : I)
    (hi : pull F decode i = true) :
    PNPCostedFrontierClosure.Live (Sat F) [decode i] :=
  ⟨decode i, by simp, (eval_exact F _).1 hi⟩

-- Sparse default-true predicate: a finite exception list E and more
-- distinct candidate addresses than entries in E give an actual hit.
theorem sparseHit {I : Type} [DecidableEq I] (p : I → Bool)
    (E C : Finset I) (h : E.card < C.card)
    (outside : ∀ i, i ∉ E → p i = true) :
    ∃ i ∈ C, p i = true := by
  by_contra hn
  push_neg at hn
  have sub : C ⊆ E := by
    intro i hi
    by_contra he
    exact hn i hi (outside i he)
  exact (not_lt_of_ge (Finset.card_le_card sub)) h

theorem sparseSourceHit {n : Nat} {I : Type} [DecidableEq I]
    (F : CNF n) (decode : I → Assignment n) (E C : Finset I)
    (h : E.card < C.card)
    (outside : ∀ i, i ∉ E → pull F decode i = true) :
    ∃ x, Sat F x := by
  obtain ⟨i,_,hi⟩ := sparseHit (pull F decode) E C h outside
  exact ⟨decode i, (eval_exact F _).1 hi⟩

-- A missed singleton collides with zero on every queried address.
def point {I : Type} [DecidableEq I] (a : I) (i : I) : Bool :=
  decide (i = a)

theorem missedSingleton {I : Type} [DecidableEq I] (a : I)
    (qs : List I) (h : a ∉ qs) :
    qs.map (point a) = qs.map (fun _ => false) := by
  induction qs with
  | nil => rfl
  | cons i is ih =>
    have he : i ≠ a := by
      intro e
      subst i
      exact h (by simp)
    have ht : a ∉ is := fun hm => h (by simp [hm])
    simp [point, he, ih ht]

theorem pointInhabited {I : Type} [DecidableEq I] (a : I) :
    point a a = true := by simp [point]

-- Full injective code capacity is separate from a consumer's work.
theorem codeCeiling {X K : Type} [Fintype X] [Fintype K]
    (key : X → K) (inj : Function.Injective key) :
    Fintype.card X ≤ Fintype.card K :=
  Fintype.card_le_of_injective key inj

end PNPTetrationalDemand
