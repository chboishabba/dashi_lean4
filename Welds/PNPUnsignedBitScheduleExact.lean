import Mathlib

namespace PNPUnsignedBitSchedule

def bit (b : Bool) : Nat := if b then 1 else 0

def xorGate (a b : Bool) : Bool := (a || b) && !(a && b)

def fullAdder (a b c : Bool) : Bool × Bool :=
  let u := xorGate a b
  (xorGate u c,(a && b) || (u && c))

theorem fullAdder_exact (a b c : Bool) :
    bit (fullAdder a b c).1 + 2*bit (fullAdder a b c).2 =
      bit a+bit b+bit c := by
  cases a <;> cases b <;> cases c <;> decide

def fullSubtract (a b c : Bool) : Bool × Bool :=
  let u := xorGate a b
  (xorGate u c,(!a && b) || (!u && c))

theorem fullSubtract_exact (a b c : Bool) :
    bit a + 2*bit (fullSubtract a b c).2 =
      bit (fullSubtract a b c).1+bit b+bit c := by
  cases a <;> cases b <;> cases c <;> decide

def value : List Bool → Nat
  | [] => 0
  | b::bs => bit b+2*value bs

-- Pairing includes explicit zero padding; final carry remains present.
def addPairs : List (Bool × Bool) → Bool → List Bool
  | [],c => [c]
  | (a,b)::xs,c => (fullAdder a b c).1 :: addPairs xs (fullAdder a b c).2

theorem addPairs_exact (xs : List (Bool × Bool)) (c : Bool) :
    value (addPairs xs c) =
      value (xs.map Prod.fst)+value (xs.map Prod.snd)+bit c := by
  induction xs generalizing c with
  | nil => simp [addPairs,value]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp only [addPairs,List.map_cons,value]
    rw [ih]
    have h := fullAdder_exact a b c
    omega

theorem addPairs_length (xs : List (Bool × Bool)) (c : Bool) :
    (addPairs xs c).length = xs.length+1 := by
  induction xs generalizing c with
  | nil => rfl
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp [addPairs,ih]

-- Per-bit expression in the actual Python schedule: two four-gate XORs,
-- two ANDs and one OR for carry. This is a register-gate count, not a
-- single tape head movement or whole-program clock theorem.
def addGateCount (xs : List (Bool × Bool)) : Nat := 11*xs.length

theorem addGateCount_cons (ab : Bool × Bool) (xs : List (Bool × Bool)) :
    addGateCount (ab::xs) = 11+addGateCount xs := by
  simp [addGateCount]
  omega


-- §124: retain the actual final borrow from the fixed-width binary tape
-- pass. Same fullSubtract truth table, least significant cell first.
-- This supplies the arithmetic invariant used by the emitted sweep rows,
-- not a proof of the entire emitted single-tape frame transport.
def subPairs : List (Bool × Bool) → Bool → List Bool × Bool
  | [],c => ([],c)
  | (a,b)::xs,c =>
    let d := fullSubtract a b c
    let r := subPairs xs d.2
    (d.1 :: r.1,r.2)

theorem subPairs_length (xs : List (Bool × Bool)) (c : Bool) :
    (subPairs xs c).1.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp [subPairs,ih]

theorem value_lt_pow (xs : List Bool) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    have hb : bit b ≤ 1 := by cases b <;> decide
    simp only [value,List.length_cons,pow_succ']
    omega

theorem subPairs_exact (xs : List (Bool × Bool)) (c : Bool) :
    value (xs.map Prod.fst) + 2^xs.length * bit (subPairs xs c).2 =
      value (subPairs xs c).1 + value (xs.map Prod.snd) + bit c := by
  induction xs generalizing c with
  | nil => simp [subPairs,value]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    have hd := fullSubtract_exact a b c
    have hr := ih (fullSubtract a b c).2
    simp only [subPairs,List.map_cons,value,List.length_cons,pow_succ',
      Nat.mul_assoc]
    omega

theorem subPairs_borrow_iff (xs : List (Bool × Bool)) (c : Bool) :
    (subPairs xs c).2 = true ↔
      value (xs.map Prod.fst) < value (xs.map Prod.snd) + bit c := by
  have he := subPairs_exact xs c
  have hb := value_lt_pow (subPairs xs c).1
  rw [subPairs_length] at hb
  cases h : (subPairs xs c).2 <;> simp [h,bit] at he ⊢ <;> omega

theorem subPairs_noBorrow (xs : List (Bool × Bool)) (c : Bool)
    (h : (subPairs xs c).2 = false) :
    value (xs.map Prod.fst) =
      value (subPairs xs c).1 + value (xs.map Prod.snd) + bit c := by
  simpa [h,bit] using subPairs_exact xs c

end PNPUnsignedBitSchedule
