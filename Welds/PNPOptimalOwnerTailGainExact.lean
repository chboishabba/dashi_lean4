import Mathlib
import Welds.PNPFixedSourceGainExact

namespace PNPOptimalOwner

def edgeCut (a b : Bool) : Nat := if a = b then 0 else 1

theorem edgeUncross (a b c d : Bool) :
    edgeCut (a && c) (b && d) + edgeCut (a || c) (b || d)
      ≤ edgeCut a b + edgeCut c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def cost {V : Type} (es : List (V × V)) (A : V → Bool) : Nat :=
  (es.map (fun e => edgeCut (A e.1) (A e.2))).sum

theorem uncross {V : Type} (es : List (V × V)) (A B : V → Bool) :
    cost es (fun v => A v && B v) + cost es (fun v => A v || B v)
      ≤ cost es A + cost es B := by
  induction es with
  | nil => simp [cost]
  | cons e es ih =>
    have h := edgeUncross (A e.1) (A e.2) (B e.1) (B e.2)
    simp only [cost,List.map_cons,List.sum_cons] at *
    omega

/-- For ordered anchor cuts, intersection is feasible for the earlier
cut and union for the later cut. The inclusion-minimal optimal earlier
cut must then be included in the later one. The hypotheses state
exactly these consequences of feasibility and minimality. -/
theorem nested {V : Type} (es : List (V × V)) (A B : V → Bool)
    (hA : cost es A ≤ cost es (fun v => A v && B v))
    (hB : cost es B ≤ cost es (fun v => A v || B v))
    (minimal : cost es (fun v => A v && B v) = cost es A →
       ∀ v, A v = true → (A v && B v) = true) :
    ∀ v, A v = true → B v = true := by
  have h := uncross es A B
  have he : cost es (fun v => A v && B v) = cost es A := by omega
  intro v hv
  simpa [hv] using minimal he v hv

end PNPOptimalOwner

namespace PNPTailGain
open PNPFixedSourceGain

/-- Finite prefix of one fixed interpreter, with original formula
verification. This does not assume any program in the prefix succeeds. -/
def select {n : Nat} (F : CNF n)
    (sim : Nat → Option (Assignment n)) : Nat → Option (Assignment n)
  | 0 => none
  | k+1 =>
    match select F sim k with
    | some x => some x
    | none =>
      match sim k with
      | none => none
      | some x => if eval F x then some x else none

theorem select_covers {n : Nat} (F : CNF n)
    (sim : Nat → Option (Assignment n)) (e : Nat) (x : Assignment n)
    (he : sim e = some x) (hv : eval F x = true) :
    ∀ k, e < k → ∃ y, select F sim k = some y := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    cases hs : select F sim k with
    | some y => exact ⟨y, by simp [select,hs]⟩
    | none =>
      by_cases hl : e < k
      · obtain ⟨y,hy⟩ := ih hl
        simp [hs] at hy
      · have eq : e = k := by omega
        subst e
        exact ⟨x, by simp [select,hs,he,hv]⟩

/-- Retain the original size lower bound through the actual G122 pin
path. This is a strengthened tail version of missed_source_gain. -/
theorem tailMissGain {n : Nat}
    (grade : CNF n → Nat)
    (appendMono : ∀ F P : CNF n, grade F ≤ grade (F ++ P))
    (raw : CNF n → Option (Assignment n))
    (F : CNF n) (x : Assignment n) (h : Sat F x)
    (hn : 0 < n) (fuel L : Nat) (hf : n ≤ 2^fuel)
    (large : L ≤ grade F) (miss : score raw F = false) :
    ∃ G : CNF n, ∃ l : Literal n,
      L ≤ grade G ∧ score raw G = false ∧ score raw (G++[[l]]) = true := by
  have hlo : score raw (prefix F x 0)=false := by simpa [prefix] using miss
  obtain ⟨i,_,_,hi,h0,h1⟩ := PNPGainBisection.search_exact
    (fun j => score raw (prefix F x j)) fuel 0 n hn
    (by simpa using hf) hlo (fullPrefixScore raw F x h)
  obtain ⟨l,hl⟩ := nextPrefix F x i (by omega)
  refine ⟨prefix F x i,l,?_,h0,?_⟩
  · exact le_trans large (appendMono F _)
  · rw [← hl]
    exact h1

end PNPTailGain
