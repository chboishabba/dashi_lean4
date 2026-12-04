import Mathlib
import Welds.PNPTerminalRectanglePinExact

namespace PNPConsumerAffine

def project {Q V : Type} (keep : Bool) (z : Q × V) : Q × Option V :=
  (z.1, if keep then some z.2 else none)

theorem localDemand {Q V X : Type}
    (f : Q → V → X → Q × V) (keep need : Bool)
    (q : Q) (v w : V) (x : X)
    (live : need = true → v = w)
    (dead : need = false → ∀ a b, project keep (f q a x) = project keep (f q b x)) :
    project keep (f q v x) = project keep (f q w x) := by
  cases need
  · exact dead rfl v w
  · rw [live rfl]

/-- A dead write need not agree. Only projected local results and
unchanged off-head demanded symbols are necessary. -/
theorem liveStep {Q H V X : Type} [DecidableEq H]
    (f : Q → V → X → Q × V) (h : H) (x : X)
    (demand : Finset H) (s t : Q × (H → V))
    (projected : project (decide (h ∈ demand)) (f s.1 (s.2 h) x) =
       project (decide (h ∈ demand)) (f t.1 (t.2 h) x))
    (off : ∀ j ∈ demand, j ≠ h → s.2 j = t.2 j) :
    (PNPTerminalRectangle.advance f h x s).1 =
       (PNPTerminalRectangle.advance f h x t).1 ∧
    ∀ j ∈ demand, (PNPTerminalRectangle.advance f h x s).2 j =
       (PNPTerminalRectangle.advance f h x t).2 j := by
  refine ⟨?_, ?_⟩
  · exact congrArg Prod.fst projected
  · intro j hj
    by_cases e : j = h
    · subst j
      have hw := congrArg Prod.snd projected
      simp [project,hj] at hw
      simpa [PNPTerminalRectangle.advance] using hw
    · simpa [PNPTerminalRectangle.advance,e] using off j hj e

def differences {n : Nat} (x b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ b i)

theorem patchAtMostRank {n : Nat} (x b : Fin n → Bool)
    (pivots : Finset (Fin n)) (outside : ∀ i, i ∉ pivots → x i = b i) :
    (differences x b).card ≤ pivots.card := by
  apply Finset.card_le_card
  intro i hi
  have hd : x i ≠ b i := (Finset.mem_filter.mp hi).2
  by_contra hn
  exact hd (outside i hn)

end PNPConsumerAffine

namespace PNPWeakBackdoor
open PNPFixedSourceGain

def residualClause {n : Nat} (p : Fin n → Option Bool)
    (c : List (Literal n)) : Option (List (Literal n)) :=
  if c.any (fun l => p l.1 == some l.2) then none
  else some (c.filter fun l => (p l.1).isNone)

theorem untouchedTriple {n : Nat} (p : Fin n → Option Bool)
    (a b c : Literal n)
    (ha : p a.1 = none) (hb : p b.1 = none) (hc : p c.1 = none) :
    residualClause p [a,b,c] = some [a,b,c] := by
  simp [residualClause,ha,hb,hc]

theorem touchesTriple {n : Nat} (p : Fin n → Option Bool)
    (a b c : Literal n)
    (binary : ∀ d, residualClause p [a,b,c] = some d → d.length ≤ 2) :
    p a.1 ≠ none ∨ p b.1 ≠ none ∨ p c.1 ≠ none := by
  by_cases ha : p a.1 = none
  · by_cases hb : p b.1 = none
    · by_cases hc : p c.1 = none
      · have bad := binary [a,b,c] (untouchedTriple p a b c ha hb hc)
        simp at bad
      · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inl hb)
  · exact Or.inl ha

/-- Finite receiver for a dominating candidate. Clock inclusion is
a separate premise, not an unconditional same-clock assertion. -/
theorem robustNoCoveredExit {n : Nat} (F : CNF n)
    (high : Option (Assignment n)) (low : List (Literal n) → Option (Assignment n))
    (r : Nat) (miss : high = none)
    (dominates : ∀ p x, p.length ≤ r → low p = some x →
      Sat (PNPPinBall.appendPins F p) x → ∃ y, high = some y) :
    ∀ p x, p.length ≤ r → low p = some x →
      ¬ Sat (PNPPinBall.appendPins F p) x := by
  intro p x hp hx hs
  obtain ⟨y,hy⟩ := dominates p x hp hx hs
  rw [miss] at hy
  simp at hy

end PNPWeakBackdoor
