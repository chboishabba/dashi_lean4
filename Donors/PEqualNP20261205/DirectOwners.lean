import PEqualNP.Defs.Search
import Mathlib.Tactic
import PEqualNP.Library.Machines.ComposeTime
import PEqualNP.Library.Machines.IterMeasure
import PEqualNP.Library.Machines.ReduceNP
import PEqualNP.Library.Machines.NormalForm
import PEqualNP.MetaComplexity.L014
import PEqualNP.MetaComplexity.L015
import PEqualNP.Library.Evasion.NoCollapseFinal
import PEqualNP.Search.L002Refutation
import PEqualNP.Search.L003Refutation
import PEqualNP.Search.L004Refutation

/-! Pinned direct source owners, not imported into the older DASHI build.
PEqualNP contributors, Apache-2.0, a4d76e17.
Do not confuse TM2 labelled statements with elementary physical steps.
-/
namespace DashiPEqualNPOwners

open PEqualNP.Library
open PEqualNP.Library.Machines

-- Actual donor composition, including both transfers. The third machine
-- consumes the output of the second; lengths are measured in encoded symbols.
theorem threePhase {α β γ δ A B C D : Type}
    (ea : α → List A) (eb : β → List B) (ec : γ → List C) (ed : δ → List D)
    (f : α → β) (g : β → γ) (h : γ → δ)
    (t1 t2 t3 l1 l2 : Nat → Nat)
    (hf : ComputableInTime ea eb f t1)
    (hg : ComputableInTime eb ec g t2)
    (hh : ComputableInTime ec ed h t3)
    (mt2 : Monotone t2) (mt3 : Monotone t3) (ml2 : Monotone l2)
    (b1 : ∀ a, (eb (f a)).length ≤ l1 (ea a).length)
    (b2 : ∀ b, (ec (g b)).length ≤ l2 (eb b).length) :
    ComputableInTime ea ed (fun a => h (g (f a)))
      (fun n => (t1 n + (2*l1 n+2) + t2 (l1 n)) +
        (2*l2 (l1 n)+2) + t3 (l2 (l1 n))) := by
  exact comp_time ea ec ed (fun a => g (f a)) h
    (fun n => t1 n + (2*l1 n+2) + t2 (l1 n))
    t3 (fun n => l2 (l1 n))
    (comp_time ea eb ec f g t1 t2 l1 hf hg mt2 b1)
    hh mt3 (fun a => (b2 (f a)).trans (ml2 (b1 a)))

#print axioms threePhase
#print axioms PEqualNP.Library.Machines.Iter.iter_run_bdd
#print axioms PEqualNP.Library.Machines.Iter.iter_polyTime_measure
#print axioms PEqualNP.Library.Machines.output_length_poly
#print axioms PEqualNP.Library.Machines.nf_decider
#print axioms PEqualNP.MetaComplexity.L014
#print axioms PEqualNP.MetaComplexity.L015
#print axioms PEqualNP.Library.Evasion.noScaledCollapse
#print axioms PEqualNP.Search.L002Refutation
#print axioms PEqualNP.Search.L003Refutation
#print axioms PEqualNP.Search.L004Refutation
end DashiPEqualNPOwners


/-!
Johl Brown / DASHI, agent-assisted. Exact encoding receiver for Huanyi Zhou,
arXiv:2611.38525v1, Theorem 7.21 and equation (39). Original donor definitions
PEqualNP Search.lean a4d76e17 retain contributor attribution. Zhou owns the
selector reduction and its circuit lower bound; the padded-name weld below
targets the original donor SAT language. Source candidate, not kernel accepted.
-/
namespace DashiPEqualNPOwners.SparseSelector
open PEqualNP.Search

/-- The sentinel is the most significant bit, so every fixed-width name
(including those ending in zero in LSB-first order) is encoded losslessly. -/
def paddedName : List Bool → Nat
  | [] => 1
  | b :: bs => 2 * paddedName bs + (if b then 1 else 0)

theorem paddedName_pos (bs : List Bool) : 0 < paddedName bs := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [paddedName] <;> omega

theorem paddedName_bits (bs : List Bool) :
    (paddedName bs).bits = bs ++ [true] := by
  induction bs with
  | nil => exact Nat.one_bits
  | cons b bs ih =>
    cases b
    · simpa [paddedName, Nat.bit0_bits _ (Nat.ne_of_gt (paddedName_pos bs)), ih]
    · simpa [paddedName, Nat.bit1_bits, ih]

theorem paddedName_injective : Function.Injective paddedName := by
  intro a b h
  have hbits := congrArg Nat.bits h
  rw [paddedName_bits, paddedName_bits] at hbits
  exact List.append_right_cancel hbits

def paddedUnit (bs : List Bool) (positive : Bool) : Clause :=
  [(paddedName bs, positive)]

theorem encodePaddedUnit (bs : List Bool) (positive : Bool) :
    encodeClause (paddedUnit bs positive) =
      [true, positive] ++
        (bs ++ [true]).flatMap (fun d => [true,d]) ++
        [false,true,false,false] := by
  simp [paddedUnit, encodeClause, encodeLiteral, paddedName_bits, List.append_assoc]

theorem encodePaddedUnit_length (bs : List Bool) (positive : Bool) :
    (encodeClause (paddedUnit bs positive)).length = 2*bs.length+8 := by
  rw [encodePaddedUnit]
  have h (l : List Bool) :
      (l.flatMap (fun d => [true,d])).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [ih] <;> omega
  simp [h] <;> omega

/-- Each row corresponds to one subset of the ordered factors: omit the
head selector or include it with signed weight. No computation of this
exponential list is claimed to be an efficient Boolean circuit. -/
def selectorRows {K : Type} [CommRing K] : List K → List K
  | [] => [1]
  | a :: as => selectorRows as ++ (selectorRows as).map (fun t => -a*t)

private theorem sum_scaled {K : Type} [CommRing K] (a : K) (xs : List K) :
    (xs.map (fun x => a*x)).sum = a*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem selectorRows_sum {K : Type} [CommRing K] (as : List K) :
    (selectorRows as).sum = (as.map (fun a => 1-a)).prod := by
  induction as with
  | nil => simp [selectorRows]
  | cons a as ih =>
    simp only [selectorRows, List.sum_append, sum_scaled, List.map_cons, List.prod_cons]
    rw [ih]
    ring

/-- Equation (39) in Zhou's donor, abstracted over the matched indicators.
It holds in characteristic two without an extra sign assumption. -/
theorem selector_complement {K : Type} [CommRing K] (as : List K) :
    (selectorRows (as.map (fun a => 1-a))).sum = as.prod := by
  rw [selectorRows_sum]
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    congr 1
    ring

def paddedUnits (records : List (List Bool × Bool)) : CNF :=
  records.map fun r => paddedUnit r.1 r.2

/-- Unit clauses force the value at every occurring padded name.
This uses the original PEqualNP CNF semantics, not a second SAT carrier. -/
theorem paddedUnits_eval_iff (records : List (List Bool × Bool)) (σ : Assignment) :
    CNF.eval σ (paddedUnits records) = true ↔
      ∀ r ∈ records, σ (paddedName r.1) = r.2 := by
  simp [CNF.eval, paddedUnits, paddedUnit, Clause.eval, Literal.eval,
    List.all_eq_true]

theorem paddedUnits_satisfiable_iff (records : List (List Bool × Bool)) :
    Satisfiable (paddedUnits records) ↔
      ∀ p ∈ records, ∀ q ∈ records, p.1 = q.1 → p.2 = q.2 := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ p hp q hq hname
    have h := (paddedUnits_eval_iff records σ).mp hσ
    calc p.2 = σ (paddedName p.1) := (h p hp).symm
         _ = σ (paddedName q.1) := by rw [hname]
         _ = q.2 := h q hq
  · intro hc
    let σ : Assignment := fun n =>
      if ∃ q ∈ records, paddedName q.1 = n ∧ q.2 = true then true else false
    refine ⟨σ, (paddedUnits_eval_iff records σ).mpr ?_⟩
    intro r hr
    cases hb : r.2
    · have hn : ¬ ∃ q ∈ records, paddedName q.1 = paddedName r.1 ∧
          q.2 = true := by
        rintro ⟨q,hq,hn,hqtrue⟩
        have hpol := hc q hq r hr (paddedName_injective hn)
        simp [hb,hqtrue] at hpol
      simp [σ,hn,hb]
    · have he : ∃ q ∈ records, paddedName q.1 = paddedName r.1 ∧
          q.2 = true := ⟨r,hr,rfl,hb⟩
      simp [σ,he,hb]

/-- Unique satisfying values on the finite occurring support.
There is no claim of uniqueness of total Nat → Bool assignments. -/
theorem paddedUnits_support_unique (records : List (List Bool × Bool))
    (σ τ : Assignment) (hσ : CNF.eval σ (paddedUnits records) = true)
    (hτ : CNF.eval τ (paddedUnits records) = true)
    (r : List Bool × Bool) (hr : r ∈ records) :
    σ (paddedName r.1) = τ (paddedName r.1) :=
  ((paddedUnits_eval_iff records σ).mp hσ r hr).trans
    (((paddedUnits_eval_iff records τ).mp hτ r hr).symm)

theorem encodePaddedUnits_length (records : List (List Bool × Bool))
    (w : Nat) (hw : ∀ r ∈ records, r.1.length = w) :
    (encodeCNF (paddedUnits records)).length = records.length * (2*w+8) := by
  induction records with
  | nil => rfl
  | cons r rs ih =>
    have hr := hw r (by simp)
    have ht : ∀ q ∈ rs, q.1.length = w := fun q hq => hw q (by simp [hq])
    change (encodeClause (paddedUnit r.1 r.2) ++
      encodeCNF (paddedUnits rs)).length = (r::rs).length * (2*w+8)
    rw [List.length_append, encodePaddedUnit_length, hr, ih ht, List.length_cons]
    ring

end DashiPEqualNPOwners.SparseSelector
