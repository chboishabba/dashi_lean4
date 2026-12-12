import PEqualNP.Defs.Search
import PEqualNP.Library.SearchHelpers.Encoding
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



/-- Nonempty fixed-width names are fresh from the two short padding
names 0 and 1. -/
theorem paddedName_gt_one (bs : List Bool) (h : bs ≠ []) :
    1 < paddedName bs := by
  cases bs with
  | nil => exact (h rfl).elim
  | cons b bs =>
    have hp := paddedName_pos bs
    cases b <;> simp [paddedName] <;> omega

def rawPads (a b : Nat) : CNF :=
  List.replicate a [(0,true)] ++ List.replicate b [(1,true)]

theorem encodePadZero_length : (encodeClause [(0,true)]).length = 6 := by
  norm_num [encodeClause, encodeLiteral, Nat.zero_bits]

theorem encodePadOne_length : (encodeClause [(1,true)]).length = 8 := by
  norm_num [encodeClause, encodeLiteral, Nat.one_bits]

private theorem encode_replicate_length (c : Clause) (n : Nat) :
    (encodeCNF (List.replicate n c)).length = n * (encodeClause c).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (encodeClause c ++ encodeCNF (List.replicate n c)).length =
      (n+1) * (encodeClause c).length
    rw [List.length_append, ih]
    ring

theorem encodeRawPads_length (a b : Nat) :
    (encodeCNF (rawPads a b)).length = 6*a+8*b := by
  have h (F G : CNF) :
      (encodeCNF (F ++ G)).length =
        (encodeCNF F).length + (encodeCNF G).length := by
    simp [encodeCNF, List.flatMap_append]
  rw [rawPads, h, encode_replicate_length, encode_replicate_length,
    encodePadZero_length, encodePadOne_length]
  ring

/-- Every even gap of at least 12 bits is payable with fresh unit
clauses of lengths six and eight. This arithmetic does not establish
the circuit lower bound without the external donor theorem. -/
theorem sixEight_padding (n : Nat) (hn : 6 ≤ n) :
    ∃ a b : Nat, n = 3*a+4*b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 6
    · exact ⟨2,0,by omega⟩
    by_cases h1 : n = 7
    · exact ⟨1,1,by omega⟩
    by_cases h2 : n = 8
    · exact ⟨0,2,by omega⟩
    have hn9 : 9 ≤ n := by omega
    obtain ⟨a,b,hab⟩ := ih (n-3) (by omega) (by omega)
    exact ⟨a+1,b,by omega⟩

private theorem eval_append (σ : Assignment) (F G : CNF) :
    CNF.eval σ (F ++ G) = (CNF.eval σ F && CNF.eval σ G) := by
  simp [CNF.eval, List.all_append]

/-- Padding preserves SAT exactly: the two short names are forced
true but do not occur among nonempty sentinel-padded names. -/
theorem rawPads_preserve_sat (records : List (List Bool × Bool))
    (hne : ∀ r ∈ records, r.1 ≠ []) (a b : Nat) :
    Satisfiable (paddedUnits records ++ rawPads a b) ↔
      Satisfiable (paddedUnits records) := by
  constructor
  · rintro ⟨σ,hσ⟩
    rw [eval_append, Bool.and_eq_true] at hσ
    exact ⟨σ,hσ.1⟩
  · rintro ⟨σ,hσ⟩
    let τ : Assignment := fun n => if n ≤ 1 then true else σ n
    have hmain : CNF.eval τ (paddedUnits records) = true := by
      apply (paddedUnits_eval_iff records τ).mpr
      intro r hr
      have hgt := paddedName_gt_one r.1 (hne r hr)
      have hval := (paddedUnits_eval_iff records σ).mp hσ r hr
      simpa [τ, not_le.mpr hgt] using hval
    have hzero (k : Nat) : CNF.eval τ (List.replicate k [(0,true)]) = true := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simpa [CNF.eval, Clause.eval, Literal.eval, τ, List.replicate_succ] using ih
    have hone (k : Nat) : CNF.eval τ (List.replicate k [(1,true)]) = true := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simpa [CNF.eval, Clause.eval, Literal.eval, τ, List.replicate_succ] using ih
    have hpad : CNF.eval τ (rawPads a b) = true := by
      rw [rawPads, eval_append, hzero, hone]
      rfl
    refine ⟨τ,?_⟩
    rw [eval_append, hmain, hpad]
    rfl



/-- Reuse the actual PEqualNP library's unique decoding theorem,
rather than postulating that malformed or unsatisfiable encodings
cannot have another satisfiable parse. -/
theorem encoded_sat_iff (F : CNF) :
    encodeCNF F ∈ SAT ↔ Satisfiable F := by
  change (∃ G : CNF, encodeCNF G = encodeCNF F ∧ Satisfiable G) ↔ _
  constructor
  · rintro ⟨G,hG,hs⟩
    have he := PEqualNP.Library.SearchHelpers.encodeCNF_injective hG
    exact he ▸ hs
  · intro hs
    exact ⟨F,rfl,hs⟩

theorem paddedWord_sat_iff (records : List (List Bool × Bool)) :
    encodeCNF (paddedUnits records) ∈ SAT ↔
      ∀ p ∈ records, ∀ q ∈ records, p.1 = q.1 → p.2 = q.2 :=
  (encoded_sat_iff _).trans (paddedUnits_satisfiable_iff records)

theorem paddedWord_pad_sat_iff (records : List (List Bool × Bool))
    (hne : ∀ r ∈ records, r.1 ≠ []) (a b : Nat) :
    encodeCNF (paddedUnits records ++ rawPads a b) ∈ SAT ↔
      encodeCNF (paddedUnits records) ∈ SAT :=
  (encoded_sat_iff _).trans
    ((rawPads_preserve_sat records hne a b).trans (encoded_sat_iff _).symm)

end DashiPEqualNPOwners.SparseSelector


/-!
Johl Brown / DASHI, agent-assisted, 2026-12-06.
Original nested merge and guarded physical selector receiver (§72).
Classical SAT search-to-decision self-reduction; original Cook/Levin,
PEqualNP contributors and JMD geometry retain attribution.
This is exact finite prefix semantics, not a polynomial SAT decider or
a proof that the host tableau compiler is a fixed physical machine.
-/
namespace DashiPEqualNPOwners.GuardedSelector

/-- Exact Boolean expression used in the retained outer query template.
The enable bit is independent of the chosen value. -/
def pin (enable value actual : Bool) : Bool :=
  !enable || ((actual && value) || (!actual && !value))

theorem pin_true_iff (e b x : Bool) :
    pin e b x = true ↔ e = false ∨ x = b := by
  cases e <;> cases b <;> cases x <;> decide

theorem disabled_pin (b x : Bool) : pin false b x = true := by
  simp [pin]

/-- Both forms represent the same guard; no unselected bit can
constrain the actual outer tableau assignment. -/
theorem guardedPins_iff (xs : List (Bool × Bool × Bool)) :
    xs.all (fun r => pin r.1 r.2.1 r.2.2) = true ↔
      ∀ r ∈ xs, r.1 = false ∨ r.2.2 = r.2.1 := by
  simp [List.all_eq_true, pin_true_iff]

def Feasible (R : List Bool → Prop) (p : List Bool) (n : Nat) : Prop :=
  ∃ s : List Bool, s.length = n ∧ R (p ++ s)

theorem feasible_zero (R : List Bool → Prop) (p : List Bool) :
    Feasible R p 0 ↔ R p := by
  constructor
  · rintro ⟨s,hs,hr⟩
    cases s with
    | nil => simpa using hr
    | cons b s => simp at hs
  · intro h
    exact ⟨[],rfl,by simpa using h⟩

theorem feasible_split (R : List Bool → Prop) (p : List Bool) (n : Nat) :
    Feasible R p (n+1) ↔
      Feasible R (p ++ [false]) n ∨ Feasible R (p ++ [true]) n := by
  constructor
  · rintro ⟨s,hs,hr⟩
    cases s with
    | nil => simp at hs
    | cons b s =>
      have hlen : s.length = n := by simpa using hs
      cases b
      · exact Or.inl ⟨s,hlen,by simpa [List.append_assoc] using hr⟩
      · exact Or.inr ⟨s,hlen,by simpa [List.append_assoc] using hr⟩
  · rintro (⟨s,hs,hr⟩ | ⟨s,hs,hr⟩)
    · exact ⟨false::s,by simp [hs],by simpa [List.append_assoc] using hr⟩
    · exact ⟨true::s,by simp [hs],by simpa [List.append_assoc] using hr⟩

/-- If a feasible prefix's zero extension is proved impossible, its
one extension is feasible. Invalid/unknown is not such a proof. -/
theorem choose_one (R : List Bool → Prop) (p : List Bool) (n : Nat)
    (h : Feasible R p (n+1)) (h0 : ¬ Feasible R (p ++ [false]) n) :
    Feasible R (p ++ [true]) n :=
  ((feasible_split R p n).mp h).resolve_left h0

/-- The actual zero-first recovery control. A missing receipt stops.
The initial feasibility query is separate, as in the physical driver. -/
def recover (ask : Nat → List Bool → Option Bool) :
    Nat → List Bool → Option (List Bool)
  | 0,p => some p
  | n+1,p =>
    match ask n (p ++ [false]) with
    | none => none
    | some b => recover ask n (p ++ [!b])

theorem recover_valid (R : List Bool → Prop)
    (ask : Nat → List Bool → Option Bool)
    (hYes : ∀ n p, ask n p = some true → Feasible R p n)
    (hNo : ∀ n p, ask n p = some false → ¬ Feasible R p n)
    (n : Nat) (p : List Bool) (h : Feasible R p n)
    (w : List Bool) (hw : recover ask n p = some w) :
    R w ∧ ∃ s : List Bool, s.length = n ∧ w = p ++ s := by
  induction n generalizing p with
  | zero =>
    simp [recover] at hw
    subst w
    exact ⟨(feasible_zero R p).mp h,[],rfl,by simp⟩
  | succ n ih =>
    cases ha : ask n (p ++ [false]) with
    | none => simp [recover,ha] at hw
    | some b =>
      have hb : Feasible R (p ++ [!b]) n := by
        cases b
        · exact choose_one R p n h (hNo _ _ ha)
        · exact hYes _ _ ha
      have hh : recover ask n (p ++ [!b]) = some w := by
        simpa [recover,ha] using hw
      obtain ⟨hr,s,hs,he⟩ := ih _ hb hh
      exact ⟨hr,(!b)::s,by simp [hs],by simpa [List.append_assoc] using he⟩

/-- A total exact decision receiver makes every feasible recovery finish.
This is conditional on the supplied receiver; no such polynomial
receiver for arbitrary SAT is asserted. -/
theorem recover_total (R : List Bool → Prop)
    (ask : Nat → List Bool → Option Bool)
    (hYes : ∀ n p, ask n p = some true → Feasible R p n)
    (hNo : ∀ n p, ask n p = some false → ¬ Feasible R p n)
    (hTotal : ∀ n p, ∃ b, ask n p = some b)
    (n : Nat) (p : List Bool) (h : Feasible R p n) :
    ∃ w, recover ask n p = some w := by
  induction n generalizing p with
  | zero => exact ⟨p,rfl⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := hTotal n (p ++ [false])
    have hf : Feasible R (p ++ [!b]) n := by
      cases b
      · exact choose_one R p n h (hNo _ _ hb)
      · exact hYes _ _ hb
    obtain ⟨w,hw⟩ := ih _ hf
    exact ⟨w,by simpa [recover,hb] using hw⟩

end DashiPEqualNPOwners.GuardedSelector


/-!
Section 73. Johl Brown / DASHI, agent-assisted.
Classical Cook/Levin tableau, original PEqualNP CNF semantics (a4d76e17),
original JMD and DASHI selector geometry. Exact local semantic receivers
for the physical dense gate and clock-complete tableau producers.
No theorem of polynomial SAT; no native refinement of all emitted
transition tables asserted here.
-/
namespace DashiPEqualNPOwners.DensePhysical

open PEqualNP.Search

def sharedRename (q a v : Nat) : Nat :=
  if v = 1 then a+1 else if v ≤ q+1 then v else a+v-q

theorem sharedRename_selector (q a v : Nat) (hlo : 2 ≤ v)
    (hhi : v ≤ q+1) : sharedRename q a v = v := by
  simp [sharedRename, show v ≠ 1 by omega, hhi]

theorem sharedRename_fresh (q a v : Nat) (ha : q+1 ≤ a)
    (hv : 1 ≤ v) (hn : ¬ (2 ≤ v ∧ v ≤ q+1)) :
    a < sharedRename q a v := by
  unfold sharedRename
  split_ifs <;> omega

theorem sharedRename_injective_positive (q a u v : Nat)
    (ha : q+1 ≤ a) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : sharedRename q a u = sharedRename q a v) : u = v := by
  unfold sharedRename at h
  split_ifs at h <;> omega

def renameCNF (r : Nat → Nat) (F : CNF) : CNF :=
  F.map (fun c => c.map (fun l => (r l.1,l.2)))

theorem eval_renameCNF (r : Nat → Nat) (F : CNF) (σ : Assignment) :
    CNF.eval σ (renameCNF r F) = CNF.eval (σ ∘ r) F := by
  simp [renameCNF,CNF.eval,Clause.eval,Literal.eval,List.all_map,
    List.any_map,Function.comp_def]

/-- Clause-level local equality receiver: if the field guard is true,
the two clauses force exactly equality. False guard leaves both free. -/
theorem guarded_equality (g a b : Bool) :
    ((!g || !a || b) && (!g || a || !b)) = true ↔
      g = false ∨ a = b := by
  cases g <;> cases a <;> cases b <;> decide

theorem and_clauses (a b y : Bool) :
    ((!y || a) && (!y || b) && (y || !a || !b)) = true ↔
      y = (a && b) := by
  cases a <;> cases b <;> cases y <;> decide

theorem or_clauses (a b y : Bool) :
    ((y || !a) && (y || !b) && (!y || a || b)) = true ↔
      y = (a || b) := by
  cases a <;> cases b <;> cases y <;> decide

theorem not_clauses (a y : Bool) :
    ((!y || !a) && (y || a)) = true ↔ y = !a := by
  cases a <;> cases y <;> decide

theorem less_zero_clauses (x p y : Bool) :
    ((!y || !x) && (!y || p) && (y || x || !p)) = true ↔
      y = (!x && p) := by
  cases x <;> cases p <;> cases y <;> decide

theorem less_one_clauses (x p y : Bool) :
    ((y || x) && (y || !p) && (!y || !x || p)) = true ↔
      y = (!x || p) := by
  cases x <;> cases p <;> cases y <;> decide

theorem mismatch_clauses (a b : Bool) :
    ((a || b) && (!a || !b)) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- Exact clamp used by the original selector decoder. -/
theorem clamped_index (m p : Nat) (hm : 0 < m) :
    min p (m-1) < m := by
  have h := Nat.min_le_right p (m-1)
  omega

/-- Clock-complete runs, rather than absence of acceptance caused
by an undefined transition. -/
def exactRun {C : Type} (step : C → Option C) : Nat → C → Option C
  | 0,c => some c
  | n+1,c => (step c).bind (exactRun step n)

inductive Trace {C : Type} (step : C → Option C) : Nat → C → C → Prop
  | zero (c : C) : Trace step 0 c c
  | succ {n : Nat} {c d e : C} :
      step c = some d → Trace step n d e → Trace step (n+1) c e

theorem trace_iff_run {C : Type} (step : C → Option C)
    (n : Nat) (c e : C) :
    Trace step n c e ↔ exactRun step n c = some e := by
  induction n generalizing c with
  | zero =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      have he : c = e := Option.some.inj h
      subst e
      exact Trace.zero c
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | succ hs ht =>
        simp [exactRun, hs, (ih _).mp ht]
    · intro h
      cases hs : step c with
      | none => simp [exactRun,hs] at h
      | some d =>
        exact Trace.succ hs ((ih d).mpr (by simpa [exactRun,hs] using h))

theorem complete_nonaccept_iff {C : Type} (step : C → Option C)
    (accept : C → Bool) (n : Nat) (c : C) :
    (∃ e, Trace step n c e ∧ accept e = false) ↔
      ∃ e, exactRun step n c = some e ∧ accept e = false := by
  constructor
  · rintro ⟨e,he,ha⟩
    exact ⟨e,(trace_iff_run step n c e).mp he,ha⟩
  · rintro ⟨e,he,ha⟩
    exact ⟨e,(trace_iff_run step n c e).mpr he,ha⟩

theorem incomplete_not_nonaccept {C : Type} (step : C → Option C)
    (accept : C → Bool) (n : Nat) (c : C)
    (h : exactRun step n c = none) :
    ¬ ∃ e, Trace step n c e ∧ accept e = false := by
  intro he
  obtain ⟨e,hr,_⟩ := (complete_nonaccept_iff step accept n c).mp he
  rw [h] at hr
  contradiction

/-- Local one-hot uniqueness, used in dense rows. No claim that the
full generated clause stream is already related by a kernel proof. -/
theorem oneHot_unique {I : Type} (b : I → Bool)
    (h : ∀ i j, b i = true → b j = true → i = j)
    (i j : I) (hi : b i = true) (hj : b j = true) : i = j :=
  h i j hi hj

end DashiPEqualNPOwners.DensePhysical
