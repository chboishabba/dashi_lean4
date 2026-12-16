import Welds.PNPFixedSourceGainExact
import Welds.PNPPuncturedSupportGainBisectionExact

namespace PNPFrontierResolution
abbrev Literal (n : Nat) := Fin n × Bool
abbrev Clause (n : Nat) := Finset (Literal n)
abbrev Assignment (n : Nat) := Fin n → Bool

def flip {n : Nat} (p : Literal n) : Literal n := (p.1,!p.2)

def SatClause {n : Nat} (x : Assignment n) (c : Clause n) : Prop :=
  ∃ p ∈ c, x p.1 = p.2

def SatAll {n : Nat} (x : Assignment n) (F : List (Clause n)) : Prop :=
  ∀ c ∈ F, SatClause x c

def resolve {n : Nat} (a b : Clause n) (p : Literal n) : Clause n :=
  (a.erase p) ∪ (b.erase (flip p))

theorem resolution_sound {n : Nat} (x : Assignment n) (a b : Clause n)
    (p : Literal n) (ha : SatClause x a) (hb : SatClause x b) :
    SatClause x (resolve a b p) := by
  by_cases hp : x p.1 = p.2
  · obtain ⟨l,hl,hs⟩ := hb
    have hn : l ≠ flip p := by
      intro he
      subst l
      cases h : p.2 <;> simp [flip,h,hp] at hs
    exact ⟨l,Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hn,hl⟩)),hs⟩
  · obtain ⟨l,hl,hs⟩ := ha
    have hn : l ≠ p := by
      intro he
      subst l
      exact hp hs
    exact ⟨l,Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hn,hl⟩)),hs⟩

def lookup {A : Type*} : List A → Nat → Option A
  | [],_ => none
  | a::_,0 => some a
  | _::as,k+1 => lookup as k

theorem lookup_mem {A : Type*} {xs : List A} {k : Nat} {a : A}
    (h : lookup xs k = some a) : a ∈ xs := by
  induction xs generalizing k with
  | nil => simp [lookup] at h
  | cons b bs ih =>
    cases k with
    | zero => simp [lookup] at h; simp [h]
    | succ k => exact List.mem_cons_of_mem _ (ih (by simpa [lookup] using h))

structure Receipt (n : Nat) where
  left : Nat
  right : Nat
  pivot : Literal n
  claimed : Clause n

def check {n : Nat} (D : List (Clause n)) (s : Receipt n) : Option (List (Clause n)) :=
  match lookup D s.left,lookup D s.right with
  | some a,some b =>
    if s.pivot∈a ∧ flip s.pivot∈b ∧ s.claimed=resolve a b s.pivot
    then some (D++[s.claimed]) else none
  | _,_ => none

theorem check_sound {n : Nat} {D E : List (Clause n)} (s : Receipt n)
    (h : check D s=some E) (x : Assignment n) (hd : SatAll x D) :
    SatAll x E := by
  unfold check at h
  cases ha : lookup D s.left with
  | none => simp [ha] at h
  | some a =>
    cases hb : lookup D s.right with
    | none => simp [ha,hb] at h
    | some b =>
      simp only [ha,hb] at h
      split at h
      · rename_i hv
        have he : D++[s.claimed]=E := Option.some.inj h
        subst E
        intro c hc
        rcases List.mem_append.mp hc with hc|hc
        · exact hd c hc
        · have hc' : c=s.claimed := by simpa using hc
          subst c
          rw [hv.2.2]
          exact resolution_sound x a b s.pivot (hd a (lookup_mem ha)) (hd b (lookup_mem hb))
      · simp at h

def replay {n : Nat} (D : List (Clause n)) : List (Receipt n) → Option (List (Clause n))
  | [] => some D
  | s::ss => (check D s).bind (fun E => replay E ss)

theorem replay_sound {n : Nat} {D E : List (Clause n)} (ss : List (Receipt n))
    (h : replay D ss=some E) (x : Assignment n) (hd : SatAll x D) :
    SatAll x E := by
  induction ss generalizing D with
  | nil =>
    have e : D=E := Option.some.inj h
    subst E
    exact hd
  | cons s ss ih =>
    cases hc : check D s with
    | none => simp [replay,hc] at h
    | some M =>
      exact ih (by simpa [replay,hc] using h) (check_sound s hc x hd)

theorem replay_empty_refutes {n : Nat} {D E : List (Clause n)} (ss : List (Receipt n))
    (h : replay D ss=some E) (he : ∅∈E) :
    ¬ ∃ x : Assignment n, SatAll x D := by
  rintro ⟨x,hx⟩
  obtain ⟨p,hp,_⟩ := replay_sound ss h x hx ∅ he
  simpa using hp

def block {n : Nat} (x : Assignment n) : Clause n :=
  Finset.univ.image (fun i : Fin n => (i,!x i))

theorem block_exact {n : Nat} (a x : Assignment n) :
    SatClause x (block a) ↔ x≠a := by
  rw [← PNPPuncturedSupport.block_exact]
  constructor
  · rintro ⟨p,hp,hs⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    subst p
    refine ⟨i,?_⟩
    intro e
    rw [e] at hs
    cases h : a i <;> simp [h] at hs
  · rintro ⟨i,hi⟩
    refine ⟨(i,!a i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    cases ha : a i <;> cases hx : x i <;> simp_all

theorem puncture_receipt_unique {n : Nat} (F : List (Clause n))
    (a : Assignment n) (ha : SatAll a F) (ss : List (Receipt n))
    {E : List (Clause n)} (h : replay (F++[block a]) ss=some E) (he : ∅∈E) :
    ∀ x, SatAll x F → x=a := by
  intro x hx
  by_contra hn
  apply replay_empty_refutes ss h he
  refine ⟨x,?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · exact hx c hc
  · have hcb : c=block a := by simpa using hc
    subst c
    exact (block_exact a x).2 hn

-- Proof DAG replay is executable on finite clauses. This is soundness,
-- not a uniform bound on the size of a resolution refutation.

/-! Section39: exact global existential pivot projection.
Davis--Putnam variable elimination is classical prior art.
The earlier resolution soundness only gives forward entailment.
The converse below constructs the missing pivot from ALL its tails.
This is a semantic weld, not a uniform bound on resolvent growth. -/

def PivotFree {n : Nat} (v : Fin n) (c : Clause n) : Prop :=
  ∀ l ∈ c, l.1 ≠ v

def setPivot {n : Nat} (x : Assignment n) (v : Fin n)
    (b : Bool) : Assignment n :=
  fun i => if i = v then b else x i

theorem pivotFreeSat_iff {n : Nat} (x : Assignment n) (v : Fin n)
    (b : Bool) (c : Clause n) (h : PivotFree v c) :
    SatClause (setPivot x v b) c ↔ SatClause x c := by
  constructor
  · rintro ⟨l,hl,hs⟩
    exact ⟨l,hl,by simpa [setPivot,h l hl] using hs⟩
  · rintro ⟨l,hl,hs⟩
    exact ⟨l,hl,by simpa [setPivot,h l hl] using hs⟩

theorem pivotUnionSat_iff {n : Nat} (x : Assignment n)
    (p q : Clause n) :
    SatClause x (p ∪ q) ↔ SatClause x p ∨ SatClause x q := by
  constructor
  · rintro ⟨l,hl,hs⟩
    rcases Finset.mem_union.mp hl with h | h
    · exact Or.inl ⟨l,h,hs⟩
    · exact Or.inr ⟨l,h,hs⟩
  · rintro (⟨l,hl,hs⟩ | ⟨l,hl,hs⟩)
    · exact ⟨l,Finset.mem_union.mpr (Or.inl hl),hs⟩
    · exact ⟨l,Finset.mem_union.mpr (Or.inr hl),hs⟩

theorem pivotInsertSat_iff {n : Nat} (x : Assignment n) (v : Fin n)
    (b t : Bool) (c : Clause n) (free : PivotFree v c) :
    SatClause (setPivot x v b) (insert (v,t) c) ↔
      b = t ∨ SatClause x c := by
  constructor
  · rintro ⟨l,hl,hs⟩
    rcases Finset.mem_insert.mp hl with h | h
    · subst l
      exact Or.inl (by simpa [setPivot] using hs)
    · exact Or.inr ((pivotFreeSat_iff x v b c free).1 ⟨l,h,hs⟩)
  · rintro (h | h)
    · exact ⟨(v,t),Finset.mem_insert_self _ _,by simpa [setPivot] using h⟩
    · obtain ⟨l,hl,hs⟩ := (pivotFreeSat_iff x v b c free).2 h
      exact ⟨l,Finset.mem_insert_of_mem hl,hs⟩

def pivotSource {n : Nat} (v : Fin n) (R P Q : List (Clause n)) :
    List (Clause n) :=
  (R ++ P.map (insert (v,true))) ++ Q.map (insert (v,false))

def pivotProject {n : Nat} (R P Q : List (Clause n)) :
    List (Clause n) :=
  R ++ P.flatMap (fun p => Q.map (fun q => p ∪ q))

theorem pivotSourceSat_iff {n : Nat} (v : Fin n) (x : Assignment n)
    (R P Q : List (Clause n)) (b : Bool)
    (rFree : ∀ c ∈ R, PivotFree v c)
    (pFree : ∀ c ∈ P, PivotFree v c)
    (qFree : ∀ c ∈ Q, PivotFree v c) :
    SatAll (setPivot x v b) (pivotSource v R P Q) ↔
      SatAll x R ∧ (∀ p ∈ P, b = true ∨ SatClause x p) ∧
      (∀ q ∈ Q, b = false ∨ SatClause x q) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro c hc
      exact (pivotFreeSat_iff x v b c (rFree c hc)).1
        (h c (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))))
    · intro p hp
      exact (pivotInsertSat_iff x v b true p (pFree p hp)).1
        (h _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr
          (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))))))
    · intro q hq
      exact (pivotInsertSat_iff x v b false q (qFree q hq)).1
        (h _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q,hq,rfl⟩))))
  · rintro ⟨hr,hp,hq⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact (pivotFreeSat_iff x v b c (rFree c hc)).2 (hr c hc)
      · obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hc
        exact (pivotInsertSat_iff x v b true p (pFree p hm)).2 (hp p hm)
    · obtain ⟨q,hm,rfl⟩ := List.mem_map.mp hc
      exact (pivotInsertSat_iff x v b false q (qFree q hm)).2 (hq q hm)

theorem pivotProjectSat_iff {n : Nat} (x : Assignment n)
    (R P Q : List (Clause n)) :
    SatAll x (pivotProject R P Q) ↔
      SatAll x R ∧ ∀ p ∈ P, ∀ q ∈ Q, SatClause x p ∨ SatClause x q := by
  constructor
  · intro h
    refine ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),?_⟩
    intro p hp q hq
    exact (pivotUnionSat_iff x p q).1 (h _ (List.mem_append.mpr
      (Or.inr (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩))))
  · rintro ⟨hr,hpair⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hr c hc
    · obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
      exact (pivotUnionSat_iff x p q).2 (hpair p hp q hq)

-- Global compatibility of the two polarities is sufficient, not just
-- necessary. If a positive tail fails, every negative tail must hold.
theorem pivotProjection_exact {n : Nat} (v : Fin n)
    (x : Assignment n) (R P Q : List (Clause n))
    (rFree : ∀ c ∈ R, PivotFree v c)
    (pFree : ∀ c ∈ P, PivotFree v c)
    (qFree : ∀ c ∈ Q, PivotFree v c) :
    SatAll x (pivotProject R P Q) ↔
      ∃ b : Bool, SatAll (setPivot x v b) (pivotSource v R P Q) := by
  classical
  constructor
  · intro h
    obtain ⟨hr,hpair⟩ := (pivotProjectSat_iff x R P Q).1 h
    by_cases allP : ∀ p ∈ P, SatClause x p
    · exact ⟨false,(pivotSourceSat_iff v x R P Q false rFree pFree qFree).2
        ⟨hr,fun p hp => Or.inr (allP p hp),fun _ _ => Or.inl rfl⟩⟩
    · push_neg at allP
      obtain ⟨p,hp,bad⟩ := allP
      refine ⟨true,(pivotSourceSat_iff v x R P Q true rFree pFree qFree).2
        ⟨hr,fun _ _ => Or.inl rfl,?_⟩⟩
      intro q hq
      exact Or.inr ((hpair p hp q hq).resolve_left bad)
  · rintro ⟨b,h⟩
    obtain ⟨hr,hp,hq⟩ := (pivotSourceSat_iff v x R P Q b rFree pFree qFree).1 h
    apply (pivotProjectSat_iff x R P Q).2
    refine ⟨hr,?_⟩
    intro p pm q qm
    cases b
    · exact Or.inl (by simpa using hp p pm)
    · exact Or.inr (by simpa using hq q qm)

#print axioms pivotProjection_exact


/-! Section41: factorized projection and scope-local reopening.
The same original pivot semantics can be retained without expanding
all pairs. Functional gate auxiliaries are not independent choices. -/

theorem pivotFactor_exact {n : Nat} (x : Assignment n)
    (R P Q : List (Clause n)) :
    SatAll x (pivotProject R P Q) ↔
      SatAll x R ∧ (SatAll x P ∨ SatAll x Q) := by
  classical
  rw [pivotProjectSat_iff]
  constructor
  · rintro ⟨hr,hpair⟩
    refine ⟨hr,?_⟩
    by_cases hp : SatAll x P
    · exact Or.inl hp
    · right
      unfold SatAll at hp
      push_neg at hp
      obtain ⟨p,pm,bad⟩ := hp
      intro q qm
      exact (hpair p pm q qm).resolve_left bad
  · rintro ⟨hr,hp|hq⟩
    · exact ⟨hr,fun p pm _ _ => Or.inl (hp p pm)⟩
    · exact ⟨hr,fun _ _ q qm => Or.inr (hq q qm)⟩

def HoldsFactors {n : Nat} (x : Assignment n)
    (fs : List (Assignment n → Prop)) : Prop :=
  ∀ f ∈ fs, f x

def ScopeFree {n : Nat} (v : Fin n) (f : Assignment n → Prop) : Prop :=
  ∀ x b, f (setPivot x v b) ↔ f x

-- Retain all factors outside the actual pivot support once. Only the
-- active conjunction needs two cofactors. The reverse witness is the
-- selected Boolean cofactor; no oracle for the eliminated bit.
theorem scopedFactorProjection_exact {n : Nat} (v : Fin n)
    (x : Assignment n) (R A : List (Assignment n → Prop))
    (free : ∀ f ∈ R, ScopeFree v f) :
    (HoldsFactors x R ∧
      (HoldsFactors (setPivot x v false) A ∨
       HoldsFactors (setPivot x v true) A)) ↔
    ∃ b : Bool, HoldsFactors (setPivot x v b) (R ++ A) := by
  constructor
  · rintro ⟨hr,ha⟩
    have lift (b : Bool) (h : HoldsFactors (setPivot x v b) A) :
        HoldsFactors (setPivot x v b) (R ++ A) := by
      intro f fm
      rcases List.mem_append.mp fm with hm|hm
      · exact (free f hm x b).2 (hr f hm)
      · exact h f hm
    rcases ha with h|h
    · exact ⟨false,lift false h⟩
    · exact ⟨true,lift true h⟩
  · rintro ⟨b,h⟩
    refine ⟨?_,?_⟩
    · intro f fm
      exact (free f fm x b).1 (h f (List.mem_append.mpr (Or.inl fm)))
    · have ha : HoldsFactors (setPivot x v b) A :=
        fun f fm => h f (List.mem_append.mpr (Or.inr fm))
      cases b
      · exact Or.inl ha
      · exact Or.inr ha

-- A functional gate valuation can be substituted before eliminating
-- genuine choices. Existence of a definitional valuation adds no
-- independent information to the projected predicate.
theorem functionalAuxProjection {S A U : Type*}
    (eval : S → A → U) (bad : S → A → U → Prop) (s : S) :
    (∃ a u, u = eval s a ∧ bad s a u) ↔
    ∃ a, bad s a (eval s a) := by
  constructor
  · rintro ⟨a,u,rfl,h⟩
    exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,eval s a,rfl,h⟩

-- Source-written harmonic charge bound: each accepted acquisition
-- consumes a disjoint interval of remaining integer potential.
def harmonicQ : Nat → ℚ
  | 0 => 0
  | n+1 => harmonicQ n + 1 / ((n+1 : Nat) : ℚ)

theorem harmonicIntervalLower (b d N : Nat)
    (h : b+d ≤ N) (hN : 0 < N) :
    (d : ℚ) / (N : ℚ) ≤ harmonicQ (b+d) - harmonicQ b := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsmall : b+d ≤ N := by omega
    have prev := ih hsmall
    have hpos : (0 : ℚ) < ((b+d+1 : Nat) : ℚ) := by positivity
    have hle : ((b+d+1 : Nat) : ℚ) ≤ (N : ℚ) := by exact_mod_cast h
    have term : (1 : ℚ) / (N : ℚ) ≤ 1 / ((b+d+1 : Nat) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) hpos hle
    rw [Nat.add_succ, harmonicQ]
    push_cast at *
    rw [add_div]
    linarith

theorem harmonicDropLower (a b : Nat) (h : b ≤ a) (ha : 0 < a) :
    ((a-b : Nat) : ℚ) / (a : ℚ) ≤ harmonicQ a - harmonicQ b := by
  have e : b+(a-b) = a := by omega
  have hh := harmonicIntervalLower b (a-b) a (by omega) ha
  simpa only [e] using hh

theorem chargedHarmonicStep (P w : ℚ) (a b : Nat)
    (hp : 0 ≤ P) (ha : 0 < a) (hab : b ≤ a)
    (charge : w*(a : ℚ) ≤ P*((a-b : Nat) : ℚ)) :
    w ≤ P*(harmonicQ a-harmonicQ b) := by
  have ap : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  calc
    w ≤ (P*((a-b : Nat) : ℚ))/(a : ℚ) := (le_div_iff₀ ap).2 charge
    _ = P*(((a-b : Nat) : ℚ)/(a : ℚ)) := by ring
    _ ≤ P*(harmonicQ a-harmonicQ b) :=
      mul_le_mul_of_nonneg_left (harmonicDropLower a b hab ha) hp

-- This recursive ledger describes complete charged stages, including the
-- last. No complexity conclusion unless the original policy supplies
-- the charge inequality and starts at the original potential.
def ChargedStages (P : ℚ) : Nat → List (ℚ × Nat) → Prop
  | a, [] => a = 0
  | a, (w,b)::rest =>
      0 < a ∧ b ≤ a ∧ 0 < w ∧
      w*(a : ℚ) ≤ P*((a-b : Nat) : ℚ) ∧
      ChargedStages P b rest

def stageWork : List (ℚ × Nat) → ℚ
  | [] => 0
  | (w,_)::rest => w + stageWork rest

theorem chargedStagesHarmonic (P : ℚ) (hp : 0 ≤ P)
    (a : Nat) (stages : List (ℚ × Nat))
    (h : ChargedStages P a stages) :
    stageWork stages ≤ P*harmonicQ a := by
  induction stages generalizing a with
  | nil =>
    have e : a = 0 := h
    subst a
    simp [stageWork,harmonicQ]
  | cons stage rest ih =>
    rcases stage with ⟨w,b⟩
    obtain ⟨ha,hab,_,charge,tail⟩ := h
    have first := chargedHarmonicStep P w a b hp ha hab charge
    have later := ih b tail
    simp only [stageWork]
    linarith

#print axioms pivotFactor_exact
#print axioms scopedFactorProjection_exact
#print axioms functionalAuxProjection
#print axioms chargedStagesHarmonic


/-! Section42: no-growth and bounded active-scope acquisition on the
same original resolution carrier. The representation bound is uniform
for admitted stages; existence of a complete admission order is not
claimed for arbitrary SAT. -/

def Tautological {n : Nat} (c : Clause n) : Prop :=
  ∃ l ∈ c, flip l ∈ c

theorem tautologicalSat {n : Nat} (x : Assignment n) (c : Clause n)
    (h : Tautological c) : SatClause x c := by
  obtain ⟨l,hl,hf⟩ := h
  by_cases e : x l.1 = l.2
  · exact ⟨l,hl,e⟩
  · refine ⟨flip l,hf,?_⟩
    cases hb : l.2 <;> cases hx : x l.1 <;> simp_all [flip]

-- The retained set, after deduplication, is literally a subset of the
-- original tails. No cardinality bound on the raw cross product needed.
theorem noGrowthUnionSubset {n : Nat} (P Q D : Finset (Clause n))
    (origin : ∀ d ∈ D, ∃ p ∈ P, ∃ q ∈ Q, d = p ∪ q)
    (admitted : ∀ p ∈ P, ∀ q ∈ Q,
      ¬ Tautological (p ∪ q) → p ⊆ q ∨ q ⊆ p)
    (clean : ∀ d ∈ D, ¬ Tautological d) :
    D ⊆ P ∪ Q := by
  intro d hd
  obtain ⟨p,hp,q,hq,rfl⟩ := origin d hd
  rcases admitted p hp q hq (clean _ hd) with h | h
  · rw [Finset.union_eq_right.mpr h]
    exact Finset.mem_union.mpr (Or.inr hq)
  · rw [Finset.union_eq_left.mpr h]
    exact Finset.mem_union.mpr (Or.inl hp)

theorem noGrowthUnionCard {n : Nat} (P Q D : Finset (Clause n))
    (origin : ∀ d ∈ D, ∃ p ∈ P, ∃ q ∈ Q, d = p ∪ q)
    (admitted : ∀ p ∈ P, ∀ q ∈ Q,
      ¬ Tautological (p ∪ q) → p ⊆ q ∨ q ⊆ p)
    (clean : ∀ d ∈ D, ¬ Tautological d) :
    D.card ≤ (P ∪ Q).card :=
  Finset.card_le_card (noGrowthUnionSubset P Q D origin admitted clean)

-- Each forbidden local assignment excludes precisely its own row on
-- the original coordinate map, not every extension of a different row.
def localBlock {n k : Nat} (coord : Fin k → Fin n)
    (row : Fin k → Bool) : Clause n :=
  Finset.univ.image (fun j => (coord j,!row j))

theorem localBlock_exact {n k : Nat} (coord : Fin k → Fin n)
    (row : Fin k → Bool) (x : Assignment n) :
    SatClause x (localBlock coord row) ↔
      (fun j => x (coord j)) ≠ row := by
  classical
  constructor
  · rintro ⟨l,hl,hs⟩ e
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
    have same := congrFun e j
    cases h : row j <;> simp_all
  · intro ne
    have diff : ∃ j, x (coord j) ≠ row j := by
      by_contra hh
      push_neg at hh
      exact ne (funext hh)
    obtain ⟨j,hj⟩ := diff
    refine ⟨(coord j,!row j),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    cases h : row j <;> cases hx : x (coord j) <;> simp_all

theorem localForbiddenRows_exact {n k : Nat} (coord : Fin k → Fin n)
    (allowed : (Fin k → Bool) → Prop) (rows : List (Fin k → Bool))
    (exactRows : ∀ r, r ∈ rows ↔ ¬ allowed r) (x : Assignment n) :
    SatAll x (rows.map (localBlock coord)) ↔
      allowed (fun j => x (coord j)) := by
  classical
  constructor
  · intro h
    by_contra bad
    let r : Fin k → Bool := fun j => x (coord j)
    have rm : r ∈ rows := (exactRows r).2 bad
    have sat := h _ (List.mem_map.mpr ⟨r,rm,rfl⟩)
    exact (localBlock_exact coord r x).1 sat rfl
  · intro good c cm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp cm
    apply (localBlock_exact coord r x).2
    intro e
    exact (exactRows r).1 rm (e ▸ good)

-- The actual support cap makes every admitted local table bounded
-- by its original grade. Sum growth, rather than repeatedly taking a
-- new logarithm of an already enlarged formula.
def VolumeStages (inc : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | v, w::ws => w ≤ v+inc ∧ VolumeStages inc w ws

theorem volumeStagesBound (inc v : Nat) (ws : List Nat)
    (h : VolumeStages inc v ws) :
    ∀ w ∈ ws, w ≤ v + ws.length*inc := by
  induction ws generalizing v with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hz,tail⟩ := h
    intro w wm
    rcases List.mem_cons.mp wm with e|e
    · subst w
      simp only [List.length_cons,Nat.succ_mul]
      omega
    · have bound := ih z tail w e
      simp only [List.length_cons,Nat.succ_mul]
      omega

theorem admittedUnitDropCharge (w W W' Q U : Nat)
    (hw : w ≤ Q) (hW : W ≤ U) (drop : W' < W) :
    w*W ≤ (Q*U)*(W-W') := by
  have positive : 1 ≤ W-W' := by omega
  calc
    w*W ≤ Q*U := Nat.mul_le_mul hw hW
    _ = (Q*U)*1 := by simp
    _ ≤ (Q*U)*(W-W') := Nat.mul_le_mul_left _ positive

#print axioms noGrowthUnionSubset
#print axioms localForbiddenRows_exact
#print axioms volumeStagesBound
#print axioms admittedUnitDropCharge


-- Existing SCC implication geometry, used as a source-authorized affine
-- chart even when nonbinary clauses remain. A path must consist of
-- sound arcs; no assertion of equality from connectivity alone.
def LiteralHolds {n : Nat} (x : Assignment n) (l : Literal n) : Prop :=
  x l.1 = l.2

theorem binaryImplicationSound {n : Nat} (x : Assignment n)
    (a b : Literal n) (h : SatClause x ({flip a,b} : Clause n)) :
    LiteralHolds x a → LiteralHolds x b := by
  intro ha
  obtain ⟨l,hm,hs⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with e|e
  · subst l
    change x a.1 = a.2 at ha
    cases hb : a.2 <;> simp_all [flip]
  · subst l
    exact hs

theorem implicationPathSound {n : Nat} (x : Assignment n)
    (arc : Literal n → Literal n → Prop)
    (sound : ∀ a b, arc a b → LiteralHolds x a → LiteralHolds x b)
    (a b : Literal n) (path : Relation.ReflTransGen arc a b) :
    LiteralHolds x a → LiteralHolds x b := by
  intro ha
  induction path with
  | refl => exact ha
  | tail _ edge ih => exact sound _ _ edge ih

theorem mutualImplicationPhase {n : Nat} (x : Assignment n)
    (a b : Literal n)
    (ab : LiteralHolds x a → LiteralHolds x b)
    (ba : LiteralHolds x b → LiteralHolds x a) :
    (x a.1 == a.2) = (x b.1 == b.2) := by
  cases ha : x a.1 <;> cases hb : x b.1 <;>
    cases sa : a.2 <;> cases sb : b.2 <;>
      simp_all [LiteralHolds]

theorem complementaryImplicationContradiction {n : Nat}
    (x : Assignment n) (a : Literal n)
    (ab : LiteralHolds x a → LiteralHolds x (flip a))
    (ba : LiteralHolds x (flip a) → LiteralHolds x a) : False := by
  have h := mutualImplicationPhase x a (flip a) ab ba
  cases ha : x a.1 <;> cases hb : a.2 <;> simp_all [flip]

#print axioms binaryImplicationSound
#print axioms implicationPathSound
#print axioms mutualImplicationPhase



/-! §46. Affine-clause projection in forbidden-flat coordinates.
Beame and Sun, SAT 2026, DOI 10.4230/LIPIcs.SAT.2026.5,
arXiv:2605.15002v2 (affine resolution and elimination).
The following is the DASHI integration in the existing pivot owner.
No bound on global affine proof search is assumed. -/

structure ForbiddenPort (n : Nat) where
  support : Assignment n → Prop
  forbiddenBit : Assignment n → Bool

def PortAllows {n : Nat} (x : Assignment n) (b : Bool)
    (p : ForbiddenPort n) : Prop :=
  ¬ (p.support x ∧ p.forbiddenBit x = b)

def PortCompatible {n : Nat} (x : Assignment n)
    (p q : ForbiddenPort n) : Prop :=
  ¬ (p.support x ∧ q.support x ∧
      p.forbiddenBit x ≠ q.forbiddenBit x)

-- The complete residual is the absence of BOTH forbidden bits.
-- A reverse extension is computed by choosing the other bit of any
-- supported port, or either bit when no support is inhabited.
theorem forbiddenPortsProjection_exact {n : Nat} (x : Assignment n)
    (A : List (ForbiddenPort n)) :
    (∀ p ∈ A, ∀ q ∈ A, PortCompatible x p q) ↔
      ∃ b : Bool, ∀ p ∈ A, PortAllows x b p := by
  classical
  constructor
  · intro h
    by_cases active : ∃ p ∈ A, p.support x
    · obtain ⟨p,hp,hs⟩ := active
      refine ⟨!(p.forbiddenBit x),?_⟩
      intro q hq bad
      have same : p.forbiddenBit x = q.forbiddenBit x := by
        by_contra ne
        exact h p hp q hq ⟨hs,bad.1,ne⟩
      have eq := same.trans bad.2
      cases he : p.forbiddenBit x <;> simp [he] at eq
    · refine ⟨false,?_⟩
      intro p hp bad
      exact active ⟨p,hp,bad.1⟩
  · rintro ⟨b,h⟩ p hp q hq bad
    have np : p.forbiddenBit x ≠ b :=
      fun eq => h p hp ⟨bad.1,eq⟩
    have nq : q.forbiddenBit x ≠ b :=
      fun eq => h q hq ⟨bad.2.1,eq⟩
    cases hb : b <;> cases he : p.forbiddenBit x <;>
      cases hf : q.forbiddenBit x <;> simp_all

-- General Boolean cofactor statement: the active port representation
-- must itself be exact on both actual pivot settings, and outside
-- factors must be pivot-free. This weld uses the earlier projection.
theorem affinePortCompletion_exact {n : Nat} (v : Fin n)
    (x : Assignment n) (R F : List (Assignment n → Prop))
    (A : List (ForbiddenPort n))
    (free : ∀ f ∈ R, ScopeFree v f)
    (chart : ∀ b : Bool, HoldsFactors (setPivot x v b) F ↔
      ∀ p ∈ A, PortAllows x b p) :
    (HoldsFactors x R ∧ (∀ p ∈ A, ∀ q ∈ A, PortCompatible x p q)) ↔
      ∃ b : Bool, HoldsFactors (setPivot x v b) (R ++ F) := by
  rw [← scopedFactorProjection_exact v x R F free]
  rw [chart false, chart true, forbiddenPortsProjection_exact x A]
  constructor
  · rintro ⟨hr,b,hb⟩
    cases b
    · exact ⟨hr,Or.inl hb⟩
    · exact ⟨hr,Or.inr hb⟩
  · rintro ⟨hr,h|h⟩
    · exact ⟨hr,false,h⟩
    · exact ⟨hr,true,h⟩

-- The additional disagreement equation is essential for an affine
-- port intersection. Boolean inequality is XOR=true.
theorem oppositeAffineBits {X : Type*} (x : X)
    (a d : X → Bool) (b c : Bool) :
    ((a x != b) ≠ (d x != c)) ↔
      ((a x != d x) != (b != c)) = true := by
  cases ha : a x <;> cases hd : d x <;>
    cases b <;> cases c <;> simp [ha,hd]

-- Union of two parallel cosets with distinct RHS vectors. Preserve
-- equal-RHS rows; combine differing rows with a distinguished
-- differing row; its free bit then selects the original coset.
def CosetRows {I X : Type*} (f : I → X → Bool) (p : I → Bool)
    (x : X) : Prop := ∀ j, f j x = p j

def CosetCompletion {I X : Type*} (f : I → X → Bool)
    (p q : I → Bool) (i : I) (x : X) : Prop :=
  ∀ j, if p j = q j then f j x = p j
       else (f j x != f i x) = (p j != p i)

theorem parallelCosetUnion_exact {I X : Type*} (f : I → X → Bool)
    (p q : I → Bool) (i : I) (different : p i ≠ q i) (x : X) :
    CosetCompletion f p q i x ↔ CosetRows f p x ∨ CosetRows f q x := by
  constructor
  · intro h
    by_cases e : f i x = p i
    · left
      intro j
      have hj := h j
      split at hj
      · exact hj
      · rw [e] at hj
        cases h1 : f j x <;> cases h2 : p j <;>
          cases h3 : p i <;> simp_all
    · right
      have e' : f i x = q i := by
        cases h1 : f i x <;> cases h2 : p i <;>
          cases h3 : q i <;> simp_all
      intro j
      have hj := h j
      split at hj
      · rename_i equal
        exact hj.trans equal
      · rename_i unequal
        rw [e'] at hj
        cases h1 : f j x <;> cases h2 : p j <;>
          cases h3 : q j <;> cases h4 : p i <;>
          cases h5 : q i <;> simp_all
  · intro h j
    by_cases equal : p j = q j
    · rw [if_pos equal]
      exact h.elim (fun hp => hp j) (fun hq => (hq j).trans equal.symm)
    · rw [if_neg equal]
      rcases h with hp|hq
      · rw [hp j,hp i]
      · rw [hq j,hq i]
        cases h1 : p j <;> cases h2 : q j <;>
          cases h3 : p i <;> cases h4 : q i <;> simp_all

#print axioms forbiddenPortsProjection_exact
#print axioms affinePortCompletion_exact
#print axioms oppositeAffineBits
#print axioms parallelCosetUnion_exact




/-! Reverse test: quadratic Boolean graph (Veronese features).
If a != b, the difference of their full degree<=2 feature vectors
determines the unordered pair. Hence no two distinct pairs of graph
points have equal XOR, so an affine flat contained in this graph has
at most two points. This is a representation-size theorem, NOT a
lower bound for algorithms which retain functional auxiliary wires. -/

theorem quadraticAnchorBit (a b u v w z : Bool)
    (different : a ≠ b)
    (linear : (u != v) = (w != z))
    (quadratic : ((a && u) != (b && v)) =
      ((a && w) != (b && z))) :
    u = w ∧ v = z := by
  cases a <;> cases b <;> cases u <;> cases v <;>
    cases w <;> cases z <;> simp_all

theorem quadraticDifferenceUnique {n : Nat}
    (a b c d : Assignment n) (different : a ≠ b)
    (linear : ∀ i, (a i != b i) = (c i != d i))
    (quadratic : ∀ i j, ((a i && a j) != (b i && b j)) =
      ((c i && c j) != (d i && d j))) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have distinctCoordinate : ∃ i, a i ≠ b i := by
    by_contra h
    push_neg at h
    exact different (funext h)
  obtain ⟨i,hi⟩ := distinctCoordinate
  have aligned (u v : Assignment n)
      (start : a i = u i)
      (lin : ∀ j, (a j != b j) = (u j != v j))
      (quad : ∀ j, ((a i && a j) != (b i && b j)) =
        ((u i && u j) != (v i && v j))) :
      a = u ∧ b = v := by
    have finish : b i = v i := by
      have h := lin i
      rw [← start] at h
      cases ha : a i <;> cases hb : b i <;>
        cases hv : v i <;> simp_all
    have point (j : Fin n) : a j = u j ∧ b j = v j := by
      have q := quad j
      rw [← start, ← finish] at q
      exact quadraticAnchorBit (a i) (b i) (a j) (b j) (u j) (v j)
        hi (lin j) q
    exact ⟨funext (fun j => (point j).1),funext (fun j => (point j).2)⟩
  by_cases h : a i = c i
  · exact Or.inl (aligned c d h linear (quadratic i))
  · have h' : a i = d i := by
      have l := linear i
      cases ha : a i <;> cases hb : b i <;>
        cases hc : c i <;> cases hd : d i <;> simp_all
    have lin : ∀ j, (a j != b j) = (d j != c j) := by
      intro j
      have l := linear j
      cases hc : c j <;> cases hd : d j <;> simp_all
    have quad : ∀ j, ((a i && a j) != (b i && b j)) =
        ((d i && d j) != (c i && c j)) := by
      intro j
      have q := quadratic i j
      cases hc : (c i && c j) <;>
        cases hd : (d i && d j) <;> simp_all
    exact Or.inr (aligned d c h' lin quad)

def flatCoverUnion {X : Type*} [DecidableEq X] :
    List (Finset X) → Finset X
  | [] => ∅
  | A::As => A ∪ flatCoverUnion As

theorem flatCoverUnion_mem {X : Type*} [DecidableEq X]
    (F : List (Finset X)) (x : X) :
    x ∈ flatCoverUnion F ↔ ∃ A ∈ F, x ∈ A := by
  induction F with
  | nil => simp [flatCoverUnion]
  | cons A As ih =>
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · exact ⟨A,by simp,h⟩
      · obtain ⟨B,hB,hx⟩ := ih.mp h
        exact ⟨B,List.mem_cons_of_mem _ hB,hx⟩
    · rintro ⟨B,hB,hx⟩
      rcases List.mem_cons.mp hB with e|e
      · subst B
        exact Finset.mem_union.mpr (Or.inl hx)
      · exact Finset.mem_union.mpr (Or.inr (ih.mpr ⟨B,e,hx⟩))

theorem smallFlatCoverCard {X : Type*} [DecidableEq X]
    (F : List (Finset X))
    (small : ∀ A ∈ F, A.card ≤ 2) :
    (flatCoverUnion F).card ≤ 2*F.length := by
  induction F with
  | nil => simp [flatCoverUnion]
  | cons A As ih =>
    have tail : ∀ B ∈ As, B.card ≤ 2 :=
      fun B h => small B (List.mem_cons_of_mem _ h)
    have a := small A (by simp)
    have b := ih tail
    calc
      (flatCoverUnion (A::As)).card ≤ A.card + (flatCoverUnion As).card :=
        Finset.card_union_le _ _
      _ ≤ 2 + 2*As.length := Nat.add_le_add a b
      _ = 2*(A::As).length := by simp; omega

theorem exactFlatCoverLower {X : Type*} [DecidableEq X]
    (G : Finset X) (F : List (Finset X))
    (cover : ∀ x ∈ G, ∃ A ∈ F, x ∈ A)
    (small : ∀ A ∈ F, A.card ≤ 2) :
    G.card ≤ 2*F.length := by
  have incl : G ⊆ flatCoverUnion F := by
    intro x hx
    exact (flatCoverUnion_mem F x).2 (cover x hx)
  exact (Finset.card_le_card incl).trans (smallFlatCoverCard F small)

#print axioms quadraticAnchorBit
#print axioms quadraticDifferenceUnique
#print axioms exactFlatCoverLower




/-! §47 exact minimized original defect. Each active tail demands one
Boolean pivot value. Min-sum/bucket elimination is classical (Dechter
1999); the independent-block signed demand integration is DASHI.
The minimum is attained by a literal Boolean assignment, not a relaxed
energy bound. -/
namespace DemandCompletion

def cost (positive negative : Nat) (b : Bool) : Nat :=
  if b then negative else positive

def choose (positive negative : Nat) : Bool := decide (negative < positive)

theorem choose_exact (p q : Nat) :
    cost p q (choose p q) = min p q := by
  by_cases h : q < p
  · simp [choose,cost,h,Nat.min_eq_right (Nat.le_of_lt h)]
  · have e : p ≤ q := by omega
    simp [choose,cost,h,Nat.min_eq_left e]

theorem min_le_cost (p q : Nat) (b : Bool) :
    min p q ≤ cost p q b := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

def demands (a : List (Bool × Bool)) (b : Bool) : Nat :=
  (a.filter (fun z => z.1 && (z.2 == b))).length

def occurrenceCost (a : List (Bool × Bool)) (b : Bool) : Nat :=
  (a.filter (fun z => z.1 && (z.2 != b))).length

theorem occurrenceCost_exact (a : List (Bool × Bool)) (b : Bool) :
    occurrenceCost a b = cost (demands a true) (demands a false) b := by
  cases b <;> induction a with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨active,sign⟩
    cases active <;> cases sign <;>
      simp [occurrenceCost,demands,cost] at * <;> omega

def blockCost {n : Nat} (outside : Nat) (a : Fin n → List (Bool × Bool))
    (b : Assignment n) : Nat :=
  outside + ∑ i, occurrenceCost (a i) (b i)

def blockMinimum {n : Nat} (outside : Nat) (a : Fin n → List (Bool × Bool)) : Nat :=
  outside + ∑ i, min (demands (a i) true) (demands (a i) false)

def reopen {n : Nat} (a : Fin n → List (Bool × Bool)) : Assignment n :=
  fun i => choose (demands (a i) true) (demands (a i) false)

theorem blockMinimum_attained {n : Nat} (outside : Nat)
    (a : Fin n → List (Bool × Bool)) :
    blockCost outside a (reopen a) = blockMinimum outside a := by
  simp [blockCost,blockMinimum,reopen,occurrenceCost_exact,choose_exact]

theorem blockMinimum_lower {n : Nat} (outside : Nat)
    (a : Fin n → List (Bool × Bool)) (b : Assignment n) :
    blockMinimum outside a ≤ blockCost outside a b := by
  unfold blockCost blockMinimum
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  rw [occurrenceCost_exact]
  exact min_le_cost _ _ _

-- The original clause (pivot or tail) is false exactly when the tail
-- is false and the pivot is not the demanded value.
theorem clauseDemand_exact {n : Nat} (x : PNPFixedSourceGain.Assignment n)
    (v : Fin n) (sign : Bool) (tail : List (PNPFixedSourceGain.Literal n)) :
    !PNPFixedSourceGain.evalClause x ((v,sign)::tail) =
      (!PNPFixedSourceGain.evalClause x tail && (x v != sign)) := by
  cases hv : x v <;> cases sign <;>
    cases ht : PNPFixedSourceGain.evalClause x tail <;>
    simp [PNPFixedSourceGain.evalClause,hv] at ht ⊢ <;> simp_all

-- Concrete consumer exit for the whole grouped original. An exact
-- source partition must establish the given occurrence-count identity.
-- Reopening is pointwise and does not require materialized resolvents.
theorem originalMinimum_exact {n : Nat} {X : Type*}
    (original : X → Assignment n → Nat)
    (outside : X → Nat) (ports : X → Fin n → List (Bool × Bool))
    (split : ∀ x b, original x b = blockCost (outside x) (ports x) b)
    (x : X) :
    (original x (reopen (ports x)) = blockMinimum (outside x) (ports x)) ∧
      ∀ b, blockMinimum (outside x) (ports x) ≤ original x b := by
  constructor
  · rw [split]
    exact blockMinimum_attained _ _
  · intro b
    rw [split]
    exact blockMinimum_lower _ _ _

theorem originalZero_iff {n : Nat} {X : Type*}
    (original : X → Assignment n → Nat)
    (outside : X → Nat) (ports : X → Fin n → List (Bool × Bool))
    (split : ∀ x b, original x b = blockCost (outside x) (ports x) b)
    (x : X) :
    blockMinimum (outside x) (ports x) = 0 ↔
      ∃ b, original x b = 0 := by
  obtain ⟨hit,lower⟩ := originalMinimum_exact original outside ports split x
  constructor
  · intro h
    exact ⟨reopen (ports x),hit.trans h⟩
  · rintro ⟨b,h⟩
    have e := lower b
    omega

#print axioms choose_exact
#print axioms blockMinimum_attained
#print axioms originalZero_iff


-- Reverse weld: arbitrary Boolean clause tails A,B retain their
-- original defect after introducing one private complementary bit.
-- This is a literal two-clause split, not a hardness proof for all
-- possible independently acquired charts.
def splitDefect (A B y : Bool) : Nat :=
  (if A || y then 0 else 1) + (if B || !y then 0 else 1)

def originalDefect (A B : Bool) : Nat := if A || B then 0 else 1

theorem splitDefect_attained (A B : Bool) :
    splitDefect A B (!A) = originalDefect A B := by
  cases A <;> cases B <;> rfl

theorem splitDefect_lower (A B y : Bool) :
    originalDefect A B ≤ splitDefect A B y := by
  cases A <;> cases B <;> cases y <;> decide

theorem arbitrarySplitSum_exact {n : Nat} (A B : Fin n → Bool) :
    (∑ i, splitDefect (A i) (B i) (!(A i))) =
      ∑ i, originalDefect (A i) (B i) := by
  simp [splitDefect_attained]

theorem arbitrarySplitSum_lower {n : Nat} (A B y : Fin n → Bool) :
    (∑ i, originalDefect (A i) (B i)) ≤
      ∑ i, splitDefect (A i) (B i) (y i) := by
  apply Finset.sum_le_sum
  intro i _
  exact splitDefect_lower _ _ _

#print axioms arbitrarySplitSum_exact
#print axioms arbitrarySplitSum_lower


/-! §52: exact signed butterfly in the literal Boolean chart.
The C3 cube donor uses a different character group; its separable
axis/inversion discipline is reused, not its order-three phases. -/
def demandButterfly (a b : Int) : Int × Int := (a+b,a-b)

theorem demandButterfly_twice (a b : Int) :
    demandButterfly (demandButterfly a b).1 (demandButterfly a b).2 =
      (2*a,2*b) := by
  unfold demandButterfly
  congr 1 <;> omega

-- The local minimum must be evaluated after recovering both signed
-- demand channels. This is the same actual literal block minimum.
theorem spectralDemand_attained {n : Nat} (outside : Nat)
    (a : Fin n → List (Bool × Bool))
    (p q : Fin n → Nat)
    (hp : ∀ i, p i=demands (a i) true)
    (hq : ∀ i, q i=demands (a i) false) :
    blockCost outside a (reopen a) = outside + ∑ i, min (p i) (q i) := by
  rw [blockMinimum_attained]
  simp [blockMinimum,hp,hq]

-- Two translated unit sources have identical Fourier powers and
-- opposite true zero locations. Parseval energy is not a decision
-- statistic, even for an easy original literal source.
theorem demandPhaseBlindReverse :
    (demandButterfly 1 0).1^2=(demandButterfly 0 1).1^2 ∧
    (demandButterfly 1 0).2^2=(demandButterfly 0 1).2^2 ∧
    (1 : Int)≠0 := by decide

-- The scaled Walsh coefficient of the indicator of a single point:
-- tensor the one-coordinate coefficient ±1. Every coefficient is
-- nonzero, regardless of the sparsity of the original unit defect.
def pointCoefficient : List Bool → List Bool → Int
  | b::bs, a::as => (if a && b then -1 else 1)*pointCoefficient bs as
  | _,_ => 1

theorem pointCoefficient_square (bs as : List Bool) :
    pointCoefficient bs as ^ 2 = 1 := by
  induction bs generalizing as with
  | nil => simp [pointCoefficient]
  | cons b bs ih =>
      cases as with
      | nil => simp [pointCoefficient]
      | cons a as =>
          cases a <;> cases b <;> simp [pointCoefficient,mul_pow,ih]

theorem pointCoefficient_nonzero (bs as : List Bool) :
    pointCoefficient bs as ≠ 0 := by
  intro h
  have e := pointCoefficient_square bs as
  simp [h] at e

#print axioms demandButterfly_twice
#print axioms spectralDemand_attained
#print axioms demandPhaseBlindReverse
#print axioms pointCoefficient_nonzero


/-! §53: a paid choice of interchangeable consumer representations.
The caller pays acquisition of the two ceilings, not both executions.
The ceiling hypotheses concern the actual metered implementations. -/
def chooseCeiling (g w : Nat) : Bool := decide (g≤w)

theorem chosenCeiling_exact (g w : Nat) :
    (if chooseCeiling g w then g else w)=min g w := by
  by_cases h : g≤w
  · simp [chooseCeiling,h,Nat.min_eq_left h]
  · have h' : w≤g := by omega
    simp [chooseCeiling,h,Nat.min_eq_right h']

theorem chosenBlock_paid (g w actualG actualW selector : Nat)
    (hg : actualG≤g) (hw : actualW≤w) :
    selector + (if chooseCeiling g w then actualG else actualW) ≤
      selector + min g w := by
  by_cases h : g≤w
  · simpa [chooseCeiling,h,Nat.min_eq_left h] using Nat.add_le_add_left hg selector
  · have h' : w≤g := by omega
    simpa [chooseCeiling,h,Nat.min_eq_right h'] using Nat.add_le_add_left hw selector

theorem chosenBlock_consumer {A : Type} (g w : Nat) (gray walsh expected : A)
    (hg : gray=expected) (hw : walsh=expected) :
    (if chooseCeiling g w then gray else walsh)=expected := by
  simp [hg,hw]

-- For adjacent Gray slots with multiplicities p≥q, placing the
-- cheaper coordinate first minimizes their weighted contribution.
theorem grayAdjacentSwap (a b p q : Nat) (hab : a≤b) (hqp : q≤p) :
    a*p+b*q≤b*p+a*q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hqp
  simp only [Nat.add_mul,Nat.mul_add]
  omega

#print axioms chosenCeiling_exact
#print axioms chosenBlock_paid
#print axioms chosenBlock_consumer
#print axioms grayAdjacentSwap

end DemandCompletion




/-! §48: local factor-tree message, exactly attained. Classical
min-sum / tree structured CSP. Child subtree costs are independent
given the parent value; no universal bounded-treewidth assumption. -/
namespace ForestCompletion

def flagCost (already : Bool) (b : Bool) : Nat :=
  if already || b then 0 else 1

-- A child may supply satisfaction, or not. Its two conditional
-- subtree costs can differ by arbitrary nonnegative integers.
def clauseCost (already : Bool) (a : List (Nat × Nat))
    (b : List Bool) : Nat :=
  match a,b with
  | [],_ => if already then 0 else 1
  | (p,q)::as,z::zs =>
      (if z then q else p) + clauseCost (already || z) as zs
  | _::_,[] => 0

def minMessage : List (Nat × Nat) → Bool → Nat
  | [],already => if already then 0 else 1
  | (p,q)::as,already =>
    min (p + minMessage as already) (q + minMessage as true)

def messageChoice : List (Nat × Nat) → Bool → List Bool
  | [],_ => []
  | (p,q)::as,already =>
    if q + minMessage as true < p + minMessage as already then
      true :: messageChoice as true
    else false :: messageChoice as already

theorem messageChoice_length (a : List (Nat × Nat)) (s : Bool) :
    (messageChoice a s).length = a.length := by
  induction a generalizing s with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨p,q⟩
    simp only [messageChoice]
    split <;> simp [ih]

theorem message_attained (a : List (Nat × Nat)) (s : Bool) :
    clauseCost s a (messageChoice a s) = minMessage a s := by
  induction a generalizing s with
  | nil => cases s <;> rfl
  | cons h t ih =>
    rcases h with ⟨p,q⟩
    simp only [messageChoice,minMessage]
    split
    · rename_i h
      simp [clauseCost,ih,Nat.min_eq_right (Nat.le_of_lt h)]
    · rename_i h
      have le : p + minMessage t s ≤ q + minMessage t true := by omega
      simp [clauseCost,ih,Nat.min_eq_left le]

theorem message_lower (a : List (Nat × Nat)) (s : Bool)
    (b : List Bool) (len : b.length = a.length) :
    minMessage a s ≤ clauseCost s a b := by
  induction a generalizing s b with
  | nil => simp [minMessage,clauseCost]
  | cons h t ih =>
    rcases h with ⟨p,q⟩
    cases b with
    | nil => simp at len
    | cons z zs =>
      have l : zs.length = t.length := by simpa using len
      cases z
      · exact (min_le_left _ _).trans (Nat.add_le_add_left (ih s zs l) p)
      · exact (min_le_right _ _).trans (Nat.add_le_add_left (ih true zs l) q)

-- If a root has disjoint child subtrees then exact conditional
-- minima add; reopening uses one optimum of each child.
theorem independentChildren_attained {n : Nat}
    (cost : Fin n → Bool → Nat) (pick : Fin n → Bool)
    (h : ∀ i, cost i (pick i) = min (cost i false) (cost i true)) :
    (∑ i, cost i (pick i)) = ∑ i, min (cost i false) (cost i true) := by
  apply Finset.sum_congr rfl
  intro i _
  exact h i

-- A path of duplicated equality-clause occurrences and a positive
-- root unit. Mixed assignments must incur >=2 defect. The proof uses
-- the exact original occurrence semantics, not a local-search bound.
def pathDefect : List Bool → Nat
  | [] => 0
  | [_] => 0
  | a::b::bs => (if a=b then 0 else 2) + pathDefect (b::bs)

theorem pathDefect_mixed (a : Bool) (xs : List Bool)
    (h : ∃ b ∈ xs, b ≠ a) : 2 ≤ pathDefect (a::xs) := by
  induction xs generalizing a with
  | nil => simp at h
  | cons b bs ih =>
    by_cases e : a=b
    · subst b
      have rest : ∃ c ∈ bs, c ≠ a := by
        obtain ⟨c,hc,ne⟩ := h
        rcases List.mem_cons.mp hc with r|r
        · exact False.elim (ne r)
        · exact ⟨c,r,ne⟩
      simpa [pathDefect] using ih a rest
    · simp [pathDefect,e]

def rootedPathDefect (a : Bool) (xs : List Bool) : Nat :=
  (if a then 0 else 1) + pathDefect (a::xs)

theorem rootedPathMixed (a : Bool) (xs : List Bool)
    (h : ∃ b ∈ xs, b ≠ a) : 2 ≤ rootedPathDefect a xs := by
  have e := pathDefect_mixed a xs h
  unfold rootedPathDefect
  omega

theorem repeatedPathZero (a : Bool) (n : Nat) :
    pathDefect (a::List.replicate n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,pathDefect] using ih

theorem allZeroTrap (n : Nat) :
    rootedPathDefect false (List.replicate n false) = 1 := by
  simp [rootedPathDefect,repeatedPathZero]

theorem allOneExit (n : Nat) :
    rootedPathDefect true (List.replicate n true) = 0 := by
  simp [rootedPathDefect,repeatedPathZero]

#print axioms message_attained
#print axioms message_lower
#print axioms rootedPathMixed


-- No recursive branching is needed to compute these messages.
-- Over integer costs and a unit clause penalty, the excess above the
-- independent child minima is either zero or one.
def baseMin : List (Nat × Nat) → Nat
  | [] => 0
  | (p,q)::as => min p q + baseMin as

def canSatisfyAtBase : List (Nat × Nat) → Bool
  | [] => false
  | (p,q)::as => decide (q ≤ p) || canSatisfyAtBase as

theorem minMessage_linear (a : List (Nat × Nat)) (s : Bool) :
    minMessage a s = baseMin a +
      (if s || canSatisfyAtBase a then 0 else 1) := by
  induction a generalizing s with
  | nil => cases s <;> rfl
  | cons h t ih =>
    rcases h with ⟨p,q⟩
    have htrue := ih true
    have hfalse := ih false
    simp only [minMessage,baseMin,canSatisfyAtBase]
    by_cases le : q ≤ p
    · rw [Nat.min_eq_right le]
      cases s <;> cases ht : canSatisfyAtBase t <;>
        simp [htrue,hfalse,ht,le,ih,Nat.min_def] <;> omega
    · have lt : p < q := by omega
      rw [Nat.min_eq_left (Nat.le_of_lt lt)]
      cases s <;> cases ht : canSatisfyAtBase t <;>
        simp [htrue,hfalse,ht,le,ih,Nat.min_def] <;> omega

#print axioms minMessage_linear

end ForestCompletion




/-! §49: replayable conditional SCC consequences, not a solver-specific
refusal. Learning-sensitive backdoors (Dilkina/Gomes/Sabharwal) and
implication graph conflict analysis are prior art. -/
namespace SwitchingCompletion

def LitTrue {n : Nat} (x : Assignment n) (p : Literal n) : Prop :=
  x p.1 = p.2

theorem flip_not_true {n : Nat} (x : Assignment n) (p : Literal n)
    (h : LitTrue x p) : ¬ LitTrue x (flip p) := by
  rcases p with ⟨i,b⟩
  cases b <;> simp [LitTrue,flip] at * <;> simp_all

theorem one_polarity {n : Nat} (x : Assignment n) (p : Literal n) :
    LitTrue x p ∨ LitTrue x (flip p) := by
  rcases p with ⟨i,b⟩
  cases b <;> cases h : x i <;> simp [LitTrue,flip,h]

structure Edge (n : Nat) where
  dest : Literal n
  sourceIndex : Nat

-- Each edge is justified by one original clause. Under falsity of
-- all literals in C that clause is the binary implication u -> v.
def PathOK {n : Nat} (F : List (Clause n)) (C : Clause n) :
    Literal n → Literal n → List (Edge n) → Prop
  | u,v,[] => u=v
  | u,v,e::es =>
    (∃ d, lookup F e.sourceIndex=some d ∧
      d ⊆ insert (flip u) (insert e.dest C)) ∧
      PathOK F C e.dest v es

theorem path_sound {n : Nat} (F : List (Clause n)) (C : Clause n)
    (x : Assignment n) (hF : SatAll x F) (hC : ¬ SatClause x C)
    (u v : Literal n) (es : List (Edge n))
    (ok : PathOK F C u v es) (hu : LitTrue x u) :
    LitTrue x v := by
  induction es generalizing u with
  | nil =>
    have eq : u=v := ok
    simpa [← eq] using hu
  | cons e es ih =>
    obtain ⟨⟨d,hd,sub⟩,rest⟩ := ok
    obtain ⟨p,hp,ht⟩ := hF d (lookup_mem hd)
    have hm := sub hp
    simp only [Finset.mem_insert] at hm
    have he : LitTrue x e.dest := by
      rcases hm with h|h|h
      · subst p
        exact False.elim (flip_not_true x u hu ht)
      · subst p
        exact ht
      · exact False.elim (hC ⟨p,h,ht⟩)
    exact ih e.dest rest he

theorem flip_involutive {n : Nat} (p : Literal n) : flip (flip p)=p := by
  rcases p with ⟨i,b⟩
  cases b <;> rfl

theorem opposingPaths_entail {n : Nat} (F : List (Clause n)) (C : Clause n)
    (p : Literal n) (forward backward : List (Edge n))
    (hf : PathOK F C p (flip p) forward)
    (hb : PathOK F C (flip p) p backward)
    (x : Assignment n) (hF : SatAll x F) : SatClause x C := by
  classical
  by_contra hC
  rcases one_polarity x p with h|h
  · exact flip_not_true x p h (path_sound F C x hF hC p (flip p) forward hf h)
  · exact flip_not_true x p
      (path_sound F C x hF hC (flip p) p backward hb h) h

theorem append_consequence_exact {n : Nat} (F : List (Clause n)) (C : Clause n)
    (entails : ∀ x, SatAll x F → SatClause x C) (x : Assignment n) :
    SatAll x (F++[C]) ↔ SatAll x F := by
  constructor
  · intro h d hd
    exact h d (List.mem_append.mpr (Or.inl hd))
  · intro h d hd
    rcases List.mem_append.mp hd with e|e
    · exact h d e
    · have eq : d=C := by simpa using e
      subst d
      exact entails x h

-- All successive learned consequences preserve precisely the original
-- models, irrespective of the intervening search representations.
theorem learnChain_exact {n : Nat} (F G : List (Clause n))
    (h : ∀ c ∈ G, ∀ x, SatAll x F → SatClause x c)
    (x : Assignment n) : SatAll x (F++G) ↔ SatAll x F := by
  constructor
  · intro e c hc
    exact e c (List.mem_append.mpr (Or.inl hc))
  · intro e c hc
    rcases List.mem_append.mp hc with p|p
    · exact e c p
    · exact h c p x e

#print axioms path_sound
#print axioms opposingPaths_entail
#print axioms append_consequence_exact
#print axioms learnChain_exact


-- Reverse: the retained OR relation has a unique forbidden point.
-- Any clause false at zero and valid on every nonzero assignment
-- must contain every positive coordinate. The functional lifted
-- OR-chain is an inexpensive alternative, so this is not P != NP.
def singletonAssignment {n : Nat} (i : Fin n) : Assignment n :=
  fun j => decide (j=i)

theorem necessaryBoundaryLiteral {n : Nat} (C : Clause n)
    (positive : ∀ p ∈ C, p.2=true)
    (valid : ∀ i : Fin n, SatClause (singletonAssignment i) C)
    (i : Fin n) : (i,true) ∈ C := by
  obtain ⟨⟨j,b⟩,mem,truth⟩ := valid i
  have hb : b=true := positive (j,b) mem
  subst b
  have eq : j=i := of_decide_eq_true truth
  subst j
  exact mem

theorem boundaryClause_width {n : Nat} (C : Clause n)
    (positive : ∀ p ∈ C, p.2=true)
    (valid : ∀ i : Fin n, SatClause (singletonAssignment i) C) :
    n ≤ C.card := by
  let A : Finset (Literal n) := Finset.univ.image (fun i : Fin n => (i,true))
  have sub : A ⊆ C := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact necessaryBoundaryLiteral C positive valid i
  have cardA : A.card=n := by
    unfold A
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp
  rw [← cardA]
  exact Finset.card_le_card sub

#print axioms boundaryClause_width


/-! §50: guarded implication composition. A factored proof retains
source-clause indices at leaves and a shared boundary at each join.
The tree here is the semantic interpretation of a topologically
ordered DAG. Native executable index-checker correspondence remains
a distinct obligation; no proof-search or physical cost claim. -/
inductive FactoredPath {n : Nat} (F : List (Clause n)) :
    Literal n → Literal n → Clause n → Prop where
  | leaf {u v C d} (j : Nat) (h : lookup F j = some d)
      (sub : d ⊆ insert (flip u) (insert v C)) :
      FactoredPath F u v C
  | join {u v w C D} (p : FactoredPath F u v C)
      (q : FactoredPath F v w D) : FactoredPath F u w (C ∪ D)

theorem factoredPath_sound {n : Nat} {F : List (Clause n)}
    {u v : Literal n} {C : Clause n} (p : FactoredPath F u v C)
    (x : Assignment n) (hF : SatAll x F) :
    ¬ SatClause x C → LitTrue x u → LitTrue x v := by
  induction p with
  | @leaf u v C d j h sub =>
      intro hC hu
      have ok : PathOK F C u v [⟨v,j⟩] :=
        ⟨⟨d,h,sub⟩,rfl⟩
      exact path_sound F C x hF hC u v _ ok hu
  | @join u v w C D p q ihp ihq =>
      intro hCD hu
      have hC : ¬ SatClause x C := by
        rintro ⟨a,ha,ht⟩
        exact hCD ⟨a,Finset.mem_union.mpr (Or.inl ha),ht⟩
      have hD : ¬ SatClause x D := by
        rintro ⟨a,ha,ht⟩
        exact hCD ⟨a,Finset.mem_union.mpr (Or.inr ha),ht⟩
      exact ihq hD (ihp hC hu)

theorem factoredShortcut_entail {n : Nat} {F : List (Clause n)}
    {u v : Literal n} {C : Clause n} (p : FactoredPath F u v C)
    (x : Assignment n) (hF : SatAll x F) :
    SatClause x (insert (flip u) (insert v C)) := by
  classical
  by_contra no
  have hC : ¬ SatClause x C := by
    rintro ⟨a,ha,ht⟩
    exact no ⟨a,by simp [ha],ht⟩
  rcases one_polarity x u with hu|hu
  · have hv := factoredPath_sound p x hF hC hu
    exact no ⟨v,by simp,hv⟩
  · exact no ⟨flip u,by simp,hu⟩

theorem factoredOpposing_entail {n : Nat} {F : List (Clause n)}
    {u : Literal n} {C D : Clause n}
    (p : FactoredPath F u (flip u) C)
    (q : FactoredPath F (flip u) u D)
    (x : Assignment n) (hF : SatAll x F) : SatClause x (C ∪ D) := by
  classical
  by_contra no
  have hC : ¬ SatClause x C := by
    rintro ⟨a,ha,ht⟩
    exact no ⟨a,Finset.mem_union.mpr (Or.inl ha),ht⟩
  have hD : ¬ SatClause x D := by
    rintro ⟨a,ha,ht⟩
    exact no ⟨a,Finset.mem_union.mpr (Or.inr ha),ht⟩
  rcases one_polarity x u with hu|hu
  · exact flip_not_true x u hu (factoredPath_sound p x hF hC hu)
  · exact flip_not_true x u (factoredPath_sound q x hF hD hu) hu

-- Replay against the immutable original prefix, extending only by
-- checked consequences of the already admitted prefix. This permits
-- later proofs to refer to previously checked views without circularity.
inductive ConsequenceLedger {n : Nat} (F : List (Clause n)) :
    List (Clause n) → Prop where
  | base : ConsequenceLedger F F
  | extend {G : List (Clause n)} (h : ConsequenceLedger F G)
      (C : Clause n) (sound : ∀ x, SatAll x G → SatClause x C) :
      ConsequenceLedger F (G ++ [C])

theorem consequenceLedger_exact {n : Nat} {F G : List (Clause n)}
    (h : ConsequenceLedger F G) (x : Assignment n) :
    SatAll x G ↔ SatAll x F := by
  induction h with
  | base => rfl
  | @extend G h C sound ih =>
      exact (append_consequence_exact G C sound x).trans ih

#print axioms factoredPath_sound
#print axioms factoredShortcut_entail
#print axioms factoredOpposing_entail
#print axioms consequenceLedger_exact


/-! Reverse §50. A compact lifted implication chain has an
exponential exact CNF projection. This is a representation lower
bound, not an ordinary-machine lower bound; the functional witness
and original lifted source remain easy. -/
abbrev PairAssignment (k : Nat) := Fin k → Bool → Bool
abbrev PairLiteral (k : Nat) := (Fin k × Bool) × Bool
abbrev PairClause (k : Nat) := Finset (PairLiteral k)

def PairHit {k : Nat} (x : PairAssignment k) : Prop :=
  ∃ i, x i false=true ∧ x i true=true

def PairSatClause {k : Nat} (x : PairAssignment k) (C : PairClause k) : Prop :=
  ∃ p ∈ C, x p.1.1 p.1.2=p.2

def privatePoint {k : Nat} (s : Fin k → Bool) : PairAssignment k :=
  fun i b => decide (b≠s i)

def fillPair {k : Nat} (s : Fin k → Bool) (i : Fin k) : PairAssignment k :=
  fun j b => if j=i then true else privatePoint s j b

theorem privatePoint_noHit {k : Nat} (s : Fin k → Bool) :
    ¬ PairHit (privatePoint s) := by
  rintro ⟨i,hf,ht⟩
  cases h : s i
  · simp [privatePoint,h] at hf
  · simp [privatePoint,h] at ht

theorem fillPair_hit {k : Nat} (s : Fin k → Bool) (i : Fin k) :
    PairHit (fillPair s i) := by
  exact ⟨i,by simp [fillPair],by simp [fillPair]⟩

theorem privateClause_hasGuard {k : Nat} (C : PairClause k)
    (valid : ∀ x, PairHit x → PairSatClause x C)
    (s : Fin k → Bool) (bad : ¬ PairSatClause (privatePoint s) C)
    (i : Fin k) : ((i,s i),true)∈C := by
  obtain ⟨⟨⟨j,b⟩,p⟩,mem,truth⟩ := valid (fillPair s i) (fillPair_hit s i)
  have ji : j=i := by
    by_contra ne
    exact bad ⟨((j,b),p),mem,by simpa [fillPair,ne] using truth⟩
  subst j
  have hp : p=true := by
    simpa [fillPair] using truth.symm
  subst p
  have hb : b=s i := by
    by_contra ne
    exact bad ⟨((i,b),true),mem,by simp [privatePoint,ne]⟩
  subst b
  exact mem

theorem privateClause_unique {k : Nat} (C : PairClause k)
    (valid : ∀ x, PairHit x → PairSatClause x C)
    (s t : Fin k → Bool)
    (badS : ¬ PairSatClause (privatePoint s) C)
    (badT : ¬ PairSatClause (privatePoint t) C) : s=t := by
  funext i
  by_contra ne
  exact badT ⟨((i,s i),true),privateClause_hasGuard C valid s badS i,
    by simp [privatePoint,ne]⟩

theorem exactProjectedCNF_exponential {k : Nat} (G : Finset (PairClause k))
    (exactness : ∀ x, (∀ C ∈ G, PairSatClause x C) ↔ PairHit x) :
    2^k≤G.card := by
  classical
  have bad (s : Fin k → Bool) : ∃ C ∈ G, ¬ PairSatClause (privatePoint s) C := by
    by_contra h
    have all : ∀ C ∈ G, PairSatClause (privatePoint s) C := by
      intro C mem
      by_contra no
      exact h ⟨C,mem,no⟩
    exact privatePoint_noHit s ((exactness _).1 all)
  let chooseClause : (Fin k → Bool) → {C // C∈G} :=
    fun s => ⟨Classical.choose (bad s),(Classical.choose_spec (bad s)).1⟩
  have inj : Function.Injective chooseClause := by
    intro s t eq
    have same : Classical.choose (bad s)=Classical.choose (bad t) :=
      congrArg Subtype.val eq
    apply privateClause_unique (Classical.choose (bad s))
    · intro x hit
      exact (exactness x).2 hit _ (Classical.choose_spec (bad s)).1
    · exact (Classical.choose_spec (bad s)).2
    · rw [same]
      exact (Classical.choose_spec (bad t)).2
  have count := Fintype.card_le_of_injective chooseClause inj
  simpa using count

-- The original pair of literal width-three clauses is exactly the
-- condition that a true-to-false transition requires both guards.
theorem guardEdge_exact (u v a b : Bool) :
    ((!u || v || a)=true ∧ (!u || v || b)=true) ↔
    (u=true → v=false → a=true ∧ b=true) := by
  cases u <;> cases v <;> cases a <;> cases b <;> simp

theorem liftedGuardProjection {k : Nat} (x : PairAssignment k) :
    (∃ y : Nat → Bool, y 0=true ∧ y k=false ∧
      ∀ i : Fin k, y i.val=true → y (i.val+1)=false →
        x i false=true ∧ x i true=true) ↔ PairHit x := by
  constructor
  · rintro ⟨y,h0,hk,edge⟩
    by_contra no
    have all : ∀ j : Nat, j≤k → y j=true := by
      intro j
      induction j with
      | zero => intro _; exact h0
      | succ j ih =>
          intro hj
          have prev := ih (by omega)
          cases h : y (j+1)
          · exact False.elim (no ⟨⟨j,by omega⟩,edge ⟨j,by omega⟩ prev h⟩)
          · rfl
    have impossible := (all k (by omega)).symm.trans hk
    contradiction
  · rintro ⟨i,ha,hb⟩
    refine ⟨fun j => decide (j≤i.val),by simp,?_,?_⟩
    · simp [show ¬ k≤i.val by omega]
    · intro j start finish
      have h1 : j.val≤i.val := of_decide_eq_true start
      have h2 : ¬ j.val+1≤i.val := by
        intro le
        simp [le] at finish
      have ji : j=i := Fin.ext (by omega)
      subst j
      exact ⟨ha,hb⟩

#print axioms privateClause_hasGuard
#print axioms exactProjectedCNF_exponential
#print axioms guardEdge_exact
#print axioms liftedGuardProjection


/-! §51: the signed mask representation used by the independent compact
ledger receiver. Its union is exact even for a tautological guard:
both polarities of the same coordinate must be retained. This is
semantic correspondence, not yet a machine-bit-cost theorem. -/
structure GuardPlanes (n : Nat) where
  positive : Finset (Fin n)
  negative : Finset (Fin n)

def GuardPlanes.decode {n : Nat} (a : GuardPlanes n) : Clause n :=
  a.positive.image (fun i => (i,true)) ∪
  a.negative.image (fun i => (i,false))

def GuardPlanes.join {n : Nat} (a b : GuardPlanes n) : GuardPlanes n :=
  ⟨a.positive ∪ b.positive,a.negative ∪ b.negative⟩

theorem guardPlanes_join_exact {n : Nat} (a b : GuardPlanes n) :
    (a.join b).decode = a.decode ∪ b.decode := by
  ext p
  rcases p with ⟨i,v⟩
  cases v <;>
    simp [GuardPlanes.join,GuardPlanes.decode,or_assoc,or_left_comm,or_comm]

theorem guardedPlaneJoin_sound {n : Nat} {F : List (Clause n)}
    {u v w : Literal n} (a b : GuardPlanes n)
    (p : FactoredPath F u v a.decode) (q : FactoredPath F v w b.decode) :
    FactoredPath F u w (a.join b).decode := by
  rw [guardPlanes_join_exact]
  exact FactoredPath.join p q

-- A common additive charge certificate for a finite cooperative
-- trajectory. All discover/replay/retain/reopen work must be included
-- in each step's actual cost. Debt is NOT asserted to exist for SAT.
-- No assumption that a new clause implies a decrease.
inductive PaidDebtTrace (scale : Nat) : Nat → Nat → Nat → Prop where
  | done (d : Nat) : PaidDebtTrace scale d d 0
  | step {d e z cost tail : Nat}
      (paid : cost + scale*e ≤ scale*d)
      (rest : PaidDebtTrace scale e z tail) :
      PaidDebtTrace scale d z (cost+tail)

theorem paidDebtTrace_telescopes {scale d z cost : Nat}
    (h : PaidDebtTrace scale d z cost) :
    cost + scale*z ≤ scale*d := by
  induction h with
  | done d => simp
  | @step d e z cost tail paid rest ih => omega

theorem paidDebtTrace_total {scale d z cost : Nat}
    (h : PaidDebtTrace scale d z cost) : cost≤scale*d := by
  have p := paidDebtTrace_telescopes h
  omega

-- Positive work prevents an infinite paid path under the same initial
-- finite debt, but this says nothing about an UNKNOWN/stuck endpoint.
inductive PaidPositiveTrace (scale : Nat) : Nat → Nat → Nat → Nat → Prop where
  | done (d : Nat) : PaidPositiveTrace scale d d 0 0
  | step {d e z cost tail steps : Nat}
      (positive : 1≤cost) (paid : cost+scale*e≤scale*d)
      (rest : PaidPositiveTrace scale e z tail steps) :
      PaidPositiveTrace scale d z (cost+tail) (steps+1)

theorem paidPositiveTrace_bounds {scale d z cost steps : Nat}
    (h : PaidPositiveTrace scale d z cost steps) :
    steps≤cost ∧ cost+scale*z≤scale*d := by
  induction h with
  | done d => simp
  | @step d e z cost tail steps positive paid rest ih =>
    obtain ⟨a,b⟩ := ih
    constructor <;> omega

#print axioms guardPlanes_join_exact
#print axioms guardedPlaneJoin_sound
#print axioms paidDebtTrace_telescopes
#print axioms paidPositiveTrace_bounds


/-! §54: exact disjoint first-true original-coordinate refinement.
A checked entailed clause removes the all-false cylinder, not only a
failed assignment. No assumption that volume is polynomial. -/
def guardBranches {n : Nat} : List (Literal n) → List (List (Literal n))
  | [] => []
  | p::ps => [p] :: (guardBranches ps).map (fun t => flip p::t)

def pinTruth {n : Nat} (x : Assignment n) (p : Literal n) : Bool :=
  decide (x p.1=p.2)

def pinsTruth {n : Nat} (x : Assignment n) : List (Literal n) → Bool
  | [] => true
  | p::ps => pinTruth x p && pinsTruth x ps

def branchHits {n : Nat} (x : Assignment n) : List (List (Literal n)) → Nat
  | [] => 0
  | p::ps => (if pinsTruth x p then 1 else 0)+branchHits x ps

theorem pinTruth_flip {n : Nat} (x : Assignment n) (p : Literal n) :
    pinTruth x (flip p)=!(pinTruth x p) := by
  rcases p with ⟨i,b⟩
  cases b <;> cases h : x i <;> simp [pinTruth,flip,h]

theorem branchHits_prepend {n : Nat} (x : Assignment n) (p : Literal n)
    (bs : List (List (Literal n))) :
    branchHits x (bs.map (fun t => p::t)) =
      if pinTruth x p then branchHits x bs else 0 := by
  induction bs with
  | nil => simp [branchHits]
  | cons b bs ih =>
      cases h : pinTruth x p <;> simp [branchHits,pinsTruth,h,ih]

theorem guardBranches_exact {n : Nat} (x : Assignment n)
    (ps : List (Literal n)) :
    branchHits x (guardBranches ps) =
      if ps.any (pinTruth x) then 1 else 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [guardBranches,branchHits,branchHits_prepend,pinsTruth,
        pinTruth_flip,List.any_cons]
      cases h : pinTruth x p <;> simp [h,ih]

theorem guardBranches_model {n : Nat} (F : List (Clause n))
    (ps : List (Literal n)) (x : Assignment n)
    (hF : SatAll x F)
    (entails : ∀ y, SatAll y F → SatClause y ps.toFinset) :
    branchHits x (guardBranches ps)=1 := by
  obtain ⟨p,mem,truth⟩ := entails x hF
  have h : ps.any (pinTruth x)=true := by
    apply List.any_eq_true.mpr
    exact ⟨p,by simpa using mem,by simp [pinTruth,truth]⟩
  simp [guardBranches_exact,h]

-- If a cylinder refinement removes at least a fixed inverse-
-- polynomial fraction, the existing paid descent can potentially
-- charge it. Mere positive integer volume loss cannot imply that.
theorem cylinderSinglePointFraction (n : Nat) :
    (1 : Nat)≤2^n := by positivity

#print axioms guardBranches_exact
#print axioms guardBranches_model

end SwitchingCompletion


/-! §55: density-or-width receiver. Classical disjoint-clause packing
and conditional density averaging; the new owner consumes the actual
original literal support and checked cover. -/
namespace DensityCompletion

def support {n : Nat} (c : Clause n) : Finset (Fin n) :=
  c.image Prod.fst

def residualClause {n : Nat} (U : Finset (Fin n)) (c : Clause n) : Clause n :=
  c.filter (fun p => p.1∉U)

def coveredTrue {n : Nat} (U : Finset (Fin n)) (x : Assignment n)
    (c : Clause n) : Prop :=
  ∃ p∈c, p.1∈U ∧ x p.1=p.2

theorem residualClause_exact {n : Nat} (U : Finset (Fin n))
    (x : Assignment n) (c : Clause n) :
    SatClause x c ↔ coveredTrue U x c ∨ SatClause x (residualClause U c) := by
  constructor
  · rintro ⟨p,hp,hs⟩
    by_cases h : p.1∈U
    · exact Or.inl ⟨p,hp,h,hs⟩
    · exact Or.inr ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩,hs⟩
  · rintro (⟨p,hp,_,hs⟩ | ⟨p,hp,hs⟩)
    · exact ⟨p,hp,hs⟩
    · exact ⟨p,(Finset.mem_filter.mp hp).1,hs⟩

theorem residualClause_width {n : Nat} (U : Finset (Fin n))
    (c : Clause n) (hit : ∃ p∈c, p.1∈U) :
    (residualClause U c).card<c.card := by
  obtain ⟨p,hp,hU⟩ := hit
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro eq
  have h : p∈residualClause U c := eq.symm ▸ hp
  exact (Finset.mem_filter.mp h).2 hU

-- A maximal disjoint family of source clauses has a support cover.
-- The maximality premise is checkable against the original inventory,
-- not an assumed optimum packing.
theorem maximalPacking_hits {n : Nat} (F : List (Clause n))
    (P : List (Clause n)) (U : Finset (Fin n))
    (contained : ∀ c∈P, support c ⊆ U)
    (maximal : ∀ c∈F, c∈P ∨ ¬ Disjoint (support c) U)
    (nonempty : ∀ c∈F, c.Nonempty) :
    ∀ c∈F, ∃ p∈c, p.1∈U := by
  intro c hc
  rcases maximal c hc with h | h
  · obtain ⟨p,hp⟩ := nonempty c hc
    exact ⟨p,hp,contained c h (Finset.mem_image.mpr ⟨p,hp,rfl⟩)⟩
  · by_contra no
    apply h
    rw [Finset.disjoint_left]
    intro i hi hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact no ⟨p,hp,hu⟩

-- Exact count transport on equally sized conditional fibres.
-- A parent satisfying the rational density threshold has some child
-- satisfying the same threshold; no oracle for locating it is used.
theorem densityChild {m : Nat} (counts : Fin m → Nat)
    (D V : Nat) (nonempty : 0<m)
    (parent : m*V≤D*(∑ i,counts i)) :
    ∃ i, V≤D*counts i := by
  by_contra h
  push_neg at h
  have strict : (∑ i : Fin m,D*counts i)<∑ _i : Fin m,V := by
    apply Finset.sum_lt_sum
    · intro i _; exact Nat.le_of_lt (h i)
    · exact ⟨⟨0,nonempty⟩,Finset.mem_univ _,h ⟨0,nonempty⟩⟩
  simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
  omega

-- The rare-defect obstruction applies to any deletion preserving all
-- valid points, irrespective of the cylinder representation.
theorem rareDefect_bound {A : Type*} [DecidableEq A]
    (live removed : Finset A) (bad : A)
    (sub : removed⊆live)
    (preserve : ∀ x∈live, x≠bad → x∉removed) :
    removed.card≤1 := by
  have h : removed⊆{bad} := by
    intro x hx
    apply Finset.mem_singleton.mpr
    by_contra ne
    exact preserve x (sub hx) ne hx
  simpa using Finset.card_le_card h

#print axioms residualClause_exact
#print axioms residualClause_width
#print axioms maximalPacking_hits
#print axioms densityChild
#print axioms rareDefect_bound

end DensityCompletion


/-! §58: exact original occurrence make/break conservation. This
retains the two signed channels rather than selecting only their net
difference; a zero-break move repairing any occurrence is productive. -/
namespace SignedBreak

def oldDefect (a : List (Bool × Bool)) : Nat :=
  (a.filter (fun p => !p.1)).length

def newDefect (a : List (Bool × Bool)) : Nat :=
  (a.filter (fun p => !p.2)).length

def made (a : List (Bool × Bool)) : Nat :=
  (a.filter (fun p => !p.1 && p.2)).length

def broken (a : List (Bool × Bool)) : Nat :=
  (a.filter (fun p => p.1 && !p.2)).length

theorem signedConservation (a : List (Bool × Bool)) :
    newDefect a+made a=oldDefect a+broken a := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨u,v⟩
    cases u <;> cases v <;>
      simp [newDefect,oldDefect,made,broken] at * <;> omega

theorem zeroBreakStrict (a : List (Bool × Bool))
    (safe : broken a=0) (repair : 0<made a) :
    newDefect a<oldDefect a := by
  have h := signedConservation a
  omega

def originalChannels {n : Nat}
    (F : List (List (PNPFixedSourceGain.Literal n)))
    (x y : PNPFixedSourceGain.Assignment n) : List (Bool × Bool) :=
  F.map (fun c => (PNPFixedSourceGain.evalClause x c,
    PNPFixedSourceGain.evalClause y c))

theorem originalSignedConservation {n : Nat}
    (F : List (List (PNPFixedSourceGain.Literal n)))
    (x y : PNPFixedSourceGain.Assignment n) :
    newDefect (originalChannels F x y)+made (originalChannels F x y)=
      oldDefect (originalChannels F x y)+broken (originalChannels F x y) :=
  signedConservation _

theorem originalZeroBreakStrict {n : Nat}
    (F : List (List (PNPFixedSourceGain.Literal n)))
    (x y : PNPFixedSourceGain.Assignment n)
    (safe : broken (originalChannels F x y)=0)
    (repair : 0<made (originalChannels F x y)) :
    newDefect (originalChannels F x y)<oldDefect (originalChannels F x y) :=
  zeroBreakStrict _ safe repair

-- The witness-only corridor requires an actual productive move at
-- each nonzero state. Finite tests of the selector do not pay it.
theorem strictCorridorLength {X : Type*} (E : X → Nat)
    (step : X → X) (productive : ∀ x, E x>0 → E (step x)<E x)
    (x : X) : ∃ t≤E x, E ((step^[t]) x)=0 := by
  by_cases hz : E x=0
  · exact ⟨0,by omega,by simpa using hz⟩
  · have h : E (step x)<E x := productive x (by omega)
    obtain ⟨t,ht,endZero⟩ := strictCorridorLength E step productive (step x)
    refine ⟨t+1,by omega,?_⟩
    simpa [Function.iterate_succ_apply] using endZero
termination_by E x
decreasing_by exact h

end SignedBreak

#print axioms SignedBreak.signedConservation
#print axioms SignedBreak.originalZeroBreakStrict
#print axioms SignedBreak.strictCorridorLength


/-! §59: collective zero-break acquisition, forward and reverse.
The binary slice is a sufficient strengthening of currently true
clauses. Its refusal does not imply original impossibility.
A single-defect gated source can encode arbitrary SAT. -/
namespace CollectiveCorridor

theorem slicePreserves {n : Nat} (F : List (Clause n)) (x y : Assignment n)
    (H : Clause n → Clause n)
    (sub : ∀ c∈F, H c⊆c)
    (slice : ∀ c∈F, SatClause x c → SatClause y (H c)) :
    ∀ c∈F, SatClause x c → SatClause y c := by
  intro c hc hx
  obtain ⟨p,hp,hy⟩ := slice c hc hx
  exact ⟨p,sub c hc hp,hy⟩

-- Existence of a sufficient width-two profile is easy GIVEN a witness;
-- finding the profile without that witness is the unpaid acquisition.
theorem twoAnchorExists {n : Nat} (x y : Assignment n) (c : Clause n)
    (hx : SatClause x c) (hy : SatClause y c) :
    ∃ h : Clause n, h⊆c ∧ h.card≤2 ∧ SatClause x h ∧ SatClause y h := by
  obtain ⟨p,hp,px⟩ := hx
  obtain ⟨q,hq,qy⟩ := hy
  refine ⟨{p,q},?_,?_,⟨p,by simp,px⟩,⟨q,by simp,qy⟩⟩
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with e|e <;> subst z <;> assumption
  · by_cases h : p=q
    · simp [h]
    · simp [h]

open PNPFixedSourceGain in
def gateLiteral {n : Nat} (p : Literal n) : PNPFixedSourceGain.Literal (n+1) :=
  (p.1.succ,p.2)

def gatedClause {n : Nat} (c : List (PNPFixedSourceGain.Literal n)) :
    List (PNPFixedSourceGain.Literal (n+1)) :=
  (0,false)::c.map gateLiteral

def oneDefectSource {n : Nat} (F : PNPFixedSourceGain.CNF n) :
    PNPFixedSourceGain.CNF (n+1) :=
  [(0,true)]::F.map gatedClause

def gatedAssignment {n : Nat} (b : Bool) (x : PNPFixedSourceGain.Assignment n) :
    PNPFixedSourceGain.Assignment (n+1) := Fin.cases b x

theorem gatedClauseExact {n : Nat} (b : Bool)
    (x : PNPFixedSourceGain.Assignment n) (c : List (PNPFixedSourceGain.Literal n)) :
    PNPFixedSourceGain.evalClause (gatedAssignment b x) (gatedClause c) =
      (!b || PNPFixedSourceGain.evalClause x c) := by
  simp [gatedClause,PNPFixedSourceGain.evalClause,gatedAssignment,gateLiteral,
    List.any_map,Function.comp_def]
  cases b <;> simp

theorem oneDefectInitially {n : Nat} (F : PNPFixedSourceGain.CNF n)
    (x : PNPFixedSourceGain.Assignment n) :
    PNPFixedSourceGain.evalClause (gatedAssignment false x) [(0,true)]=false ∧
    ∀ c∈F.map gatedClause,
      PNPFixedSourceGain.evalClause (gatedAssignment false x) c=true := by
  refine ⟨rfl,?_⟩
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simp [gatedClauseExact]

theorem oneDefectProjection {n : Nat} (F : PNPFixedSourceGain.CNF n)
    (x : PNPFixedSourceGain.Assignment n) :
    PNPFixedSourceGain.eval (oneDefectSource F) (gatedAssignment true x)=true ↔
      PNPFixedSourceGain.eval F x=true := by
  simp [oneDefectSource,PNPFixedSourceGain.eval,List.all_map,Function.comp_def,
    gatedClauseExact,PNPFixedSourceGain.evalClause,gatedAssignment]

-- Width-four-to-three local split. An inactive guard and inactive
-- auxiliary satisfy both clauses, irrespective of a,b,c.
theorem gateSplitExact (g a b c : Bool) :
    (∃ t : Bool, ((!g || a || t) && (!t || b || c))=true) ↔
    (!g || a || b || c)=true := by
  cases g <;> cases a <;> cases b <;> cases c <;> decide

theorem gateSplitInitially (a b c : Bool) :
    ((!false || a || false) && (!false || b || c))=true := by
  simp

end CollectiveCorridor

#print axioms CollectiveCorridor.slicePreserves
#print axioms CollectiveCorridor.twoAnchorExists
#print axioms CollectiveCorridor.oneDefectProjection
#print axioms CollectiveCorridor.gateSplitExact


/-! §60: exact productive relation on ordered original occurrences.
No profile selection and no enumeration of collective move masks.
The query retains satisfied clauses and appends one repair clause. -/
namespace ExactProductive
open PNPFixedSourceGain

def satisfiedPart {n : Nat} (F : CNF n) (x : Assignment n) : CNF n :=
  F.filter (evalClause x)

def falsePart {n : Nat} (F : CNF n) (x : Assignment n) : CNF n :=
  F.filter (fun c => !evalClause x c)

def repairClause {n : Nat} (F : CNF n) (x : Assignment n) :
    List (PNPFixedSourceGain.Literal n) :=
  (falsePart F x).flatten

def productiveSource {n : Nat} (F : CNF n) (x : Assignment n) : CNF n :=
  satisfiedPart F x ++ [repairClause F x]

theorem repairClause_exact {n : Nat} (F : CNF n) (x y : Assignment n) :
    evalClause y (repairClause F x)=true ↔
      ∃ c∈F, evalClause x c=false ∧ evalClause y c=true := by
  constructor
  · intro h
    obtain ⟨p,hp,hy⟩ := List.any_eq_true.mp h
    obtain ⟨c,hc,hpc⟩ := List.mem_flatten.mp hp
    have hm := List.mem_filter.mp hc
    exact ⟨c,hm.1,by simpa using hm.2,List.any_eq_true.mpr ⟨p,hpc,hy⟩⟩
  · rintro ⟨c,hc,hx,hy⟩
    obtain ⟨p,hp,he⟩ := List.any_eq_true.mp hy
    apply List.any_eq_true.mpr
    refine ⟨p,List.mem_flatten.mpr ⟨c,?_,hp⟩,he⟩
    exact List.mem_filter.mpr ⟨hc,by simp [hx]⟩

theorem productiveSource_exact {n : Nat} (F : CNF n) (x y : Assignment n) :
    eval (productiveSource F x) y=true ↔
      (∀ c∈F, evalClause x c=true → evalClause y c=true) ∧
      (∃ c∈F, evalClause x c=false ∧ evalClause y c=true) := by
  simp only [productiveSource,eval,List.all_append,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_eq_true,repairClause_exact]
  constructor
  · rintro ⟨h,r⟩
    exact ⟨fun c hc hx => List.all_eq_true.mp h c
      (List.mem_filter.mpr ⟨hc,hx⟩),r⟩
  · rintro ⟨h,r⟩
    refine ⟨List.all_eq_true.mpr ?_,r⟩
    intro c hc
    exact h c (List.mem_filter.mp hc).1 (List.mem_filter.mp hc).2

theorem inhabitedProductive {n : Nat} (F : CNF n) (x y : Assignment n)
    (sat : eval F y=true) (defect : ∃ c∈F,evalClause x c=false) :
    eval (productiveSource F x) y=true := by
  apply (productiveSource_exact F x y).mpr
  obtain ⟨c,hc,hd⟩ := defect
  exact ⟨fun d hm _ => List.all_eq_true.mp sat d hm,
    ⟨c,hc,hd,List.all_eq_true.mp sat c hc⟩⟩

-- Reverse endpoint: if the source has a single false occurrence in
-- the sense that all false clauses are equal to c, any productive
-- model is a complete original witness.
theorem singleDefectCompletes {n : Nat} (F : CNF n) (x y : Assignment n)
    (c : List (PNPFixedSourceGain.Literal n))
    (only : ∀ d∈F, evalClause x d=false → d=c)
    (hit : eval (productiveSource F x) y=true) :
    eval F y=true := by
  obtain ⟨preserve,d,hd,hfalse,htrue⟩ := (productiveSource_exact F x y).mp hit
  have ec := only d hd hfalse
  apply List.all_eq_true.mpr
  intro e he
  cases h : evalClause x e with
  | true => exact preserve e he h
  | false =>
    have ee := only e he h
    rw [ee,← ec]
    exact htrue

end ExactProductive

#print axioms ExactProductive.productiveSource_exact
#print axioms ExactProductive.inhabitedProductive
#print axioms ExactProductive.singleDefectCompletes


/-! §61: exact source-size conservation and finite-fuel recovery.
A productive query does not duplicate the original literal inventory.
The entire strict corridor costs at most one query per false
occurrence, but the cost of the query is NOT bounded by its size. -/
namespace ExactProductive
open PNPFixedSourceGain

def literalCount {n : Nat} : CNF n → Nat
  | [] => 0
  | c::cs => c.length+literalCount cs

def sourceGrade {n : Nat} (F : CNF n) : Nat :=
  n+literalCount F+F.length

theorem partLiteralCount {n : Nat} (F : CNF n) (x : Assignment n) :
    literalCount (satisfiedPart F x)+literalCount (falsePart F x)=
      literalCount F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    cases h : evalClause x c <;>
      simp [satisfiedPart,falsePart,List.filter_cons,h,literalCount] at * <;>
      omega

theorem literalCount_flatten {n : Nat} (F : CNF n) :
    F.flatten.length=literalCount F := by
  induction F with
  | nil => rfl
  | cons c cs ih => simp [literalCount,ih]

theorem literalCount_append {n : Nat} (F G : CNF n) :
    literalCount (F++G)=literalCount F+literalCount G := by
  induction F with
  | nil => rfl
  | cons c cs ih => simp [literalCount,ih,Nat.add_assoc]

theorem productiveLiteralCount {n : Nat} (F : CNF n) (x : Assignment n) :
    literalCount (productiveSource F x)=literalCount F := by
  rw [productiveSource,literalCount_append]
  change literalCount (satisfiedPart F x)+((falsePart F x).flatten.length+0)=_
  rw [Nat.add_zero,literalCount_flatten,partLiteralCount]

theorem productiveGradeBound {n : Nat} (F : CNF n) (x : Assignment n) :
    sourceGrade (productiveSource F x)≤sourceGrade F+1 := by
  have h : (satisfiedPart F x).length≤F.length := List.length_filter_le _ _
  unfold sourceGrade
  rw [productiveLiteralCount]
  simp only [productiveSource,List.length_append,List.length_cons,List.length_nil]
  omega

def defectCount {n : Nat} (F : CNF n) (x : Assignment n) : Nat :=
  (falsePart F x).length

theorem defectCount_zero {n : Nat} (F : CNF n) (x : Assignment n) :
    defectCount F x=0 ↔ eval F x=true := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    cases h : evalClause x c <;>
      simp [defectCount,falsePart,eval,h] at * <;> assumption

theorem productiveStrict {n : Nat} (F : CNF n) (x y : Assignment n)
    (hit : eval (productiveSource F x) y=true) :
    defectCount F y<defectCount F x := by
  obtain ⟨preserve,c,hc,hfalse,htrue⟩ := (productiveSource_exact F x y).mp hit
  have sub : ∀ d∈F,evalClause y d=false → evalClause x d=false := by
    intro d hd hy
    cases hx : evalClause x d
    · rfl
    · rw [preserve d hd hx] at hy
      contradiction
  have leCount : ∀ G : CNF n,
      (∀ d∈G,evalClause y d=false → evalClause x d=false) →
      defectCount G y≤defectCount G x := by
    intro G
    induction G with
    | nil => simp [defectCount,falsePart]
    | cons d ds ih =>
      intro h
      have tail := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      cases hx : evalClause x d <;> cases hy : evalClause y d
      · simpa [defectCount,falsePart,hx,hy] using Nat.succ_le_succ tail
      · simp [defectCount,falsePart,hx,hy] at *; omega
      · have impossible := h d (by simp) hy
        simp [hx] at impossible
      · simpa [defectCount,falsePart,hx,hy] using tail
  have strict : ∀ G : CNF n, c∈G →
      (∀ d∈G,evalClause y d=false → evalClause x d=false) →
      defectCount G y<defectCount G x := by
    intro G
    induction G with
    | nil => simp
    | cons d ds ih =>
      intro hm hs
      have ht : ∀ e∈ds,evalClause y e=false → evalClause x e=false :=
        fun e he => hs e (List.mem_cons_of_mem _ he)
      rcases List.mem_cons.mp hm with eq|rest
      · subst d
        have le := leCount ds ht
        simp [defectCount,falsePart,hfalse,htrue] at *
        omega
      · have lt := ih rest ht
        cases hx : evalClause x d <;> cases hy : evalClause y d
        · simpa [defectCount,falsePart,hx,hy] using Nat.succ_lt_succ lt
        · simp [defectCount,falsePart,hx,hy] at *; omega
        · have impossible := hs d (by simp) hy
          simp [hx] at impossible
        · simpa [defectCount,falsePart,hx,hy] using lt
  exact strict F hc sub

-- A single query per productive step, with the actual original
-- relation checked before accepting any continuation. The fuel
-- counts queries, not the underlying machine's work.
def recoverByProductive {n : Nat}
    (query : CNF n → Option (Assignment n)) (F : CNF n) :
    Nat → Assignment n → Option (Assignment n)
  | 0,x => if eval F x then some x else none
  | k+1,x => if eval F x then some x else
    match query (productiveSource F x) with
    | none => none
    | some y => if eval (productiveSource F x) y then
        recoverByProductive query F k y else none

theorem recoverByProductive_complete {n : Nat}
    (query : CNF n → Option (Assignment n))
    (complete : ∀ G : CNF n, (∃ z,eval G z=true) →
      ∃ z,query G=some z ∧ eval G z=true)
    (F : CNF n) (model : ∃ z,eval F z=true) (fuel : Nat)
    (x : Assignment n) (fits : defectCount F x≤fuel) :
    ∃ y,recoverByProductive query F fuel x=some y ∧ eval F y=true := by
  induction fuel generalizing x with
  | zero =>
    have hx := (defectCount_zero F x).mp (by omega)
    exact ⟨x,by simp [recoverByProductive,hx],hx⟩
  | succ k ih =>
    by_cases hx : eval F x=true
    · exact ⟨x,by simp [recoverByProductive,hx],hx⟩
    · obtain ⟨w,hw⟩ := model
      have falseClause : ∃ c∈F,evalClause x c=false := by
        by_contra no
        apply hx
        unfold eval
        apply List.all_eq_true.mpr
        intro c hc
        cases he : evalClause x c
        · exact False.elim (no ⟨c,hc,he⟩)
        · rfl
      obtain ⟨z,hz,valid⟩ := complete (productiveSource F x)
        ⟨w,inhabitedProductive F x w hw falseClause⟩
      have strict := productiveStrict F x z valid
      obtain ⟨y,hy,good⟩ := ih z (by omega)
      exact ⟨y,by simpa [recoverByProductive,hx,hz,valid] using hy,good⟩

end ExactProductive

#print axioms ExactProductive.productiveGradeBound
#print axioms ExactProductive.productiveStrict
#print axioms ExactProductive.recoverByProductive_complete

end PNPFrontierResolution
