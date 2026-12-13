import Welds.PNPPuncturedSupportGainBisectionExact

namespace PNPFixedSourceGain

-- Syntax-sensitive ordered original CNF. Do not normalize a machine's
-- actual input when searching for a counterexample.
abbrev Literal (n : Nat) := Fin n × Bool
abbrev CNF (n : Nat) := List (List (Literal n))
abbrev Assignment (n : Nat) := Fin n → Bool

def evalClause {n : Nat} (x : Assignment n) (c : List (Literal n)) : Bool :=
  c.any (fun p => decide (x p.1=p.2))

def eval {n : Nat} (F : CNF n) (x : Assignment n) : Bool :=
  F.all (evalClause x)

def Sat {n : Nat} (F : CNF n) (x : Assignment n) : Prop :=
  ∀ c∈F, ∃ p∈c, x p.1=p.2

theorem eval_exact {n : Nat} (F : CNF n) (x : Assignment n) :
    eval F x=true ↔ Sat F x := by
  simp [eval,evalClause,Sat,List.all_eq_true,List.any_eq_true]

def guess {n : Nat} (F : CNF n) (i : Fin n) : Bool :=
  decide ([(i,true)]∈F)

def ready {n : Nat} (F : CNF n) : Bool :=
  (List.finRange n).all (fun i => decide ([(i,guess F i)]∈F))

def run {n : Nat} (raw : CNF n → Option (Assignment n)) (F : CNF n) :
    Option (Assignment n) :=
  if ready F && eval F (guess F) then some (guess F)
  else
    match raw F with
    | none => none
    | some x => if eval F x then some x else none

theorem run_sound {n : Nat} (raw : CNF n → Option (Assignment n))
    (F : CNF n) (x : Assignment n) (h : run raw F=some x) : Sat F x := by
  unfold run at h
  split at h
  · rename_i hgood
    have e : guess F=x := Option.some.inj h
    subst x
    exact (eval_exact F _).1 (Bool.and_eq_true.mp hgood).2
  · cases hr : raw F with
    | none => simp [hr] at h
    | some y =>
      simp only [hr] at h
      split at h
      · rename_i hy
        have e : y=x := Option.some.inj h
        subst x
        exact (eval_exact F _).1 hy
      · simp at h

theorem anchor_ready {n : Nat} (F : CNF n) (x : Assignment n)
    (h : Sat F x) (pins : ∀ i, [(i,x i)]∈F) : guess F=x := by
  funext i
  cases hx : x i
  · have hn : [(i,true)]∉F := by
      intro hm
      obtain ⟨p,hp,he⟩ := h _ hm
      have ep : p=(i,true) := by simpa using hp
      subst p
      simp [hx] at he
    simp [guess,hn,hx]
  · have hm : [(i,true)]∈F := by simpa [hx] using pins i
    simp [guess,hm,hx]

theorem fullAnchor {n : Nat} (raw : CNF n → Option (Assignment n))
    (F : CNF n) (x : Assignment n) (h : Sat F x)
    (pins : ∀ i, [(i,x i)]∈F) : run raw F=some x := by
  have eg := anchor_ready F x h pins
  have hr : ready F=true := by
    simp only [ready,List.all_eq_true,decide_eq_true_eq]
    intro i hi
    rw [eg]
    exact pins i
  have hv := (eval_exact F x).2 h
  simp [run,hr,eg,hv]

def pinList {n : Nat} (x : Assignment n) : List (Literal n) :=
  (List.finRange n).map (fun i => (i,x i))

def prefix {n : Nat} (F : CNF n) (x : Assignment n) (i : Nat) : CNF n :=
  F ++ ((pinList x).take i).map (fun p => [p])

theorem fullPrefixSat {n : Nat} (F : CNF n) (x : Assignment n)
    (h : Sat F x) : Sat (prefix F x n) x := by
  intro c hc
  have hlen : (pinList x).length=n := by simp [pinList]
  have ht : (pinList x).take n=pinList x := by
    rw [← hlen] at *
    simp
  simp only [prefix,ht,List.mem_append,List.mem_map] at hc
  rcases hc with hc|⟨p,hp,e⟩
  · exact h c hc
  · subst c
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hp
    subst p
    exact ⟨(i,x i),by simp,rfl⟩

theorem fullPrefixPinned {n : Nat} (F : CNF n) (x : Assignment n) (i : Fin n) :
    [(i,x i)]∈prefix F x n := by
  have hlen : (pinList x).length=n := by simp [pinList]
  have ht : (pinList x).take n=pinList x := by
    rw [← hlen]
    simp
  apply List.mem_append.mpr
  right
  rw [ht]
  exact List.mem_map.mpr ⟨(i,x i),List.mem_map.mpr ⟨i,by simp,rfl⟩,rfl⟩

def score {n : Nat} (raw : CNF n → Option (Assignment n)) (F : CNF n) : Bool :=
  (run raw F).isSome

theorem fullPrefixScore {n : Nat} (raw : CNF n → Option (Assignment n))
    (F : CNF n) (x : Assignment n) (h : Sat F x) :
    score raw (prefix F x n)=true := by
  simp [score,fullAnchor raw _ x (fullPrefixSat F x h) (fullPrefixPinned F x)]

theorem take_succ_exists {A : Type*} (xs : List A) (i : Nat) (h : i<xs.length) :
    ∃ a, xs.take (i+1)=xs.take i++[a] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => exact ⟨a,rfl⟩
    | succ i =>
      obtain ⟨b,hb⟩ := ih i (by simpa using h)
      exact ⟨b,by simp [hb,Nat.succ_eq_add_one]⟩

theorem nextPrefix {n : Nat} (F : CNF n) (x : Assignment n) (i : Nat) (h : i<n) :
    ∃ l : Literal n, prefix F x (i+1)=prefix F x i++[[l]] := by
  obtain ⟨l,hl⟩ := take_succ_exists (pinList x) i (by simpa [pinList] using h)
  exact ⟨l,by simp [prefix,hl,List.map_append,List.append_assoc]⟩

theorem missed_source_gain {n : Nat} (raw : CNF n → Option (Assignment n))
    (F : CNF n) (x : Assignment n) (h : Sat F x)
    (hn : 0<n) (fuel : Nat) (hf : n≤2^fuel)
    (miss : score raw F=false) :
    ∃ G : CNF n, ∃ l : Literal n, score raw G=false ∧ score raw (G++[[l]])=true := by
  have hlo : score raw (prefix F x 0)=false := by simpa [prefix] using miss
  obtain ⟨i,_,_,hi,h0,h1⟩ := PNPGainBisection.search_exact
    (fun j => score raw (prefix F x j)) fuel 0 n hn (by simpa using hf)
    hlo (fullPrefixScore raw F x h)
  obtain ⟨l,hl⟩ := nextPrefix F x i (by omega)
  exact ⟨prefix F x i,l,h0,by rw [← hl]; exact h1⟩

-- This uses one fixed source-defined run at all endpoints. The raw
-- clock and syntax enumeration are separate; no total computable
-- gain deadline for every polynomial code is inferred.
end PNPFixedSourceGain


namespace PNPFixedSourceGain

-- Section75: original-variable quotient of the PEqualNP promise-cover
-- graph.  The third state retains BOTH selected literal vertices, not
-- a zero truth value.  This is a local zero-defect semantics weld,
-- not the external gate-elimination theorem or a resource bound.
inductive CoverChoice where
  | neg | pos | both
  deriving DecidableEq

def CoverChoice.admits : CoverChoice → Bool → Bool
  | .neg, b => !b
  | .pos, b => b
  | .both, _ => true

def CoverChoice.decode : CoverChoice → Bool
  | .pos => true
  | _ => false

def CoverChoice.ofBool : Bool → CoverChoice
  | false => .neg
  | true => .pos

theorem admits_decode (t : CoverChoice) (b : Bool)
    (h : t ≠ .both) :
    t.admits b = decide (t.decode = b) := by
  cases t <;> cases b <;> simp_all [CoverChoice.admits, CoverChoice.decode]

def CoverZeroDefect {n : Nat} (F : CNF n)
    (t : Fin n → CoverChoice) : Prop :=
  (∀ i, t i ≠ .both) ∧
  ∀ c ∈ F, ∃ l ∈ c, (t l.1).admits l.2 = true

theorem coverZeroDefect_iff {n : Nat} (F : CNF n)
    (t : Fin n → CoverChoice) :
    CoverZeroDefect F t ↔
      (∀ i, t i ≠ .both) ∧ Sat F (fun i => (t i).decode) := by
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    intro c hm
    obtain ⟨l, hl, hv⟩ := hc c hm
    rw [admits_decode (t l.1) l.2 (h l.1)] at hv
    exact ⟨l, hl, of_decide_eq_true hv⟩
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    intro c hm
    obtain ⟨l, hl, hv⟩ := hc c hm
    refine ⟨l, hl, ?_⟩
    rw [admits_decode (t l.1) l.2 (h l.1)]
    exact decide_eq_true hv

theorem existsCoverZeroDefect_iff {n : Nat} (F : CNF n) :
    (∃ t : Fin n → CoverChoice, CoverZeroDefect F t) ↔
      ∃ x : Assignment n, Sat F x := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fun i => (t i).decode, ((coverZeroDefect_iff F t).1 ht).2⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun i => CoverChoice.ofBool (x i), ?_⟩
    apply (coverZeroDefect_iff F _).2
    constructor
    · intro i
      cases h : x i <;> simp [h, CoverChoice.ofBool]
    · have e : (fun i => (CoverChoice.ofBool (x i)).decode) = x := by
        funext i
        cases h : x i <;> simp [h, CoverChoice.ofBool, CoverChoice.decode]
      rw [e]
      exact hx

end PNPFixedSourceGain


namespace PNPFixedSourceGain

-- Section76: finite prefix contraction. No completed Q3 field, Banach
-- postulate, or SAT oracle is imported. The semantic admission of K
-- is separate from its finite metric convergence.
def PrefixAgree {n : Nat} {A : Type} (k : Nat)
    (x y : Fin n → A) : Prop :=
  ∀ i : Fin n, i.val < k → x i = y i

def PrefixContractive {n : Nat} {A : Type}
    (K : (Fin n → A) → (Fin n → A)) : Prop :=
  ∀ k x y, PrefixAgree k x y → PrefixAgree (k+1) (K x) (K y)

def prefixIterate {A : Type} (K : A → A) : Nat → A → A
  | 0, x => x
  | k+1, x => K (prefixIterate K k x)

theorem prefixIterate_agree {n : Nat} {A : Type}
    (K : (Fin n → A) → (Fin n → A)) (h : PrefixContractive K)
    (k : Nat) (x y : Fin n → A) :
    PrefixAgree k (prefixIterate K k x) (prefixIterate K k y) := by
  induction k with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ k ih =>
    exact h k _ _ ih

theorem prefixIterate_collapse {n : Nat} {A : Type}
    (K : (Fin n → A) → (Fin n → A)) (h : PrefixContractive K)
    (x y : Fin n → A) :
    prefixIterate K n x = prefixIterate K n y := by
  funext i
  exact prefixIterate_agree K h n x y i i.isLt

theorem prefixIterate_comm {A : Type} (K : A → A) (k : Nat) (x : A) :
    prefixIterate K k (K x) = K (prefixIterate K k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change K (prefixIterate K k (K x)) = K (K (prefixIterate K k x))
    rw [ih]

theorem prefixIterate_fixed {n : Nat} {A : Type}
    (K : (Fin n → A) → (Fin n → A)) (h : PrefixContractive K)
    (x : Fin n → A) :
    K (prefixIterate K n x) = prefixIterate K n x := by
  calc
    K (prefixIterate K n x) = prefixIterate K n (K x) :=
      (prefixIterate_comm K n x).symm
    _ = prefixIterate K n x := prefixIterate_collapse K h (K x) x

theorem prefixIterate_of_fixed {A : Type} (K : A → A) (x : A)
    (hx : K x = x) (k : Nat) : prefixIterate K k x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change K (prefixIterate K k x) = x
    rw [ih, hx]

theorem prefixFixed_unique {n : Nat} {A : Type}
    (K : (Fin n → A) → (Fin n → A)) (h : PrefixContractive K)
    (x y : Fin n → A) (hx : K x = x) (hy : K y = y) : x = y := by
  calc
    x = prefixIterate K n x := (prefixIterate_of_fixed K x hx n).symm
    _ = prefixIterate K n y := prefixIterate_collapse K h x y
    _ = y := prefixIterate_of_fixed K y hy n

-- Reverse direction: semantic correctness is exactly the missing
-- admission. A valid fixed point of a satisfiable source is sufficient.
theorem prefixCover_decides {n : Nat} (F : CNF n)
    (K : (Fin n → CoverChoice) → (Fin n → CoverChoice))
    (h : PrefixContractive K) (seed : Fin n → CoverChoice)
    (admit : (∃ x : Assignment n, Sat F x) →
      ∀ t, K t = t → CoverZeroDefect F t) :
    CoverZeroDefect F (prefixIterate K n seed) ↔
      ∃ x : Assignment n, Sat F x := by
  constructor
  · intro hz
    exact (existsCoverZeroDefect_iff F).1 ⟨_, hz⟩
  · intro hs
    exact admit hs _ (prefixIterate_fixed K h seed)

end PNPFixedSourceGain


namespace PNPFixedSourceGain
open scoped BigOperators

-- A retained matching owns one original alternative per left coordinate.
-- A cycle changes the right owner by a permutation, not by independent
-- per-row choices. Source membership and third-coordinate debt are separate.
theorem exchangePairPreserved {k : Nat} {E : Type*}
    (left right : E → Fin k) (old next : Fin k → E)
    (π σ : Equiv.Perm (Fin k))
    (oldRight : ∀ i, right (old i) = π i)
    (newLeft : ∀ i, left (next i) = i)
    (newRight : ∀ i, right (next i) = right (old (σ i))) :
    (∀ i, left (next i) = i) ∧
      ∃ τ : Equiv.Perm (Fin k), ∀ i, right (next i) = τ i := by
  refine ⟨newLeft, σ.trans π, ?_⟩
  intro i
  exact (newRight i).trans (oldRight (σ i))

def exchangeCount {k : Nat} (third : Fin k → Fin k) (c : Fin k) : Nat :=
  ∑ i, if third i = c then 1 else 0

def exchangeDebt {k : Nat} (third : Fin k → Fin k) : Nat :=
  ∑ c, exchangeCount third c - 1

theorem exchangeCountTotal {k : Nat} (third : Fin k → Fin k) :
    (∑ c, exchangeCount third c) = k := by
  classical
  unfold exchangeCount
  rw [Finset.sum_comm]
  simp

-- With k selected alternatives and k third owners, zero excess
-- cannot hide a missing owner. This pays the complete third coverage.
theorem exchangeDebtZero {k : Nat} (third : Fin k → Fin k)
    (h : exchangeDebt third = 0) :
    ∀ c, exchangeCount third c = 1 := by
  classical
  have hn : ∀ c, exchangeCount third c ≤ 1 := by
    intro c
    have hle : exchangeCount third c - 1 ≤ exchangeDebt third := by
      unfold exchangeDebt
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (exchangeCount third i - 1))
        (Finset.mem_univ c)
    omega
  intro c
  by_contra hc
  have hlt : exchangeCount third c < 1 := by
    have hle := hn c
    omega
  have hsum : (∑ j, exchangeCount third j) < ∑ j : Fin k, (1 : Nat) :=
    Finset.sum_lt_sum (fun j _ => hn j) ⟨c, Finset.mem_univ c, hlt⟩
  rw [exchangeCountTotal] at hsum
  simpa using hsum

-- Every accepted operation spends at least one integer unit of debt.
-- The existence of an affordable improving cycle is NOT inferred.
theorem exchangeTraceBound (debt : Nat → Nat) (m : Nat)
    (h : ∀ j < m, debt (j+1) < debt j) :
    m + debt m ≤ debt 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := ih (fun j hj => h j (by omega))
    have b := h m (by omega)
    omega

end PNPFixedSourceGain
