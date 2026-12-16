import Mathlib
import Welds.PNPMultiCutCrossingExact
import Welds.PNPFixedSourceGainExact
import Welds.PNPOptimalOwnerTailGainExact

/-!
# Three terminal P0 leaves (C, H, S)

DASHI endpoint integration, not a proof of P=NP or P!=NP.
Cook 1971 doi:10.1145/800157.805047; Karp 1972
doi:10.1007/978-1-4684-2001-2_9; Levin 1973 Math-Net.Ru:ppi914.
Cheraghchi–Hirahara–Myrisiotis–Yoshida, STACS 2021 Thm 1,
doi:10.4230/LIPIcs.STACS.2021.23: external magnification boundary.
Original ordered CNF verifier and gain transport are reused.
Agda's canonical FactorsThrough / ConsumerSufficient owner is the
source of the factorization/non-descent statements; this file pays
classical quantifier duals and a finite-table H carrier.
-/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain

abbrev Source := Σ n : Nat, CNF n
abbrev Witness (F : Source) := Assignment F.1

def InhabitedSource (F : Source) : Prop := ∃ w : Witness F, Sat F.2 w

-- Declared variables, literal occurrences, and ordered clause delimiters
-- are counted. This is a polynomially equivalent grade for explicit
-- variable inventories with binary indices, not a compressed max-ID ABI.
def grade (F : Source) : Nat :=
  F.1 + (F.2.map (fun c => 1 + c.length)).sum

def polyClock (c k m : Nat) : Nat := c * (m+1)^k

/-- The parameter run is the actual bounded interpreter of ONE fixed code.
The formal dual below holds for any run; identifying it with ordinary
machine time, including witness verification, is a separate cost weld.
No mathematical function is admitted to C merely because it is total. -/
abbrev Interpreter (Code : Type) :=
  Code → Nat → (F : Source) → Option (Witness F)

def hit {Code : Type} (run : Interpreter Code)
    (e : Code) (c k : Nat) (F : Source) : Prop :=
  ∃ w : Witness F, run e (polyClock c k (grade F)) F = some w ∧
    Sat F.2 w

def verifiedBit {Code : Type} (run : Interpreter Code)
    (e : Code) (c k : Nat) (F : Source) : Bool :=
  match run e (polyClock c k (grade F)) F with
  | none => false
  | some w => eval F.2 w

theorem verifiedBit_iff {Code : Type} (run : Interpreter Code)
    (e : Code) (c k : Nat) (F : Source) :
    verifiedBit run e c k F = true ↔ hit run e c k F := by
  unfold verifiedBit hit
  cases h : run e (polyClock c k (grade F)) F with
  | none => simp
  | some w => simp [eval_exact]

theorem hit_sound {Code : Type} {run : Interpreter Code}
    {e c k F} (h : hit run e c k F) : InhabitedSource F := by
  obtain ⟨w,_,hw⟩ := h
  exact ⟨w,hw⟩

def C {Code : Type} (run : Interpreter Code) : Prop :=
  ∃ e c k, ∀ F, InhabitedSource F → hit run e c k F

def TailC {Code : Type} (run : Interpreter Code) : Prop :=
  ∃ e c k L, ∀ F, L ≤ grade F → InhabitedSource F → hit run e c k F

def S {Code : Type} (run : Interpreter Code) : Prop :=
  ∀ e c k L, ∃ F, L ≤ grade F ∧ InhabitedSource F ∧ ¬ hit run e c k F

theorem tailDual {Code : Type} (run : Interpreter Code) :
    S run ↔ ¬ TailC run := by
  classical
  constructor
  · rintro h ⟨e,c,k,L,complete⟩
    obtain ⟨F,large,sat,miss⟩ := h e c k L
    exact miss (complete F large sat)
  · intro h e c k L
    by_contra noMiss
    apply h
    refine ⟨e,c,k,L,?_⟩
    intro F large sat
    by_contra miss
    exact noMiss ⟨F,large,sat,miss⟩

theorem C_to_tail {Code : Type} {run : Interpreter Code} :
    C run → TailC run := by
  rintro ⟨e,c,k,complete⟩
  exact ⟨e,c,k,0,fun F _ h => complete F h⟩

/-- Finite patching is explicit, so arbitrary incomplete code families
cannot be mistaken for a cofinal ordinary programming model. -/
theorem constructiveDual {Code : Type} (run : Interpreter Code)
    (patch : TailC run → C run) : C run ↔ ¬ S run := by
  classical
  constructor
  · intro h s
    exact (tailDual run).1 s (C_to_tail h)
  · intro h
    apply patch
    by_contra noTail
    exact h ((tailDual run).2 noTail)

/-- Complete recovery is exactly truth of the actual verified success bit.
The semantic predicate alone does not supply a code or runtime. -/
theorem complete_iff_consumer {Code : Type} (run : Interpreter Code)
    (e : Code) (c k : Nat) :
    (∀ F, InhabitedSource F → hit run e c k F) ↔
    ∀ F, verifiedBit run e c k F = true ↔ InhabitedSource F := by
  constructor
  · intro h F
    exact ⟨fun v => hit_sound ((verifiedBit_iff run e c k F).1 v),
      fun sat => (verifiedBit_iff run e c k F).2 (h F sat)⟩
  · intro h F sat
    exact (verifiedBit_iff run e c k F).1 ((h F).2 sat)

/-- A verified success bit is sound. An inhabited miss collides with
any known empty source for that bit, not necessarily for every state
observer. This is the two-valued specialization of the Agda core. -/
theorem missCollision {Code : Type} (run : Interpreter Code)
    (e : Code) (c k : Nat) (F G : Source)
    (sat : InhabitedSource F) (empty : ¬ InhabitedSource G)
    (miss : ¬ hit run e c k F) :
    verifiedBit run e c k F = verifiedBit run e c k G ∧
      ¬ (InhabitedSource F ↔ InhabitedSource G) := by
  have f0 : verifiedBit run e c k F = false := by
    cases h : verifiedBit run e c k F
    · rfl
    · exact False.elim (miss ((verifiedBit_iff run e c k F).1 h))
  have g0 : verifiedBit run e c k G = false := by
    cases h : verifiedBit run e c k G
    · rfl
    · exact False.elim (empty (hit_sound ((verifiedBit_iff run e c k G).1 h)))
  exact ⟨f0.trans g0.symm, fun h => empty (h.mp sat)⟩

-- Canonical clock family uses the existing original verifier and anchor.
-- Each U_k must have an actual paid implementation, cofinal coverage
-- and finite patching before it is identified with standard SAT search.
abbrev CanonicalRaw := (k n : Nat) → CNF n → Option (Assignment n)

def CanonicalTail (raw : CanonicalRaw) : Prop :=
  ∃ k L, ∀ F : Source, L ≤ grade F → InhabitedSource F →
    score (raw k F.1) F.2 = true

def CanonicalMisses (raw : CanonicalRaw) : Prop :=
  ∀ k L, ∃ F : Source, L ≤ grade F ∧ InhabitedSource F ∧
    score (raw k F.1) F.2 = false

theorem canonicalDual (raw : CanonicalRaw) :
    CanonicalMisses raw ↔ ¬ CanonicalTail raw := by
  classical
  constructor
  · rintro h ⟨k,L,complete⟩
    obtain ⟨F,hL,hs,hm⟩ := h k L
    have bad := hm.symm.trans (complete F hL hs)
    contradiction
  · intro h k L
    by_contra noMiss
    apply h
    refine ⟨k,L,?_⟩
    intro F large sat
    cases hbit : score (raw k F.1) F.2
    · exact False.elim (noMiss ⟨F,large,sat,hbit⟩)
    · rfl

/-- Paid cofinality and realized canonical exits, not a new assumption
that the canonical family succeeds. All clocks are on the original
source and the code-to-clock implementation is independently owed. -/
theorem canonicalTail_iff_C {Code : Type} (run : Interpreter Code)
    (raw : CanonicalRaw) (patch : TailC run → C run)
    (covers : ∀ e c k, ∃ j L, ∀ F : Source, L ≤ grade F →
      hit run e c k F → score (raw j F.1) F.2 = true)
    (realizes : ∀ j, ∃ e c k, ∀ F : Source,
      score (raw j F.1) F.2 = true → hit run e c k F) :
    CanonicalTail raw ↔ C run := by
  constructor
  · rintro ⟨j,L,h⟩
    obtain ⟨e,c,k,paid⟩ := realizes j
    exact patch ⟨e,c,k,L,fun F large sat => paid F (h F large sat)⟩
  · rintro ⟨e,c,k,h⟩
    obtain ⟨j,L,cov⟩ := covers e c k
    exact ⟨j,L,fun F large sat => cov F large (h F sat)⟩

theorem canonicalSeparation_iff_S {Code : Type} (run : Interpreter Code)
    (raw : CanonicalRaw) (patch : TailC run → C run)
    (covers : ∀ e c k, ∃ j L, ∀ F : Source, L ≤ grade F →
      hit run e c k F → score (raw j F.1) F.2 = true)
    (realizes : ∀ j, ∃ e c k, ∀ F : Source,
      score (raw j F.1) F.2 = true → hit run e c k F) :
    CanonicalMisses raw ↔ S run := by
  classical
  constructor
  · intro h
    apply (tailDual run).2
    intro tail
    exact (canonicalDual raw).1 h
      ((canonicalTail_iff_C run raw patch covers realizes).2 (patch tail))
  · intro h
    apply (canonicalDual raw).2
    intro tail
    exact (tailDual run).1 h (C_to_tail
      ((canonicalTail_iff_C run raw patch covers realizes).1 tail))

def CanonicalGains (raw : CanonicalRaw) : Prop :=
  ∀ k L, ∃ (F : Source) (l : Literal F.1),
    L ≤ grade F ∧ score (raw k F.1) F.2 = false ∧
      score (raw k F.1) (F.2 ++ [[l]]) = true

theorem grade_append (n : Nat) (F P : CNF n) :
    grade ⟨n,F⟩ ≤ grade ⟨n,F ++ P⟩ := by
  simp only [grade,List.map_append,List.sum_append]
  omega

private theorem enoughFuel (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0 < (2:Nat)^n := by positivity
    rw [pow_succ]
    omega

/-- All-code gain totality is NOT asserted. This is the exact
anchored canonical gain receiver, reusing PNPTailGain.tailMissGain. -/
theorem canonicalGain_iff_miss (raw : CanonicalRaw) :
    CanonicalGains raw ↔ CanonicalMisses raw := by
  constructor
  · intro h k L
    obtain ⟨F,l,large,miss,child⟩ := h k L
    refine ⟨F,large,?_,miss⟩
    cases hr : PNPFixedSourceGain.run (raw k F.1) (F.2 ++ [[l]]) with
    | none => simp [score,hr] at child
    | some w =>
      have valid := run_sound (raw k F.1) (F.2 ++ [[l]]) w hr
      exact ⟨w,fun c hc => valid c (List.mem_append.mpr (Or.inl hc))⟩
  · intro h k L
    obtain ⟨⟨n,F⟩,large,⟨w,valid⟩,miss⟩ := h k L
    have hn : 0 < n := by
      by_contra hz
      have eq : n = 0 := by omega
      have good := fullPrefixScore (raw k n) F w valid
      have he : prefix F w n = F := by simp [prefix,eq]
      rw [he] at good
      rw [miss] at good
      contradiction
    obtain ⟨G,l,hG,hmiss,hhit⟩ := PNPTailGain.tailMissGain
      (fun G : CNF n => grade ⟨n,G⟩) (grade_append n)
      (raw k n) F w valid hn n L (enoughFuel n) large miss
    exact ⟨⟨n,G⟩,l,hG,hmiss,hhit⟩

-- H is a distinct model, not a SAT search callback.

/-! Section34: literal occurrence splitting, not a tractability claim.
Every ordered triple receives three fresh coordinates, with binary
equality bridges to the original variable inventory. Classical
variable splitting / SAT reductions are prior art. This theorem
explains why exact small local boundary tables cannot alone pay C. -/

def tripleCNF {n m : Nat} (F : Fin m → Fin 3 → Literal n) : CNF n :=
  (List.finRange m).map fun j => (List.finRange 3).map (F j)

def cloneMaster {n m : Nat} (i : Fin n) : Fin (n+3*m) :=
  ⟨i.val,by have hi := i.isLt; omega⟩

def cloneOccurrence {n m : Nat} (j : Fin m) (i : Fin 3) : Fin (n+3*m) :=
  ⟨n+3*j.val+i.val,by have hj := j.isLt; have hi := i.isLt; omega⟩

def cloneBridge {n m : Nat} (p : Fin n) (j : Fin m) (i : Fin 3) :
    CNF (n+3*m) :=
  [[(cloneMaster p,false),(cloneOccurrence j i,true)],
   [(cloneMaster p,true),(cloneOccurrence j i,false)]]

def cloneCNF {n m : Nat} (F : Fin m → Fin 3 → Literal n) :
    CNF (n+3*m) :=
  ((List.finRange m).map fun j =>
    (List.finRange 3).map fun i => (cloneOccurrence j i,(F j i).2)) ++
  ((List.finRange m).flatMap fun j =>
    (List.finRange 3).flatMap fun i => cloneBridge (F j i).1 j i)

theorem tripleSat_iff {n m : Nat} (F : Fin m → Fin 3 → Literal n)
    (x : Assignment n) :
    Sat (tripleCNF F) x ↔ ∀ j, ∃ i, x (F j i).1 = (F j i).2 := by
  constructor
  · intro h j
    obtain ⟨p,hp,he⟩ := h _ (List.mem_map.mpr ⟨j,by simp,rfl⟩)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨i,he⟩
  · intro h c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,hi⟩ := h j
    exact ⟨F j i,List.mem_map.mpr ⟨i,by simp,rfl⟩,hi⟩

theorem cloneSat_iff {n m : Nat} (F : Fin m → Fin 3 → Literal n)
    (y : Assignment (n+3*m)) :
    Sat (cloneCNF F) y ↔
      (∀ j, ∃ i, y (cloneOccurrence j i) = (F j i).2) ∧
      (∀ j i, y (cloneOccurrence j i) = y (cloneMaster (F j i).1)) := by
  constructor
  · intro h
    constructor
    · intro j
      obtain ⟨p,hp,he⟩ := h _
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,by simp,rfl⟩)))
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨i,he⟩
    · intro j i
      let a : Fin (n+3*m) := cloneMaster (F j i).1
      let b : Fin (n+3*m) := cloneOccurrence j i
      have memBridge : ∀ c ∈ cloneBridge (F j i).1 j i, c ∈ cloneCNF F := by
        intro c hc
        apply List.mem_append.mpr
        right
        exact List.mem_flatMap.mpr ⟨j,by simp,List.mem_flatMap.mpr ⟨i,by simp,hc⟩⟩
      have h1 := h [(a,false),(b,true)] (memBridge _ (by simp [cloneBridge,a,b]))
      have h2 := h [(a,true),(b,false)] (memBridge _ (by simp [cloneBridge,a,b]))
      change y b = y a
      cases ha : y a <;> cases hb : y b <;> simp [ha,hb] at h1 h2 ⊢
  · rintro ⟨locals,bridges⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
      obtain ⟨i,hi⟩ := locals j
      exact ⟨(cloneOccurrence j i,(F j i).2),List.mem_map.mpr ⟨i,by simp,rfl⟩,hi⟩
    · obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp hc
      let a : Fin (n+3*m) := cloneMaster (F j i).1
      let b : Fin (n+3*m) := cloneOccurrence j i
      have e : y b = y a := bridges j i
      change c ∈ [[(a,false),(b,true)],[(a,true),(b,false)]] at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · cases ha : y a
        · exact ⟨(a,false),by simp,ha⟩
        · exact ⟨(b,true),by simp,e.trans ha⟩
      · cases ha : y a
        · exact ⟨(b,false),by simp,e.trans ha⟩
        · exact ⟨(a,true),by simp,ha⟩

def cloneLift {n m : Nat} (F : Fin m → Fin 3 → Literal n)
    (x : Assignment n) (v : Fin (n+3*m)) : Bool :=
  if h : v.val < n then x ⟨v.val,h⟩
  else x (F ⟨(v.val-n)/3,by have hv := v.isLt; omega⟩
    ⟨(v.val-n)%3,by omega⟩).1

theorem cloneLift_master {n m : Nat} (F : Fin m → Fin 3 → Literal n)
    (x : Assignment n) (i : Fin n) :
    cloneLift F x (cloneMaster i) = x i := by
  simp [cloneLift,cloneMaster,i.isLt]

theorem cloneLift_occurrence {n m : Nat} (F : Fin m → Fin 3 → Literal n)
    (x : Assignment n) (j : Fin m) (i : Fin 3) :
    cloneLift F x (cloneOccurrence j i) = x (F j i).1 := by
  have hi := i.isLt
  have hj := j.isLt
  have hp : ¬ (cloneOccurrence (n:=n) j i).val < n := by
    change ¬ n+3*j.val+i.val < n
    omega
  have hd : ((cloneOccurrence (n:=n) j i).val-n)/3 = j.val := by
    change (n+3*j.val+i.val-n)/3 = j.val
    omega
  have hr : ((cloneOccurrence (n:=n) j i).val-n)%3 = i.val := by
    change (n+3*j.val+i.val-n)%3 = i.val
    omega
  unfold cloneLift
  rw [dif_neg hp]
  have ej : (⟨((cloneOccurrence (n:=n) j i).val-n)/3,by rw [hd]; exact hj⟩ : Fin m) = j :=
    Fin.ext hd
  have ei : (⟨((cloneOccurrence (n:=n) j i).val-n)%3,by rw [hr]; exact hi⟩ : Fin 3) = i :=
    Fin.ext hr
  rw [ej,ei]

theorem cloneSourceInhabited_iff {n m : Nat} (F : Fin m → Fin 3 → Literal n) :
    InhabitedSource ⟨n,tripleCNF F⟩ ↔
    InhabitedSource ⟨n+3*m,cloneCNF F⟩ := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨cloneLift F x,(cloneSat_iff F _).2 ⟨?_,?_⟩⟩
    · intro j
      obtain ⟨i,hi⟩ := (tripleSat_iff F x).1 hx j
      exact ⟨i,(cloneLift_occurrence F x j i).trans hi⟩
    · intro j i
      rw [cloneLift_occurrence,cloneLift_master]
  · rintro ⟨y,hy⟩
    let x : Assignment n := fun i => y (cloneMaster i)
    refine ⟨x,(tripleSat_iff F x).2 ?_⟩
    intro j
    obtain ⟨i,hi⟩ := ((cloneSat_iff F y).1 hy).1 j
    exact ⟨i,(((cloneSat_iff F y).1 hy).2 j i).symm.trans hi⟩

#print axioms cloneSourceInhabited_iff


/-! Section36: exact majority lift of arbitrary ordered 3-CNF.
The lifted satisfying set, when nonempty, contains a point and all
of its one-coordinate flips. Hence its binary affine hull is full.
This is a reduction/control, not a SAT lower bound. -/

def majority3 (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

def majorityCoord {n : Nat} (i : Fin n) (j : Fin 3) : Fin (3*n) :=
  ⟨3*i.val+j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩

def majorityPull {n : Nat} (y : Assignment (3*n)) : Assignment n :=
  fun i => majority3 (y (majorityCoord i 0))
    (y (majorityCoord i 1)) (y (majorityCoord i 2))

def majorityPair {n : Nat} (l : Literal n) (p : Fin 3) : List (Literal (3*n)) :=
  if p = 0 then [(majorityCoord l.1 0,l.2),(majorityCoord l.1 1,l.2)]
  else if p = 1 then [(majorityCoord l.1 0,l.2),(majorityCoord l.1 2,l.2)]
  else [(majorityCoord l.1 1,l.2),(majorityCoord l.1 2,l.2)]

def pairHit {n : Nat} (y : Assignment n) (c : List (Literal n)) : Prop :=
  ∃ l ∈ c, y l.1 = l.2

theorem majorityPair_all_iff {n : Nat} (y : Assignment (3*n)) (l : Literal n) :
    (∀ p : Fin 3, pairHit y (majorityPair l p)) ↔ majorityPull y l.1 = l.2 := by
  rcases l with ⟨i,b⟩
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    cases b <;> cases e0 : y (majorityCoord i 0) <;>
      cases e1 : y (majorityCoord i 1) <;>
      cases e2 : y (majorityCoord i 2) <;>
      simp_all [pairHit,majorityPair,majorityPull,majority3]
  · intro h p
    fin_cases p <;> cases b <;> cases e0 : y (majorityCoord i 0) <;>
      cases e1 : y (majorityCoord i 1) <;>
      cases e2 : y (majorityCoord i 2) <;>
      simp_all [pairHit,majorityPair,majorityPull,majority3]

def majorityExpandedClause {n : Nat} (f : Fin 3 → Literal n)
    (a b c : Fin 3) : List (Literal (3*n)) :=
  majorityPair (f 0) a ++ majorityPair (f 1) b ++ majorityPair (f 2) c

def majorityCNF {n m : Nat} (F : Fin m → Fin 3 → Literal n) : CNF (3*n) :=
  (List.finRange m).flatMap fun j =>
    (List.finRange 3).flatMap fun a =>
      (List.finRange 3).flatMap fun b =>
        (List.finRange 3).map fun c => majorityExpandedClause (F j) a b c

theorem majorityExpandedClause_iff {n : Nat} (y : Assignment (3*n))
    (f : Fin 3 → Literal n) :
    (∀ a b c, pairHit y (majorityExpandedClause f a b c)) ↔
      ∃ i, majorityPull y (f i).1 = (f i).2 := by
  classical
  have split (a b c : Fin 3) :
      pairHit y (majorityExpandedClause f a b c) ↔
        pairHit y (majorityPair (f 0) a) ∨
        pairHit y (majorityPair (f 1) b) ∨
        pairHit y (majorityPair (f 2) c) := by
    simp only [pairHit,majorityExpandedClause,List.mem_append]
    aesop
  constructor
  · intro h
    by_contra no
    push_neg at no
    have h0 : ¬ ∀ p, pairHit y (majorityPair (f 0) p) :=
      fun z => no 0 ((majorityPair_all_iff y (f 0)).1 z)
    have h1 : ¬ ∀ p, pairHit y (majorityPair (f 1) p) :=
      fun z => no 1 ((majorityPair_all_iff y (f 1)).1 z)
    have h2 : ¬ ∀ p, pairHit y (majorityPair (f 2) p) :=
      fun z => no 2 ((majorityPair_all_iff y (f 2)).1 z)
    obtain ⟨a,ha⟩ := not_forall.mp h0
    obtain ⟨b,hb⟩ := not_forall.mp h1
    obtain ⟨c,hc⟩ := not_forall.mp h2
    rcases (split a b c).1 (h a b c) with h | h | h
    · exact ha h
    · exact hb h
    · exact hc h
  · rintro ⟨i,hi⟩ a b c
    apply (split a b c).2
    fin_cases i
    · exact Or.inl ((majorityPair_all_iff y (f 0)).2 hi a)
    · exact Or.inr (Or.inl ((majorityPair_all_iff y (f 1)).2 hi b))
    · exact Or.inr (Or.inr ((majorityPair_all_iff y (f 2)).2 hi c))

theorem majoritySat_iff {n m : Nat} (F : Fin m → Fin 3 → Literal n)
    (y : Assignment (3*n)) :
    Sat (majorityCNF F) y ↔ Sat (tripleCNF F) (majorityPull y) := by
  rw [tripleSat_iff]
  constructor
  · intro h j
    apply (majorityExpandedClause_iff y (F j)).1
    intro a b c
    apply h
    exact List.mem_flatMap.mpr ⟨j,by simp,List.mem_flatMap.mpr
      ⟨a,by simp,List.mem_flatMap.mpr ⟨b,by simp,List.mem_map.mpr
        ⟨c,by simp,rfl⟩⟩⟩⟩
  · intro h d hd
    obtain ⟨j,_,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨a,_,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨b,_,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
    exact (majorityExpandedClause_iff y (F j)).2 (h j) a b c

def majorityLift {n : Nat} (x : Assignment n) : Assignment (3*n) :=
  fun v => x ⟨v.val / 3,by have hv := v.isLt; omega⟩

theorem majorityLift_coord {n : Nat} (x : Assignment n) (i : Fin n) (j : Fin 3) :
    majorityLift x (majorityCoord i j) = x i := by
  unfold majorityLift
  have h : (majorityCoord i j).val / 3 = i.val := by
    change (3*i.val+j.val)/3 = i.val
    have hj := j.isLt
    omega
  congr 1
  exact Fin.ext h

def majorityFlip {n : Nat} (x : Assignment n) (v : Fin n) : Assignment n :=
  fun j => if j = v then !(x j) else x j

theorem majorityPull_lift {n : Nat} (x : Assignment n) :
    majorityPull (majorityLift x) = x := by
  funext i
  simp only [majorityPull,majorityLift_coord]
  cases x i <;> rfl

theorem majorityPull_singleFlip {n : Nat} (x : Assignment n) (v : Fin (3*n)) :
    majorityPull (majorityFlip (majorityLift x) v) = x := by
  funext i
  have distinct (a b : Fin 3) (h : a ≠ b) : majorityCoord i a ≠ majorityCoord i b := by
    intro e
    apply h
    apply Fin.ext
    have he := congrArg Fin.val e
    change 3*i.val+a.val = 3*i.val+b.val at he
    omega
  have h01 := distinct 0 1 (by decide)
  have h02 := distinct 0 2 (by decide)
  have h12 := distinct 1 2 (by decide)
  by_cases e0 : majorityCoord i 0 = v <;>
    by_cases e1 : majorityCoord i 1 = v <;>
    by_cases e2 : majorityCoord i 2 = v <;>
    cases hx : x i <;>
    simp_all [majorityPull,majorityFlip,majorityLift_coord,majority3]

theorem majoritySourceInhabited_iff {n m : Nat} (F : Fin m → Fin 3 → Literal n) :
    InhabitedSource ⟨n,tripleCNF F⟩ ↔ InhabitedSource ⟨3*n,majorityCNF F⟩ := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨majorityLift x,(majoritySat_iff F _).2 ?_⟩
    rwa [majorityPull_lift]
  · rintro ⟨y,h⟩
    exact ⟨majorityPull y,(majoritySat_iff F y).1 h⟩

theorem majorityFullNeighbourhood {n m : Nat} (F : Fin m → Fin 3 → Literal n)
    (x : Assignment n) (h : Sat (tripleCNF F) x) :
    Sat (majorityCNF F) (majorityLift x) ∧
      ∀ v : Fin (3*n), Sat (majorityCNF F) (majorityFlip (majorityLift x) v) := by
  constructor
  · apply (majoritySat_iff F _).2
    rwa [majorityPull_lift]
  · intro v
    apply (majoritySat_iff F _).2
    rwa [majorityPull_singleFlip]

#print axioms majoritySourceInhabited_iff
#print axioms majorityFullNeighbourhood


/-! Section38: an original-source one-defect repair reduction.
A single switch guards every original clause, while its unit pin
requires activation. No SAT witness is needed to construct the
initial one-defect assignment. This is a standard selector gadget,
not a lower bound against arbitrary recovery algorithms. -/

def debtPort {n : Nat} (i : Fin n) : Fin (n+1) :=
  ⟨i.val,by have h := i.isLt; omega⟩

def debtSwitch (n : Nat) : Fin (n+1) := ⟨n,by omega⟩

def debtClause {n : Nat} (c : List (Literal n)) : List (Literal (n+1)) :=
  (debtSwitch n,false) :: c.map (fun l => (debtPort l.1,l.2))

def debtCNF {n : Nat} (F : CNF n) : CNF (n+1) :=
  [(debtSwitch n,true)] :: F.map debtClause

def debtPull {n : Nat} (y : Assignment (n+1)) : Assignment n :=
  fun i => y (debtPort i)

def debtLift {n : Nat} (x : Assignment n) (b : Bool) : Assignment (n+1) :=
  fun j => if h : j.val < n then x ⟨j.val,h⟩ else b

theorem debtLift_port {n : Nat} (x : Assignment n) (b : Bool) (i : Fin n) :
    debtLift x b (debtPort i) = x i := by
  simp [debtLift,debtPort,i.isLt]

theorem debtLift_switch {n : Nat} (x : Assignment n) (b : Bool) :
    debtLift x b (debtSwitch n) = b := by
  simp [debtLift,debtSwitch]

theorem debtSat_iff {n : Nat} (F : CNF n) (y : Assignment (n+1)) :
    Sat (debtCNF F) y ↔ y (debtSwitch n) = true ∧ Sat F (debtPull y) := by
  constructor
  · intro h
    obtain ⟨p,hp,hv⟩ := h [(debtSwitch n,true)] (by simp [debtCNF])
    have ep : p = (debtSwitch n,true) := by simpa using hp
    subst p
    refine ⟨hv,?_⟩
    intro c hc
    obtain ⟨p,hp,he⟩ := h (debtClause c)
      (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨c,hc,rfl⟩)))
    simp only [debtClause,List.mem_cons,List.mem_map] at hp
    rcases hp with hp | ⟨l,hl,ep⟩
    · subst p
      rw [hv] at he
      contradiction
    · subst p
      exact ⟨l,hl,he⟩
  · rintro ⟨hb,h⟩ c hc
    simp only [debtCNF,List.mem_cons,List.mem_map] at hc
    rcases hc with rfl | ⟨d,hd,rfl⟩
    · exact ⟨(debtSwitch n,true),by simp,hb⟩
    · obtain ⟨l,hl,hv⟩ := h d hd
      exact ⟨(debtPort l.1,l.2),List.mem_cons.mpr
        (Or.inr (List.mem_map.mpr ⟨l,hl,rfl⟩)),hv⟩

theorem debtInhabited_iff {n : Nat} (F : CNF n) :
    InhabitedSource ⟨n+1,debtCNF F⟩ ↔ InhabitedSource ⟨n,F⟩ := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨debtPull y,((debtSat_iff F y).1 hy).2⟩
  · rintro ⟨x,hx⟩
    refine ⟨debtLift x true,(debtSat_iff F _).2 ⟨debtLift_switch x true,?_⟩⟩
    have he : debtPull (debtLift x true) = x := by
      funext i
      exact debtLift_port x true i
    rw [he]
    exact hx

-- Count original clause OCCURRENCES, including repeated clauses.
def defectCount {n : Nat} (F : CNF n) (x : Assignment n) : Nat :=
  (F.filter (fun c => !(evalClause x c))).length

theorem defectCount_zero_iff {n : Nat} (F : CNF n) (x : Assignment n) :
    defectCount F x = 0 ↔ Sat F x := by
  induction F with
  | nil => simp [defectCount,Sat]
  | cons c F ih =>
    cases hc : evalClause x c <;>
      simp_all [defectCount,Sat,evalClause,List.any_eq_true]

theorem debtSeed_one {n : Nat} (F : CNF n) (x : Assignment n) :
    defectCount (debtCNF F) (debtLift x false) = 1 := by
  have hg : ∀ c : List (Literal n),
      evalClause (debtLift x false) (debtClause c) = true := by
    intro c
    simp [evalClause,debtClause,debtLift_switch]
  have htail : ((F.map debtClause).filter
      (fun c => !(evalClause (debtLift x false) c))) = [] := by
    induction F with
    | nil => rfl
    | cons c F ih => simp [hg,ih]
  simp [defectCount,debtCNF,evalClause,debtLift_switch,htail]

-- Even a move of arbitrary radius with strictly smaller integral
-- defect must recover an original satisfying witness. The initial
-- one-defect promise is not a shortcut around arbitrary SAT.
theorem debtStrictRepair_iff {n : Nat} (F : CNF n) (seed : Assignment n) :
    (∃ y : Assignment (n+1),
      defectCount (debtCNF F) y <
        defectCount (debtCNF F) (debtLift seed false)) ↔
      InhabitedSource ⟨n,F⟩ := by
  rw [debtSeed_one]
  constructor
  · rintro ⟨y,hy⟩
    have hz : defectCount (debtCNF F) y = 0 := by omega
    exact (debtInhabited_iff F).1 ⟨y,(defectCount_zero_iff _ _).1 hz⟩
  · intro h
    obtain ⟨y,hy⟩ := (debtInhabited_iff F).2 h
    exact ⟨y,by rw [(defectCount_zero_iff _ _).2 hy]; decide⟩

#print axioms debtSat_iff
#print axioms debtStrictRepair_iff


-- Exact original clause-occurrence energy balance. No improvement
-- assumption: the focused walk may intentionally increase its defect.
def makeCount {n : Nat} (F : CNF n) (x y : Assignment n) : Nat :=
  (F.filter (fun c => !evalClause x c && evalClause y c)).length

def breakCount {n : Nat} (F : CNF n) (x y : Assignment n) : Nat :=
  (F.filter (fun c => evalClause x c && !evalClause y c)).length

theorem signedDefectBalance {n : Nat} (F : CNF n) (x y : Assignment n) :
    defectCount F y + makeCount F x y =
      defectCount F x + breakCount F x y := by
  induction F with
  | nil => simp [defectCount,makeCount,breakCount]
  | cons c cs ih =>
    cases hx : evalClause x c <;> cases hy : evalClause y c <;>
      simp [defectCount,makeCount,breakCount,hx,hy] at * <;> omega

def flipCoordinate {n : Nat} (x : Assignment n) (i : Fin n) : Assignment n :=
  fun j => if j=i then !x j else x j

theorem untouchedClauseFlip {n : Nat} (x : Assignment n) (i : Fin n)
    (c : List (Literal n)) (untouched : ∀ l ∈ c, l.1 ≠ i) :
    evalClause (flipCoordinate x i) c = evalClause x c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    have h : l.1 ≠ i := untouched l (by simp)
    have tail : ∀ p ∈ cs, p.1 ≠ i := fun p hp => untouched p (by simp [hp])
    have e := ih tail
    simp only [evalClause] at e
    simp only [evalClause,List.any_cons]
    rw [e]
    simp [flipCoordinate,h]

#print axioms signedDefectBalance
#print axioms untouchedClauseFlip


namespace MCSP

structure Gate where
  left : Nat
  right : Nat
  op : Fin 16

structure Circuit where
  gates : List Gate
  output : Nat

def legalGates : Nat → List Gate → Bool
  | _, [] => true
  | wires, g :: rest =>
    decide (g.left < wires ∧ g.right < wires) && legalGates (wires+1) rest

def legal (n : Nat) (c : Circuit) : Bool :=
  legalGates (n+2) c.gates && decide (c.output < n+2+c.gates.length)

def evalWith (initial : List Bool) (c : Circuit) : Bool :=
  let values := c.gates.foldl (fun vs g =>
    let i := (if vs[g.left]?.getD false then 2 else 0) +
      (if vs[g.right]?.getD false then 1 else 0)
    vs ++ [Nat.testBit g.op.val i]) initial
  values[c.output]?.getD false

def evalCircuit (n : Nat) (c : Circuit) (address : Nat) : Bool :=
  evalWith ([false,true] ++ (List.range n).map (Nat.testBit address)) c

abbrev Table (n : Nat) := Fin (2^n) → Bool

def LowB2 (n s : Nat) (x : Table n) : Prop :=
  ∃ c : Circuit, legal n c = true ∧ c.gates.length ≤ s ∧
    ∀ i : Fin (2^n), evalCircuit n c i.val = x i

-- Published CHMY §2.1 uses AND/OR/NOT, not the free-constant B2
-- experimental language. Retain separate exact gate budgets.
-- 8 = AND, 14 = OR, 3 = NOT of the first wire (unary).
def standardGate (g : Gate) : Bool :=
  decide (g.op.val = 8 ∨ g.op.val = 14 ∨
    (g.op.val = 3 ∧ g.left = g.right))

def legalStandard (n : Nat) (c : Circuit) : Bool :=
  legalGates n c.gates && c.gates.all standardGate &&
    decide (c.output < n+c.gates.length)

def evalStandard (n : Nat) (c : Circuit) (address : Nat) : Bool :=
  evalWith ((List.range n).map (Nat.testBit address)) c

-- Explicit fan-in-two convention, no free constants. For n>=1,
-- constants are constructible with paid gates. Exact source-basis
-- and machine-ABI correspondence remains an external transport.
def Low (n s : Nat) (x : Table n) : Prop :=
  ∃ c : Circuit, legalStandard n c = true ∧ c.gates.length ≤ s ∧
    ∀ i : Fin (2^n), evalStandard n c i.val = x i

inductive Move where
  | left | stay | right

/-- Ordinary one-way read-only input / two-way local work-head model.
Finite control and work alphabet, no local query oracle. Unlike the
clamped Section65 regression, head addresses here are integers.
The currently scanned input symbol can be observed while the input
head stays; advance is part of the finite transition. -/
structure Machine where
  extraStates : Nat
  extraSymbols : Nat
  delta : Fin (extraStates+1) → Fin (extraSymbols+3) → Fin 3 →
    Sum Bool (Fin (extraStates+1)) × Fin (extraSymbols+3) × Move × Bool

structure Config (M : Machine) where
  state : Sum Bool (Fin (M.extraStates+1))
  head : Int
  cursor : Nat
  tape : Int → Fin (M.extraSymbols+3)

def initial (M : Machine) : Config M :=
  ⟨Sum.inr 0,0,0,fun _ => ⟨2,by omega⟩⟩

def inputAt {n : Nat} (x : Table n) (p : Nat) : Fin 3 :=
  if h : p < 2^n then if x ⟨p,h⟩ then 1 else 0 else 2

def advance {n : Nat} (M : Machine) (x : Table n)
    (c : Config M) (q : Fin (M.extraStates+1)) : Config M :=
  let input := inputAt x c.cursor
  let (state,write,move,consume) := M.delta q (c.tape c.head) input
  let head := match move with
    | .left => c.head - 1
    | .stay => c.head
    | .right => c.head + 1
  ⟨state,head,
    if consume && decide (c.cursor < 2^n) then c.cursor+1 else c.cursor,
    fun p => if p = c.head then write else c.tape p⟩

-- Fuel counts original transitions; it does NOT count Lean evaluation.
-- Timeout is none, including a live state exactly at the cap.
def runFrom {n : Nat} (M : Machine) (x : Table n) :
    Nat → Config M → Option Bool
  | 0, c => match c.state with
    | .inl b => some b
    | .inr _ => none
  | t+1, c => match c.state with
    | .inl b => some b
    | .inr q => runFrom M x t (advance M x c q)

def run {n : Nat} (M : Machine) (t : Nat) (x : Table n) : Option Bool :=
  runFrom M x t (initial M)

-- Real exponents avoid assuming the unknown magnification threshold
-- rational or treating a larger threshold as logically interchangeable.
noncomputable def threshold (mu : ℝ) (n : Nat) : Nat :=
  Nat.floor (Real.rpow 2 (mu * (n : ℝ)))

noncomputable def nearClock (c n : Nat) : Nat :=
  Nat.floor ((c : ℝ) * Real.rpow ((2^n : Nat) : ℝ) ((101 : ℝ)/100))

def Failure (mu : ℝ) (M : Machine) (c n : Nat) (x : Table n) : Prop :=
  match run M (nearClock c n) x with
  | none => True
  | some false => Low n (threshold mu n) x
  | some true => ¬ Low n (threshold mu n) x


-- Exact rational threshold and clock readback from integer certificates.
-- No approximation of the fixed real threshold. The native theorem
-- accepts the two inequalities checked by the literal integer root search.
theorem floorOfPowSandwich (x : ℝ) (hx : 0 ≤ x) (d k : Nat)
    (hd : 0 < d) (lo : (k : ℝ)^d ≤ x^d)
    (hi : x^d < ((k : ℝ)+1)^d) : Nat.floor x = k := by
  apply (Nat.floor_eq_iff hx).2
  exact ⟨le_of_pow_le_pow_left₀ (Nat.ne_of_gt hd) hx lo,
    lt_of_pow_lt_pow_left₀ d (by positivity) hi⟩

theorem rationalThresholdSandwich (a b n s : Nat) (hb : 0 < b)
    (lo : s^b ≤ 2^(a*n)) (hi : 2^(a*n) < (s+1)^b) :
    threshold ((a : ℝ)/(b : ℝ)) n = s := by
  unfold threshold
  let x := Real.rpow 2 (((a : ℝ)/(b : ℝ))*(n : ℝ))
  have hx : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have ex : ((a : ℝ)/(b : ℝ)*(n : ℝ))*(b : ℝ) = ((a*n : Nat) : ℝ) := by
    push_cast
    field_simp
  have xp : x^b = (2 : ℝ)^(a*n) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ex,
        Real.rpow_natCast]
  change Nat.floor x = s
  apply floorOfPowSandwich x hx b s hb
  · rw [xp]
    exact_mod_cast lo
  · rw [xp]
    exact_mod_cast hi

theorem nearClockSandwich (c n T : Nat)
    (lo : T^100 ≤ c^100 * 2^(101*n))
    (hi : c^100 * 2^(101*n) < (T+1)^100) :
    nearClock c n = T := by
  unfold nearClock
  let x := (c : ℝ)*Real.rpow ((2^n : Nat) : ℝ) ((101 : ℝ)/100)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have xp : x^100 = (c : ℝ)^100 * (2 : ℝ)^(101*n) := by
    dsimp [x]
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ ((2^n : Nat) : ℝ))]
    have e : ((101 : ℝ)/100)*(100 : Nat) = (101 : Nat) := by norm_num
    rw [e, Real.rpow_natCast]
    push_cast
    rw [← pow_mul, Nat.mul_comm n 101]
  change Nat.floor x = T
  apply floorOfPowSandwich x hx 100 T (by decide)
  · rw [xp]
    exact_mod_cast lo
  · rw [xp]
    exact_mod_cast hi

-- Bind the computed integers to the same actual original failure arms.
theorem rationalFailureExact (a b n s T c : Nat) (hb : 0 < b)
    (sl : s^b ≤ 2^(a*n)) (sh : 2^(a*n) < (s+1)^b)
    (tl : T^100 ≤ c^100*2^(101*n))
    (th : c^100*2^(101*n) < (T+1)^100)
    (M : Machine) (x : Table n) :
    Failure ((a : ℝ)/(b : ℝ)) M c n x ↔
      (match run M T x with
      | none => True
      | some false => Low n s x
      | some true => ¬ Low n s x) := by
  unfold Failure
  rw [rationalThresholdSandwich a b n s hb sl sh, nearClockSandwich c n T tl th]

#print axioms rationalThresholdSandwich
#print axioms nearClockSandwich
#print axioms rationalFailureExact

def CorrectTail (mu : ℝ) (M : Machine) (c L : Nat) : Prop :=
  ∀ n, L ≤ n → ∀ x : Table n, ¬ Failure mu M c n x

def HAt (mu : ℝ) : Prop :=
  ∀ (M : Machine) (c : Nat), 0 < c →
    ∀ L, ∃ n, L ≤ n ∧ ∃ x : Table n, Failure mu M c n x

-- Do not require HAt for all positive exponents: large thresholds
-- eventually make the entire truth-table language low. Only a
-- sufficiently small positive neighbourhood is a viable target.
def H : Prop :=
  ∃ delta : ℝ, 0 < delta ∧
    ∀ mu : ℝ, 0 < mu → mu ≤ delta → HAt mu

theorem hittingDual (mu : ℝ) :
    HAt mu ↔ ¬ (∃ (M : Machine) (c L : Nat),
      0 < c ∧ CorrectTail mu M c L) := by
  classical
  constructor
  · rintro h ⟨M,c,L,hc,correct⟩
    obtain ⟨n,large,x,fail⟩ := h M c hc L
    exact correct n large x fail
  · intro h M c hc L
    by_contra noFail
    apply h
    refine ⟨M,c,L,hc,?_⟩
    intro n large x fail
    exact noFail ⟨n,large,x,fail⟩

-- CHMY Thm1 is not silently turned into an axiom or an implementation.
-- The actual model/basis and finite-exception transport must be supplied.
theorem H_to_S {Code : Type} (recover : Interpreter Code)
    (patch : TailC recover → C recover)
    (magnificationContrapositive : C recover → ∀ delta : ℝ, 0 < delta →
      ∃ mu : ℝ, 0 < mu ∧ mu ≤ delta ∧
        ∃ (M : Machine) (c L : Nat), 0 < c ∧ CorrectTail mu M c L) :
    H → S recover := by
  rintro ⟨delta,hdelta,h⟩
  apply (tailDual recover).2
  intro tail
  obtain ⟨mu,hmu,small,M,c,L,hc,correct⟩ :=
    magnificationContrapositive (patch tail) delta hdelta
  exact (hittingDual mu).mp (h mu hmu small) ⟨M,c,L,hc,correct⟩

/-- Alternative: a single exponent known to have the published upper
transfer suffices. No assertion that an arbitrary exponent has it. -/
theorem calibratedH_to_S {Code : Type} (recover : Interpreter Code)
    (patch : TailC recover → C recover) (mu : ℝ)
    (upper : C recover → ∃ (M : Machine) (c L : Nat),
      0 < c ∧ CorrectTail mu M c L) :
    HAt mu → S recover := by
  intro h
  apply (tailDual recover).2
  intro tail
  exact (hittingDual mu).mp h (upper (patch tail))

/-! Direct finite H failure production on the SAME terminal carrier.
No lower bound is inferred from finite exhaustion. Classical circuit
enumeration is independent of the candidate's actual transition clock.
Reuse Low, run, Failure; no B2 language substitution. -/

def gatesAt (w : Nat) : List Gate :=
  (List.finRange w).flatMap fun a =>
    (List.finRange w).flatMap fun b =>
      (List.finRange 16).map fun op => ⟨a.val,b.val,op⟩

theorem gateAt_complete (w : Nat) (g : Gate)
    (ha : g.left < w) (hb : g.right < w) : g ∈ gatesAt w := by
  rcases g with ⟨a,b,op⟩
  unfold gatesAt
  apply List.mem_flatMap.mpr
  refine ⟨⟨a,ha⟩,by simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨b,hb⟩,by simp,?_⟩
  exact List.mem_map.mpr ⟨op,by simp,rfl⟩

def gateLists : Nat → Nat → List (List Gate)
  | _, 0 => [[]]
  | w, k+1 => (gatesAt w).flatMap fun g =>
      (gateLists (w+1) k).map (fun gs => g::gs)

theorem gateLists_complete (w : Nat) (gs : List Gate)
    (h : legalGates w gs = true) :
    gs ∈ gateLists w gs.length := by
  induction gs generalizing w with
  | nil => simp [gateLists]
  | cons g gs ih =>
    have hh : (g.left < w ∧ g.right < w) ∧
        legalGates (w+1) gs = true := by
      simpa [legalGates] using h
    simp only [List.length_cons,gateLists]
    exact List.mem_flatMap.mpr
      ⟨g,gateAt_complete w g hh.1.1 hh.1.2,
        List.mem_map.mpr ⟨gs,ih (w+1) hh.2,rfl⟩⟩

def circuitInventory (n s : Nat) : List Circuit :=
  (List.range (s+1)).flatMap fun k =>
    (gateLists n k).flatMap fun gs =>
      (List.range (n+k)).map fun out => ⟨gs,out⟩

theorem inventory_complete (n s : Nat) (c : Circuit)
    (hl : legalStandard n c = true) (hs : c.gates.length ≤ s) :
    c ∈ circuitInventory n s := by
  have h : legalGates n c.gates = true ∧
      c.gates.all standardGate = true ∧
      c.output < n+c.gates.length := by
    simpa [legalStandard,Bool.and_eq_true,and_assoc] using hl
  rcases c with ⟨gs,out⟩
  unfold circuitInventory
  apply List.mem_flatMap.mpr
  refine ⟨gs.length,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_flatMap.mpr ⟨gs,gateLists_complete n gs h.1,
    List.mem_map.mpr ⟨out,List.mem_range.mpr h.2.2,rfl⟩⟩

def lowCheck (n s : Nat) (x : Table n) : Bool :=
  (circuitInventory n s).any fun c =>
    legalStandard n c && decide (c.gates.length ≤ s) &&
      (List.finRange (2^n)).all (fun i =>
        decide (evalStandard n c i.val = x i))

theorem lowCheck_exact (n s : Nat) (x : Table n) :
    lowCheck n s x = true ↔ Low n s x := by
  simp only [lowCheck,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,Low,and_assoc]
  constructor
  · rintro ⟨c,_,hl,hs,he⟩
    exact ⟨c,hl,hs,fun i => he i (by simp)⟩
  · rintro ⟨c,hl,hs,he⟩
    exact ⟨c,inventory_complete n s c hl hs,hl,hs,
      fun i _ => he i⟩

-- Explicit finite input inventory without assuming a noncomputable
-- enumeration of arbitrary functions. Both Boolean extensions occur.
def boolTables : (k : Nat) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k+1 => (boolTables k).flatMap fun f =>
      [Fin.cons false f,Fin.cons true f]

theorem boolTables_complete (k : Nat) (x : Fin k → Bool) :
    x ∈ boolTables k := by
  induction k with
  | zero =>
    have h : x = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    simp [boolTables,h]
  | succ k ih =>
    let tail : Fin k → Bool := fun i => x i.succ
    have h : Fin.cons (x 0) tail = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [tail]
    simp only [boolTables]
    apply List.mem_flatMap.mpr
    refine ⟨tail,ih tail,?_⟩
    cases hx : x 0
    · exact List.mem_cons.mpr (Or.inl (by simpa [hx] using h.symm))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
        (Or.inl (by simpa [hx] using h.symm))))

-- Actual original-machine failure at an exact integer gate cap and
-- transition cap. Threshold/clock conversion is not a simulation.
def failureCheck (M : Machine) (n s t : Nat) (x : Table n) : Bool :=
  match run M t x with
  | none => true
  | some false => lowCheck n s x
  | some true => !(lowCheck n s x)

theorem failureCheck_exact (mu : ℝ) (M : Machine) (c n : Nat)
    (x : Table n) :
    failureCheck M n (threshold mu n) (nearClock c n) x = true ↔
      Failure mu M c n x := by
  unfold failureCheck Failure
  cases h : run M (nearClock c n) x with
  | none => simp
  | some b =>
    cases b
    · exact lowCheck_exact n (threshold mu n) x
    · cases hl : lowCheck n (threshold mu n) x
      · have hn : ¬ Low n (threshold mu n) x := fun hp => by
          have ht := (lowCheck_exact n (threshold mu n) x).2 hp
          rw [hl] at ht
          contradiction
        simp [hn]
      · have hp := (lowCheck_exact n (threshold mu n) x).1 hl
        simp [hp]

-- Search directly for an original failure. This returns a table,
-- not an observer collision or a surrogate decision problem.
def findFailureAt (M : Machine) (n s t : Nat) : Option (Table n) :=
  (boolTables (2^n)).find? (failureCheck M n s t)

theorem findFailureAt_sound (mu : ℝ) (M : Machine) (c n : Nat)
    (x : Table n)
    (h : findFailureAt M n (threshold mu n) (nearClock c n) = some x) :
    Failure mu M c n x := by
  apply (failureCheck_exact mu M c n x).1
  unfold findFailureAt at h
  exact List.find?_some h

theorem findFailureAt_exhausted (mu : ℝ) (M : Machine) (c n : Nat)
    (h : findFailureAt M n (threshold mu n) (nearClock c n) = none) :
    ∀ x : Table n, ¬ Failure mu M c n x := by
  intro x bad
  have hb := (failureCheck_exact mu M c n x).2 bad
  unfold findFailureAt at h
  have no := List.find?_eq_none.mp h x (boolTables_complete (2^n) x)
  simp [hb] at no

-- Direct pointwise HAt producer when an actual finite search succeeds.
-- The missing universal theorem is a successful n>=L for EVERY M,c,L.
theorem foundFailureInhabitsHAtInstance (mu : ℝ) (M : Machine)
    (c n L : Nat) (large : L ≤ n) (x : Table n)
    (found : findFailureAt M n (threshold mu n) (nearClock c n) = some x) :
    ∃ m, L ≤ m ∧ ∃ y : Table m, Failure mu M c m y :=
  ⟨n,large,x,findFailureAt_sound mu M c n x found⟩


/-! Section27: direct online splice on this exact Machine. Timed
crossing labels synchronize controls on a side change; the currently
scanned symbol must agree even if the input cursor does not consume.
No assumption about work-tape representation or a copied input. -/

def tick {n : Nat} (M : Machine) (x : Table n) (c : Config M) : Config M :=
  match c.state with
  | .inl _ => c
  | .inr q => advance M x c q

structure ControlEq {M : Machine} (a b : Config M) : Prop where
  state : a.state = b.state
  head : a.head = b.head
  cursor : a.cursor = b.cursor

theorem ControlEq.symm {M : Machine} {a b : Config M}
    (h : ControlEq a b) : ControlEq b a :=
  ⟨h.state.symm,h.head.symm,h.cursor.symm⟩

theorem ControlEq.trans {M : Machine} {a b c : Config M}
    (h : ControlEq a b) (k : ControlEq b c) : ControlEq a c :=
  ⟨h.state.trans k.state,h.head.trans k.head,h.cursor.trans k.cursor⟩

theorem tick_agree {n : Nat} (M : Machine) (x y : Table n)
    (a b : Config M) (hc : ControlEq a b)
    (hm : a.tape a.head = b.tape b.head)
    (hi : ∀ q, a.state = Sum.inr q → inputAt x a.cursor = inputAt y b.cursor) :
    ControlEq (tick M x a) (tick M y b) ∧
      ∀ p, a.tape p = b.tape p →
        (tick M x a).tape p = (tick M y b).tape p := by
  cases hs : a.state with
  | inl v =>
    have ht : b.state = Sum.inl v := hc.state.symm.trans hs
    simp only [tick,hs,ht]
    exact ⟨hc,fun _ h => h⟩
  | inr q =>
    have ht : b.state = Sum.inr q := hc.state.symm.trans hs
    simp only [tick,hs,ht]
    unfold advance
    rw [hm,hi q hs]
    rcases hd : M.delta q (b.tape b.head) (inputAt y b.cursor) with ⟨st,w,mv,k⟩
    simp only [hd]
    constructor
    · exact ⟨rfl,by rw [hc.head],by rw [hc.cursor]⟩
    · intro p hp
      simp [hc.head,hp]

theorem tick_tape_off {n : Nat} (M : Machine) (x : Table n)
    (a : Config M) (p : Int) (h : p ≠ a.head) :
    (tick M x a).tape p = a.tape p := by
  cases hs : a.state with
  | inl v => simp [tick,hs]
  | inr q =>
    simp only [tick,hs]
    unfold advance
    rcases hd : M.delta q (a.tape a.head) (inputAt x a.cursor) with ⟨st,w,mv,k⟩
    simp [hd,h]

structure CutMatch {M : Machine} (b : Int) (z x y : Config M) : Prop where
  leftTape : ∀ p, p ≤ b → z.tape p = x.tape p
  rightTape : ∀ p, b < p → z.tape p = y.tape p
  leftControl : x.head ≤ b → ControlEq z x
  rightControl : b < x.head → ControlEq z y

-- Both actual donors occupy the same side. A crossing synchronizes
-- the next controls, not the entire work tape. The hybrid preserves
-- both work-tape restrictions and the control of the currently active
-- donor. No restrictions on the computation within either side.
theorem splice_step {n : Nat} (M : Machine) (X Y Z : Table n)
    (b : Int) (z x y : Config M)
    (sync : x.head ≤ b ↔ y.head ≤ b)
    (cross : ((x.head ≤ b ∧ b < (tick M X x).head) ∨
        (b < x.head ∧ (tick M X x).head ≤ b)) →
      ControlEq (tick M X x) (tick M Y y))
    (readL : x.head ≤ b → ∀ q, x.state = Sum.inr q → inputAt Z x.cursor = inputAt X x.cursor)
    (readR : b < x.head → ∀ q, y.state = Sum.inr q → inputAt Z y.cursor = inputAt Y y.cursor)
    (h : CutMatch b z x y) :
    CutMatch b (tick M Z z) (tick M X x) (tick M Y y) := by
  by_cases hl : x.head ≤ b
  · have hy := sync.mp hl
    have hc := h.leftControl hl
    have hm : z.tape z.head = x.tape x.head := by
      rw [hc.head]
      exact h.leftTape x.head hl
    have hi : ∀ q, z.state = Sum.inr q → inputAt Z z.cursor = inputAt X x.cursor := by
      intro q hq
      rw [hc.cursor]
      exact readL hl q (hc.state.symm.trans hq)
    obtain ⟨step,mem⟩ := tick_agree M Z X z x hc hm hi
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      exact mem p (h.leftTape p hp)
    · intro p hp
      have hz : p ≠ z.head := by
        rw [hc.head]
        omega
      have hpy : p ≠ y.head := by omega
      rw [tick_tape_off M Z z p hz,tick_tape_off M Y y p hpy]
      exact h.rightTape p hp
    · intro _
      exact step
    · intro hnew
      exact step.trans (cross (Or.inl ⟨hl,hnew⟩))
  · have hr : b < x.head := lt_of_not_ge hl
    have hy : b < y.head := lt_of_not_ge (fun hh => hl (sync.mpr hh))
    have hc := h.rightControl hr
    have hm : z.tape z.head = y.tape y.head := by
      rw [hc.head]
      exact h.rightTape y.head hy
    have hi : ∀ q, z.state = Sum.inr q → inputAt Z z.cursor = inputAt Y y.cursor := by
      intro q hq
      rw [hc.cursor]
      exact readR hr q (hc.state.symm.trans hq)
    obtain ⟨step,mem⟩ := tick_agree M Z Y z y hc hm hi
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      have hz : p ≠ z.head := by
        rw [hc.head]
        omega
      have hpx : p ≠ x.head := by omega
      rw [tick_tape_off M Z z p hz,tick_tape_off M X x p hpx]
      exact h.leftTape p hp
    · intro p hp
      exact mem p (h.rightTape p hp)
    · intro hnew
      exact step.trans (cross (Or.inr ⟨hr,hnew⟩)).symm
    · intro _
      exact step

-- Freeze halts only for trace indexing; original runFrom is preserved.
def replay {n : Nat} (M : Machine) (x : Table n) : Nat → Config M → Config M
  | 0,c => c
  | t+1,c => tick M x (replay M x t c)

def outcome {M : Machine} (c : Config M) : Option Bool :=
  match c.state with
  | .inl b => some b
  | .inr _ => none

theorem replay_succ_start {n : Nat} (M : Machine) (x : Table n)
    (t : Nat) (c : Config M) :
    replay M x (t+1) c = replay M x t (tick M x c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    change tick M x (replay M x (t+1) c) =
      tick M x (replay M x t (tick M x c))
    exact congrArg (tick M x) (ih c)

theorem runFrom_tick {n : Nat} (M : Machine) (x : Table n)
    (t : Nat) (c : Config M) :
    runFrom M x (t+1) c = runFrom M x t (tick M x c) := by
  cases hs : c.state with
  | inl b => cases t <;> simp [runFrom,tick,hs]
  | inr q => simp [runFrom,tick,hs]

theorem runFrom_replay {n : Nat} (M : Machine) (x : Table n)
    (t : Nat) (c : Config M) :
    runFrom M x t c = outcome (replay M x t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [runFrom_tick,ih,← replay_succ_start]

def traceAt {n : Nat} (M : Machine) (x : Table n) (t : Nat) : Config M :=
  replay M x t (initial M)

-- These are the explicit consequences required of matching timed
-- crossing receipts. Input agreement is a genuine consistency guard,
-- especially for cursor-stay transitions. No universal receipt collision
-- or low-to-high source family is asserted here.
theorem online_splice_accept {n : Nat} (M : Machine) (X Y Z : Table n)
    (b : Int) (T : Nat)
    (sync : ∀ t, t ≤ T →
      (traceAt M X t).head ≤ b ↔ (traceAt M Y t).head ≤ b)
    (cross : ∀ t, t < T →
      (((traceAt M X t).head ≤ b ∧ b < (traceAt M X (t+1)).head) ∨
        (b < (traceAt M X t).head ∧ (traceAt M X (t+1)).head ≤ b)) →
      ControlEq (traceAt M X (t+1)) (traceAt M Y (t+1)))
    (readL : ∀ t, t < T → (traceAt M X t).head ≤ b →
      ∀ q, (traceAt M X t).state = Sum.inr q → inputAt Z (traceAt M X t).cursor = inputAt X (traceAt M X t).cursor)
    (readR : ∀ t, t < T → b < (traceAt M X t).head →
      ∀ q, (traceAt M Y t).state = Sum.inr q → inputAt Z (traceAt M Y t).cursor = inputAt Y (traceAt M Y t).cursor)
    (hx : run M T X = some true) (hy : run M T Y = some true) :
    run M T Z = some true := by
  have inv : ∀ t, t ≤ T →
      CutMatch b (traceAt M Z t) (traceAt M X t) (traceAt M Y t) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ _ => rfl,fun _ _ => rfl,
        fun _ => ⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩
    | succ t ih =>
      intro ht
      exact splice_step M X Y Z b _ _ _ (sync t (by omega))
        (cross t (by omega)) (readL t (by omega)) (readR t (by omega))
        (ih (by omega))
  have hfin := inv T le_rfl
  rw [run,runFrom_replay] at hx hy ⊢
  change outcome (traceAt M X T) = some true at hx
  change outcome (traceAt M Y T) = some true at hy
  change outcome (traceAt M Z T) = some true
  by_cases hl : (traceAt M X T).head ≤ b
  · unfold outcome at hx ⊢
    rw [(hfin.leftControl hl).state]
    exact hx
  · unfold outcome at hy ⊢
    rw [(hfin.rightControl (lt_of_not_ge hl)).state]
    exact hy

theorem acceptsHigh_failure (mu : ℝ) (M : Machine) (c n : Nat)
    (z : Table n) (h : run M (nearClock c n) z = some true)
    (high : ¬ Low n (threshold mu n) z) : Failure mu M c n z := by
  simp [Failure,h,high]

#print axioms online_splice_accept
#print axioms acceptsHigh_failure


/-! Section29: input-midpoint configuration collision on the literal
online Machine. Equal arrival times are unnecessary: splice the
earlier prefix to the later donor's suffix. This is a space /
one-way communication lower-bound receiver, not a time lower bound. -/

theorem inputAt_agreeBelow {n : Nat} (X Z : Table n) (k p : Nat)
    (agree : ∀ i : Fin (2^n), i.val < k → Z i = X i)
    (hp : p < k) : inputAt Z p = inputAt X p := by
  by_cases h : p < 2^n
  · simp only [inputAt,dif_pos h,agree ⟨p,h⟩ hp]
  · simp [inputAt,h]

theorem inputAt_agreeAbove {n : Nat} (Y Z : Table n) (k p : Nat)
    (agree : ∀ i : Fin (2^n), k ≤ i.val → Z i = Y i)
    (hp : k ≤ p) : inputAt Z p = inputAt Y p := by
  by_cases h : p < 2^n
  · simp only [inputAt,dif_pos h,agree ⟨p,h⟩ hp]
  · simp [inputAt,h]

theorem tick_input_eq {n : Nat} (M : Machine) (X Z : Table n)
    (c : Config M) (h : inputAt Z c.cursor = inputAt X c.cursor) :
    tick M Z c = tick M X c := by
  cases hs : c.state with
  | inl v => simp [tick,hs]
  | inr q => simp [tick,hs,advance,h]

theorem tick_cursor_ge {n : Nat} (M : Machine) (X : Table n)
    (c : Config M) : c.cursor ≤ (tick M X c).cursor := by
  cases hs : c.state with
  | inl v => simp [tick,hs]
  | inr q =>
    simp only [tick,hs]
    unfold advance
    rcases hd : M.delta q (c.tape c.head) (inputAt X c.cursor) with ⟨st,w,mv,k⟩
    simp only [hd]
    split <;> omega

theorem replay_prefix_agree {n : Nat} (M : Machine) (X Z : Table n)
    (k t : Nat) (c : Config M)
    (agree : ∀ i : Fin (2^n), i.val < k → Z i = X i)
    (before : ∀ j, j < t → (replay M X j c).cursor < k) :
    replay M Z t c = replay M X t c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (fun j hj => before j (by omega))
    change tick M Z (replay M Z t c) = tick M X (replay M X t c)
    rw [he]
    exact tick_input_eq M X Z _ (inputAt_agreeBelow X Z k _ agree
      (before t (by omega)))

theorem runFrom_suffix_agree {n : Nat} (M : Machine) (Y Z : Table n)
    (k t : Nat) (c : Config M)
    (agree : ∀ i : Fin (2^n), k ≤ i.val → Z i = Y i)
    (after : k ≤ c.cursor) :
    runFrom M Z t c = runFrom M Y t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [runFrom_tick]
    rw [tick_input_eq M Y Z c (inputAt_agreeAbove Y Z k _ agree after)]
    exact ih _ (after.trans (tick_cursor_ge M Y c))

theorem runFrom_add {n : Nat} (M : Machine) (X : Table n)
    (a b : Nat) (c : Config M) :
    runFrom M X (a+b) c = runFrom M X b (replay M X a c) := by
  induction a generalizing c with
  | zero => simp [replay]
  | succ a ih =>
    rw [Nat.succ_add,runFrom_tick,ih,← replay_succ_start]

theorem runFrom_extend {n : Nat} (M : Machine) (X : Table n)
    (a b : Nat) (c : Config M) (v : Bool)
    (h : runFrom M X a c = some v) :
    runFrom M X (a+b) c = some v := by
  rw [runFrom_add]
  have ho : outcome (replay M X a c) = some v := by
    rwa [runFrom_replay] at h
  cases hs : (replay M X a c).state with
  | inl w =>
    have hw : w = v := by simpa [outcome,hs] using ho
    subst w
    cases b <;> simp [runFrom,hs]
  | inr q => simp [outcome,hs] at ho

theorem early_prefix_accept {n : Nat} (M : Machine) (X Z : Table n)
    (k T : Nat)
    (agree : ∀ i : Fin (2^n), i.val < k → Z i = X i)
    (before : ∀ j, j < T → (traceAt M X j).cursor < k)
    (hx : run M T X = some true) : run M T Z = some true := by
  have he : traceAt M Z T = traceAt M X T :=
    replay_prefix_agree M X Z k T (initial M) agree before
  rw [run,runFrom_replay] at hx ⊢
  change outcome (traceAt M Z T) = some true
  rw [he]
  exact hx

theorem midpoint_collision_accept {n : Nat} (M : Machine)
    (X Y Z : Table n) (k a b T : Nat)
    (ha : a ≤ b) (hb : b ≤ T)
    (left : ∀ i : Fin (2^n), i.val < k → Z i = X i)
    (right : ∀ i : Fin (2^n), k ≤ i.val → Z i = Y i)
    (before : ∀ j, j < a → (traceAt M X j).cursor < k)
    (after : k ≤ (traceAt M Y b).cursor)
    (collision : traceAt M X a = traceAt M Y b)
    (hy : run M T Y = some true) : run M T Z = some true := by
  have hp : traceAt M Z a = traceAt M X a :=
    replay_prefix_agree M X Z k a (initial M) left before
  have hs : runFrom M Y (T-b) (traceAt M Y b) = some true := by
    have h := runFrom_add M Y b (T-b) (initial M)
    rw [Nat.add_sub_of_le hb] at h
    exact h.symm.trans hy
  have hz : run M (a+(T-b)) Z = some true := by
    unfold run
    rw [runFrom_add]
    change runFrom M Z (T-b) (traceAt M Z a) = some true
    rw [hp,collision,runFrom_suffix_agree M Y Z k (T-b) _ right after]
    exact hs
  have hle : a+(T-b) ≤ T := by omega
  have he := runFrom_extend M Z (a+(T-b)) (T-(a+(T-b)))
    (initial M) true hz
  simpa [run,Nat.add_sub_of_le hle] using he

theorem midpoint_collision_failure {n : Nat} (mu : ℝ)
    (M : Machine) (X Y Z : Table n) (c k a b : Nat)
    (ha : a ≤ b) (hb : b ≤ nearClock c n)
    (left : ∀ i : Fin (2^n), i.val < k → Z i = X i)
    (right : ∀ i : Fin (2^n), k ≤ i.val → Z i = Y i)
    (before : ∀ j, j < a → (traceAt M X j).cursor < k)
    (after : k ≤ (traceAt M Y b).cursor)
    (collision : traceAt M X a = traceAt M Y b)
    (hy : run M (nearClock c n) Y = some true)
    (high : ¬ Low n (threshold mu n) Z) : Failure mu M c n Z :=
  acceptsHigh_failure mu M c n Z
    (midpoint_collision_accept M X Y Z k a b (nearClock c n)
      ha hb left right before after collision hy) high

#print axioms early_prefix_accept
#print axioms midpoint_collision_accept
#print axioms midpoint_collision_failure


/-! Section34: exact full failure polarity. Reuse the already complete
finite lowCheck and findFailureAt. A low-only miter cannot witness
every candidate: constant acceptance has no low nonacceptance. -/

theorem high_iff_allCircuitMismatch (n s : Nat) (x : Table n) :
    ¬ Low n s x ↔ ∀ c : Circuit, legalStandard n c = true →
      c.gates.length ≤ s → ∃ i : Fin (2^n), evalStandard n c i.val ≠ x i := by
  classical
  constructor
  · intro high c legal cap
    by_contra no
    push_neg at no
    exact high ⟨c,legal,cap,no⟩
  · intro mismatch low
    obtain ⟨c,legal,cap,eq⟩ := low
    obtain ⟨i,hi⟩ := mismatch c legal cap
    exact hi (eq i)

theorem failure_iff_three_arms (mu : ℝ) (M : Machine) (c n : Nat)
    (x : Table n) :
    Failure mu M c n x ↔
      (Low n (threshold mu n) x ∧ run M (nearClock c n) x ≠ some true) ∨
      run M (nearClock c n) x = none ∨
      (run M (nearClock c n) x = some true ∧ ¬ Low n (threshold mu n) x) := by
  classical
  unfold Failure
  cases h : run M (nearClock c n) x with
  | none => simp
  | some b => cases b <;> simp

theorem failure_iff_circuit_sources (mu : ℝ) (M : Machine) (c n : Nat)
    (x : Table n) :
    Failure mu M c n x ↔
      (Low n (threshold mu n) x ∧ run M (nearClock c n) x ≠ some true) ∨
      run M (nearClock c n) x = none ∨
      (run M (nearClock c n) x = some true ∧
        ∀ p : Circuit, legalStandard n p = true →
          p.gates.length ≤ threshold mu n →
          ∃ i : Fin (2^n), evalStandard n p i.val ≠ x i) := by
  rw [← high_iff_allCircuitMismatch]
  exact failure_iff_three_arms mu M c n x

-- Exact receiver for the bounded source solver's exhaustion path:
-- every blocked accepted word has an independent original circuit,
-- and an empty residual accepted source covers all other words.
-- These hypotheses require real source/replay proofs, not UNKNOWN.
theorem exhaustedBlocked_noFailure (mu : ℝ) (M : Machine) (c n : Nat)
    (blocked : Finset (Table n))
    (lowCovered : ∀ x, Low n (threshold mu n) x →
      run M (nearClock c n) x = some true)
    (noTimeout : ∀ x : Table n, run M (nearClock c n) x ≠ none)
    (blockedLow : ∀ x ∈ blocked, Low n (threshold mu n) x)
    (acceptCovered : ∀ x : Table n, run M (nearClock c n) x = some true →
      x ∈ blocked) :
    ∀ x : Table n, ¬ Failure mu M c n x := by
  intro x bad
  rcases (failure_iff_three_arms mu M c n x).1 bad with h | h | h
  · exact h.2 (lowCovered x h.1)
  · exact noTimeout x h
  · exact h.2 (blockedLow x (acceptCovered x h.1))

#print axioms high_iff_allCircuitMismatch
#print axioms failure_iff_circuit_sources
#print axioms exhaustedBlocked_noFailure


/-! Section36: exact complete-language prefix merge, on original
standard circuits. The compact predicate is exists circuit, forall
address; evaluation is the same evalStandard. No polynomial decision
procedure for this predicate is asserted. -/

def PrefixFits {n : Nat} (s k : Nat) (x : Table n) (C : Circuit) : Prop :=
  legalStandard n C = true ∧ C.gates.length ≤ s ∧
    ∀ i : Fin (2^n), i.val < k → evalStandard n C i.val = x i

def MergeFits {n : Nat} (s : Nat) (old : Circuit)
    (k : Fin (2^n)) (b : Bool) (C : Circuit) : Prop :=
  legalStandard n C = true ∧ C.gates.length ≤ s ∧
    (∀ i : Fin (2^n), i.val < k.val →
      evalStandard n C i.val = evalStandard n old i.val) ∧
    evalStandard n C k.val = b

theorem mergeFits_iff_prefixFits {n : Nat} (s : Nat)
    (x : Table n) (k : Fin (2^n)) (old C : Circuit)
    (prior : PrefixFits s k.val x old) :
    MergeFits s old k (x k) C ↔ PrefixFits s (k.val+1) x C := by
  constructor
  · rintro ⟨legal,cap,agree,newbit⟩
    refine ⟨legal,cap,?_⟩
    intro i hi
    by_cases h : i.val < k.val
    · exact (agree i h).trans (prior.2.2 i h)
    · have e : i = k := Fin.ext (by omega)
      subst i
      exact newbit
  · rintro ⟨legal,cap,agree⟩
    refine ⟨legal,cap,?_,agree k (by omega)⟩
    intro i hi
    exact (agree i (by omega)).trans (prior.2.2 i hi).symm

theorem reusePrefixCircuit {n : Nat} (s : Nat) (x : Table n)
    (k : Fin (2^n)) (old : Circuit)
    (prior : PrefixFits s k.val x old)
    (bit : evalStandard n old k.val = x k) :
    PrefixFits s (k.val+1) x old :=
  (mergeFits_iff_prefixFits s x k old old prior).1
    ⟨prior.1,prior.2.1,fun _ _ => rfl,bit⟩

theorem mergeEmptyHigh {n : Nat} (s : Nat) (x : Table n)
    (k : Fin (2^n)) (old : Circuit) (prior : PrefixFits s k.val x old)
    (empty : ¬ ∃ C, MergeFits s old k (x k) C) : ¬ Low n s x := by
  rintro ⟨C,legal,cap,eq⟩
  apply empty
  exact ⟨C,(mergeFits_iff_prefixFits s x k old C prior).2
    ⟨legal,cap,fun i _ => eq i⟩⟩

theorem prefixFull_iff_low {n : Nat} (s : Nat) (x : Table n) :
    (∃ C, PrefixFits s (2^n) x C) ↔ Low n s x := by
  constructor
  · rintro ⟨C,legal,cap,agree⟩
    exact ⟨C,legal,cap,fun i => agree i i.isLt⟩
  · rintro ⟨C,legal,cap,agree⟩
    exact ⟨C,legal,cap,fun i _ => agree i⟩

-- Finite sample acquisition may be incomplete, but any proved empty
-- sample source refutes the full prefix. Every sample must be bound
-- to the actual prefix; no arbitrary sample or budget UNKNOWN suffices.
theorem prefixSampleEmptyHigh {n : Nat} (s k : Nat) (x : Table n)
    (samples : Finset (Fin (2^n) × Bool))
    (bound : ∀ p ∈ samples, p.1.val < k ∧ p.2 = x p.1)
    (empty : ¬ ∃ C : Circuit, legalStandard n C = true ∧
      C.gates.length ≤ s ∧
      ∀ p ∈ samples, evalStandard n C p.1.val = p.2) :
    ¬ ∃ C, PrefixFits s k x C := by
  rintro ⟨C,legal,cap,agree⟩
  apply empty
  refine ⟨C,legal,cap,?_⟩
  intro p hp
  exact (agree p.1 (bound p hp).1).trans (bound p hp).2.symm

#print axioms mergeFits_iff_prefixFits
#print axioms mergeEmptyHigh
#print axioms prefixFull_iff_low
#print axioms prefixSampleEmptyHigh


/-! Section37: compose the existing exact compact merge on the WHOLE
original table. The merge callback must return a legal exact successor
or prove no such successor exists. This is the semantic implementation
of the Section36 conditional upper algorithm, not a free polynomial
oracle or a native finite-tape compilation. No new language. -/

abbrev MergeProcedure (n : Nat) :=
  Circuit → Fin (2^n) → Bool → Option Circuit

def mergeProcedureExact {n : Nat} (s : Nat)
    (merge : MergeProcedure n) : Prop :=
  ∀ old k b, match merge old k b with
  | none => ¬ ∃ C, MergeFits s old k b C
  | some C => MergeFits s old k b C

def prefixRun {n : Nat} (x : Table n) (merge : MergeProcedure n) :
    Nat → Option Circuit
  | 0 => some ⟨[],0⟩
  | k+1 => if h : k < 2^n then
      (prefixRun x merge k).bind fun old => merge old ⟨k,h⟩ (x ⟨k,h⟩)
    else none

def prefixResult {n : Nat} (s k : Nat) (x : Table n)
    (r : Option Circuit) : Prop :=
  match r with
  | none => ¬ ∃ C, PrefixFits s k x C
  | some C => PrefixFits s k x C

-- A rejected prefix is permanently empty. A successful prefix carries
-- the original exact consumer, not merely agreement on sampled bits.
theorem prefixRun_exact {n : Nat} (hn : 0 < n) (s : Nat)
    (x : Table n) (merge : MergeProcedure n)
    (exactMerge : mergeProcedureExact s merge) (k : Nat)
    (hk : k ≤ 2^n) : prefixResult s k x (prefixRun x merge k) := by
  induction k with
  | zero =>
    change PrefixFits s 0 x ⟨[],0⟩
    refine ⟨?_,by simp,?_⟩
    · simp [legalStandard,legalGates,hn]
    · intro i hi
      omega
  | succ k ih =>
    have hlt : k < 2^n := by omega
    have prev := ih (by omega)
    let i : Fin (2^n) := ⟨k,hlt⟩
    cases ep : prefixRun x merge k with
    | none =>
      have empty : ¬ ∃ C, PrefixFits s k x C := by
        simpa [ep,prefixResult] using prev
      have step : prefixRun x merge (k+1) = none := by
        simp [prefixRun,hlt,ep]
      rw [step]
      change ¬ ∃ C, PrefixFits s (k+1) x C
      rintro ⟨C,legal,cap,agree⟩
      exact empty ⟨C,legal,cap,fun j hj => agree j (by omega)⟩
    | some old =>
      have prior : PrefixFits s i.val x old := by
        simpa [ep,prefixResult,i] using prev
      have step : prefixRun x merge (k+1) = merge old i (x i) := by
        simp [prefixRun,hlt,ep,i]
      rw [step]
      have em := exactMerge old i (x i)
      cases eq : merge old i (x i) with
      | none =>
        have empty : ¬ ∃ C, MergeFits s old i (x i) C := by
          simpa [eq] using em
        change ¬ ∃ C, PrefixFits s (k+1) x C
        rintro ⟨C,hC⟩
        exact empty ⟨C,(mergeFits_iff_prefixFits s x i old C prior).2 hC⟩
      | some C =>
        have good : MergeFits s old i (x i) C := by
          simpa [eq] using em
        change PrefixFits s (k+1) x C
        exact (mergeFits_iff_prefixFits s x i old C prior).1 good

-- This is the full-language correctness conclusion, including the high
-- arm. No promise on the source truth table or on its circuit complexity.
theorem prefixRun_full_exact {n : Nat} (hn : 0 < n) (s : Nat)
    (x : Table n) (merge : MergeProcedure n)
    (exactMerge : mergeProcedureExact s merge) :
    (∃ C, prefixRun x merge (2^n) = some C) ↔ Low n s x := by
  have h := prefixRun_exact hn s x merge exactMerge (2^n) (le_refl _)
  cases e : prefixRun x merge (2^n) with
  | none =>
    have empty : ¬ ∃ C, PrefixFits s (2^n) x C := by
      simpa [e,prefixResult] using h
    have high : ¬ Low n s x := fun low =>
      empty ((prefixFull_iff_low s x).2 low)
    simp [high]
  | some C =>
    have good : PrefixFits s (2^n) x C := by
      simpa [e,prefixResult] using h
    have low := (prefixFull_iff_low s x).1 ⟨C,good⟩
    simp [low]

#print axioms prefixRun_exact
#print axioms prefixRun_full_exact


-- A literal executable instantiation on the existing finite circuit
-- inventory. This is a reference for exactness, NOT the conditional
-- polynomial implementation: both the inventory and address scan
-- can be exponentially large.
def mergeCheck {n : Nat} (s : Nat) (old : Circuit)
    (k : Fin (2^n)) (b : Bool) (C : Circuit) : Bool :=
  legalStandard n C && decide (C.gates.length ≤ s) &&
    (List.finRange (2^n)).all (fun i =>
      decide (i.val < k.val → evalStandard n C i.val = evalStandard n old i.val)) &&
    decide (evalStandard n C k.val = b)

theorem mergeCheck_exact {n : Nat} (s : Nat) (old : Circuit)
    (k : Fin (2^n)) (b : Bool) (C : Circuit) :
    mergeCheck s old k b C = true ↔ MergeFits s old k b C := by
  simp only [mergeCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,MergeFits,and_assoc]
  constructor
  · rintro ⟨legal,cap,agree,bit⟩
    exact ⟨legal,cap,fun i => agree i (by simp),bit⟩
  · rintro ⟨legal,cap,agree,bit⟩
    exact ⟨legal,cap,fun i _ => agree i,bit⟩

def exhaustiveMerge (n s : Nat) : MergeProcedure n :=
  fun old k b => (circuitInventory n s).find? (mergeCheck s old k b)

theorem exhaustiveMerge_exact (n s : Nat) :
    mergeProcedureExact s (exhaustiveMerge n s) := by
  intro old k b
  cases eq : exhaustiveMerge n s old k b with
  | none =>
    change ¬ ∃ C, MergeFits s old k b C
    rintro ⟨C,good⟩
    have mem := inventory_complete n s C good.1 good.2.1
    have pass := (mergeCheck_exact s old k b C).2 good
    unfold exhaustiveMerge at eq
    have no := List.find?_eq_none.mp eq C mem
    simp [pass] at no
  | some C =>
    change MergeFits s old k b C
    apply (mergeCheck_exact s old k b C).1
    unfold exhaustiveMerge at eq
    exact List.find?_some eq

theorem exhaustivePrefixRun_exact {n : Nat} (hn : 0 < n)
    (s : Nat) (x : Table n) :
    (∃ C, prefixRun x (exhaustiveMerge n s) (2^n) = some C) ↔ Low n s x :=
  prefixRun_full_exact hn s x (exhaustiveMerge n s) (exhaustiveMerge_exact n s)

#print axioms exhaustiveMerge_exact
#print axioms exhaustivePrefixRun_exact


/-! Section44: literal archive/replay compiler on the EXISTING MCSP
Machine. The local update is finite control on one-sided scratch.
Neither a SAT oracle nor a host-length query is a transition. -/

-- Exact arithmetic for the small-rational-exponent transfer. If a
-- literal ordinary implementation has total bound c*N*(n+s+1)^d
-- (archive, scratch movement, merge and verification ALL included),
-- choose b >= 100*d with s=floor(2^(n/b)). For n+1<=s the 100th
-- power is bounded by the original near-linear clock sandwich.
theorem calibratedWorkPower (n s d b c work : Nat)
    (hs : 1 ≤ s) (hn : n+1 ≤ s) (hb : 100*d ≤ b)
    (root : s^b ≤ 2^n)
    (hw : work ≤ c*2^n*(n+s+1)^d) :
    work^100 ≤ (c*2^d)^100 * 2^(101*n) := by
  have size : n+s+1 ≤ 2*s := by omega
  have hpow : (n+s+1)^d ≤ (2*s)^d := Nat.pow_le_pow_left size d
  let K := c*2^d
  let N := 2^n
  have hwork : work ≤ K*N*s^d := calc
    work ≤ c*2^n*(n+s+1)^d := hw
    _ ≤ c*2^n*(2*s)^d := Nat.mul_le_mul_left _ hpow
    _ = K*N*s^d := by dsimp [K,N]; rw [mul_pow]; ring
  have es : b = 100*d+(b-100*d) := by omega
  have rest : 1 ≤ s^(b-100*d) := by
    have pos : 0 < s^(b-100*d) := pow_pos (by omega) _
    omega
  have hsmall : s^(100*d) ≤ 2^n := calc
    s^(100*d) = s^(100*d)*1 := by simp
    _ ≤ s^(100*d)*s^(b-100*d) := Nat.mul_le_mul_left _ rest
    _ = s^b := by rw [← pow_add, ← es]
    _ ≤ 2^n := root
  calc
    work^100 ≤ (K*N*s^d)^100 := Nat.pow_le_pow_left hwork 100
    _ = K^100*N^100*s^(100*d) := by
      rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm d 100]
    _ ≤ K^100*N^100*N := Nat.mul_le_mul_left _ hsmall
    _ = (c*2^d)^100*2^(101*n) := by
      dsimp [K,N]
      rw [mul_assoc, ← pow_succ, ← pow_mul]
      congr 2
      omega

-- The upper comparison is a genuine integer-clock certificate, not
-- a floating approximation or a threshold-monotonicity assumption.
theorem powerBoundFitsClock (work c n T : Nat)
    (h : work^100 ≤ c^100*2^(101*n))
    (hi : c^100*2^(101*n) < (T+1)^100) : work ≤ T := by
  by_contra bad
  have w : T+1 ≤ work := by omega
  have p := Nat.pow_le_pow_left w 100
  omega

#print axioms calibratedWorkPower
#print axioms powerBoundFitsClock


namespace ArchiveCompiler

inductive ArchiveTrack where
  | blank | leftMark | zero | one | endMark
  deriving DecidableEq, Fintype

inductive Payload (a : Nat) where
  | blank | unary | data (v : Fin a)
  deriving DecidableEq, Fintype

inductive Scratch (a : Nat) where
  | leftMark | rightMark | value (v : Payload a)
  deriving DecidableEq, Fintype

structure Cell (a : Nat) where
  archive : ArchiveTrack
  live : Bool
  scratch : Scratch a
  deriving DecidableEq, Fintype

def blankCell (a : Nat) : Cell a := ⟨.blank,false,.value .blank⟩

inductive ReturnMode where
  | pass | appendUnary | initEnd
  deriving DecidableEq, Fintype

inductive Phase (q a : Nat) where
  | start | archive
  | backTo (r : ReturnMode)
  | pass (odd paired : Bool)
  | appendUnary | initEnd | seekL (init : Bool)
  | init | read
  | sub (state : Fin q) (bit : Fin 3)
  | grow (state : Fin q) (bit : Fin 3)
  | findR | shiftR | shiftOld | shiftRead
  | shiftWrite (value : Scratch a)
  | shiftBack | clearOldL | afterL
  deriving DecidableEq, Fintype

structure LocalProgram (q a : Nat) where
  init : Fin q
  update : Fin q
  -- inl true = finished successfully, inl false = exact rejection.
  -- A local routine must never move left of its scratch start.
  delta : Fin q → Payload a → Fin 3 →
    Sum Bool (Fin q) × Payload a × Move

abbrev Step (q a : Nat) :=
  Sum Bool (Phase q a) × Cell a × Move × Bool

def returnPhase {q a : Nat} : ReturnMode → Phase q a
  | .pass => .pass false false
  | .appendUnary => .appendUnary
  | .initEnd => .initEnd

def localStep {q a : Nat} (P : LocalProgram q a)
    (phase : Phase q a) (w : Cell a) (input : Fin 3) : Step q a :=
  let next (p : Phase q a) (d : Move := .stay) : Step q a :=
    (Sum.inr p,w,d,false)
  let set (v : Scratch a) (p : Phase q a) (d : Move := .stay) : Step q a :=
    (Sum.inr p,{ w with scratch := v },d,false)
  let halt (b : Bool) : Step q a := (Sum.inl b,w,.stay,false)
  match phase with
  | .start => (Sum.inr .archive,⟨.leftMark,false,.leftMark⟩,.right,false)
  | .archive =>
    if input.val = 2 then
      (Sum.inr (.backTo .pass),⟨.endMark,false,.value .blank⟩,.left,false)
    else
      (Sum.inr .archive,
       ⟨if input.val = 0 then .zero else .one,true,.value .blank⟩,.right,true)
  | .backTo r =>
    if w.archive = .leftMark then next (returnPhase r) .right
    else next phase .left
  | .pass odd paired =>
    if w.archive = .endMark then
      if odd && !paired then next (.backTo .initEnd) .left
      else if odd || !paired then halt false
      else next (.backTo .appendUnary) .left
    else if !w.live then next phase .right
    else (Sum.inr (.pass (!odd) (paired || odd)),{w with live := odd},.right,false)
  | .appendUnary =>
    match w.scratch with
    | .value .unary => next phase .right
    | .value .blank => set (.value .unary) (.backTo .pass) .left
    | _ => halt false
  | .initEnd =>
    match w.scratch with
    | .value .unary => next phase .right
    | .value .blank => set .rightMark (.seekL true) .left
    | _ => halt false
  | .seekL init =>
    if w.scratch = .leftMark then next (if init then .init else .read) .right
    else next phase .left
  | .init => next (.sub P.init 2)
  | .read =>
    match w.archive with
    | .endMark => halt true
    | .zero => next (.sub P.update 0)
    | .one => next (.sub P.update 1)
    | _ => halt false
  | .sub state bit =>
    match w.scratch with
    | .leftMark => halt false
    | .rightMark => set (.value .blank) (.grow state bit) .right
    | .value s =>
      let (u,z,d) := P.delta state s bit
      match u with
      | Sum.inl false => (Sum.inl false,{w with scratch := .value z},d,false)
      | Sum.inl true => set (.value z)
          (if bit.val = 2 then .seekL false else .findR) d
      | Sum.inr t => set (.value z) (.sub t bit) d
  | .grow state bit => set .rightMark (.sub state bit) .left
  | .findR => if w.scratch = .rightMark then next .shiftR .right
              else next phase .right
  | .shiftR => set .rightMark .shiftOld .left
  | .shiftOld => next .shiftRead .left
  | .shiftRead => next (.shiftWrite w.scratch) .right
  | .shiftWrite v => set v (if v = .leftMark then .clearOldL else .shiftBack) .left
  | .shiftBack => next .shiftRead .left
  | .clearOldL => set (.value .blank) .afterL .right
  | .afterL => next .read .right

-- Use finite enumeration only to assign numeric control symbols. Two
-- spare alphabet slots and one spare state are harmless and fail closed.
-- Anchor the actual initial state at 0 and actual blank symbol at 2.
noncomputable def rawEncode {X : Type} [Fintype X] (e : Nat)
    (x : X) : Fin (Fintype.card X + e) :=
  ⟨(Fintype.equivFin X x).val,by have h := (Fintype.equivFin X x).isLt; omega⟩

noncomputable def rawDecode {X : Type} [Fintype X] (e : Nat)
    (i : Fin (Fintype.card X + e)) : Option X :=
  if h : i.val < Fintype.card X then some ((Fintype.equivFin X).symm ⟨i.val,h⟩)
  else none

theorem rawRoundTrip {X : Type} [Fintype X] (e : Nat) (x : X) :
    rawDecode e (rawEncode e x) = some x := by
  classical
  simp [rawDecode,rawEncode,(Fintype.equivFin X x).isLt]

noncomputable def anchorEncode {X : Type} [Fintype X] (e : Nat)
    (anchor : X) (i : Fin (Fintype.card X+e)) (x : X) :=
  Equiv.swap (rawEncode e anchor) i (rawEncode e x)

noncomputable def anchorDecode {X : Type} [Fintype X] (e : Nat)
    (anchor : X) (i j : Fin (Fintype.card X+e)) : Option X :=
  rawDecode e ((Equiv.swap (rawEncode e anchor) i).symm j)

theorem anchorRoundTrip {X : Type} [Fintype X] (e : Nat)
    (anchor x : X) (i : Fin (Fintype.card X+e)) :
    anchorDecode e anchor i (anchorEncode e anchor i x) = some x := by
  simp [anchorDecode,anchorEncode,rawRoundTrip]

noncomputable def stateCode {q a : Nat} (p : Phase q a) :=
  anchorEncode 1 (.start : Phase q a) 0 p

noncomputable def cellCode {a : Nat} (w : Cell a) :
    Fin (Fintype.card (Cell a)+3) :=
  anchorEncode 3 (blankCell a) ⟨2,by omega⟩ w

noncomputable def encodeStep {q a : Nat} (r : Step q a) :
    Sum Bool (Fin (Fintype.card (Phase q a)+1)) ×
    Fin (Fintype.card (Cell a)+3) × Move × Bool :=
  (r.1.map id stateCode,cellCode r.2.1,r.2.2.1,r.2.2.2)

noncomputable def compile {q a : Nat} (P : LocalProgram q a) : Machine where
  extraStates := Fintype.card (Phase q a)
  extraSymbols := Fintype.card (Cell a)
  delta s w b :=
    match anchorDecode 1 (.start : Phase q a) 0 s,
      anchorDecode 3 (blankCell a) ⟨2,by omega⟩ w with
    | some p, some c => encodeStep (localStep P p c b)
    | _, _ => (Sum.inl false,w,.stay,false)

theorem compiledLocalExact {q a : Nat} (P : LocalProgram q a)
    (p : Phase q a) (w : Cell a) (b : Fin 3) :
    (compile P).delta (stateCode p) (cellCode w) b =
      encodeStep (localStep P p w b) := by
  simp [compile,stateCode,cellCode,anchorRoundTrip]

-- Numeric anchoring of the actual model's initial control and blank.
theorem initialCode {q a : Nat} : stateCode (.start : Phase q a) = 0 := by
  simp [stateCode,anchorEncode]
theorem blankCode {a : Nat} : cellCode (blankCell a) = ⟨2,by omega⟩ := by
  simp [cellCode,anchorEncode]

#print axioms rawRoundTrip
#print axioms compiledLocalExact
#print axioms initialCode
#print axioms blankCode


-- §47: transport the entire actual run, not just the local table.
structure SymbolicConfig (q a : Nat) where
  state : Sum Bool (Phase q a)
  head : Int
  cursor : Nat
  tape : Int → Cell a

def symbolicInitial (q a : Nat) : SymbolicConfig q a :=
  ⟨.inr .start,0,0,fun _ => blankCell a⟩

noncomputable def encodeConfig {q a : Nat} (P : LocalProgram q a)
    (c : SymbolicConfig q a) : Config (compile P) :=
  ⟨c.state.map id stateCode,c.head,c.cursor,fun i => cellCode (c.tape i)⟩

def symbolicAdvance {q a n : Nat} (P : LocalProgram q a) (x : Table n)
    (c : SymbolicConfig q a) (p : Phase q a) : SymbolicConfig q a :=
  let (state,write,move,consume) := localStep P p (c.tape c.head) (inputAt x c.cursor)
  let head := match move with
    | .left => c.head - 1
    | .stay => c.head
    | .right => c.head + 1
  ⟨state,head,
    if consume && decide (c.cursor < 2^n) then c.cursor+1 else c.cursor,
    fun i => if i = c.head then write else c.tape i⟩

theorem encodeInitial {q a : Nat} (P : LocalProgram q a) :
    encodeConfig P (symbolicInitial q a) = initial (compile P) := by
  simp [encodeConfig,symbolicInitial,initial,initialCode,blankCode]

theorem encodeAdvance {q a n : Nat} (P : LocalProgram q a) (x : Table n)
    (c : SymbolicConfig q a) (p : Phase q a) :
    encodeConfig P (symbolicAdvance P x c p) =
      advance (compile P) x (encodeConfig P c) (stateCode p) := by
  unfold symbolicAdvance advance encodeConfig
  simp only [compiledLocalExact]
  obtain ⟨state,write,move,consume⟩ := localStep P p (c.tape c.head) (inputAt x c.cursor)
  cases move <;> simp [encodeStep,encodeConfig]
  all_goals
    congr 1
    funext i
    split <;> rfl

def symbolicRunFrom {q a n : Nat} (P : LocalProgram q a) (x : Table n) :
    Nat → SymbolicConfig q a → Option Bool
  | 0,c => match c.state with
    | .inl b => some b
    | .inr _ => none
  | t+1,c => match c.state with
    | .inl b => some b
    | .inr p => symbolicRunFrom P x t (symbolicAdvance P x c p)

theorem encodeRunFrom {q a n : Nat} (P : LocalProgram q a) (x : Table n)
    (t : Nat) (c : SymbolicConfig q a) :
    runFrom (compile P) x t (encodeConfig P c) = symbolicRunFrom P x t c := by
  induction t generalizing c with
  | zero =>
    cases h : c.state <;> simp [runFrom,symbolicRunFrom,encodeConfig,h]
  | succ t ih =>
    cases h : c.state with
    | inl b => simp [runFrom,symbolicRunFrom,encodeConfig,h]
    | inr p =>
      have henc : (encodeConfig P c).state = .inr (stateCode p) := by
        simp [encodeConfig,h]
      simp only [runFrom,symbolicRunFrom,h,henc]
      rw [← encodeAdvance]
      exact ih _

theorem encodeRun {q a n : Nat} (P : LocalProgram q a) (x : Table n)
    (t : Nat) :
    run (compile P) t x = symbolicRunFrom P x t (symbolicInitial q a) := by
  unfold run
  rw [← encodeInitial]
  exact encodeRunFrom P x t _

#print axioms encodeAdvance
#print axioms encodeRun




-- §48: exact live-mark halving arithmetic, with the actual phase
-- transition checked at each nonterminal archived cell.
def markCount : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + markCount bs

def halveMarks : Nat → List Bool → List Bool
  | _,[] => []
  | k,b::bs =>
      (b && decide (k % 2 = 1)) ::
        halveMarks (k + (if b then 1 else 0)) bs

theorem halveMarks_length (k : Nat) (bs : List Bool) :
    (halveMarks k bs).length = bs.length := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih => simp [halveMarks,ih]

theorem halveMarks_count (k : Nat) (bs : List Bool) :
    markCount (halveMarks k bs) + k/2 = (k+markCount bs)/2 := by
  induction bs generalizing k with
  | nil => simp [halveMarks,markCount]
  | cons b bs ih =>
    cases b
    · simpa [halveMarks,markCount] using ih k
    · have h := ih (k+1)
      simp only [halveMarks,markCount,Bool.true_and,ite_true]
      by_cases odd : k%2=1
      · simp [odd]; omega
      · simp [odd]; omega

def passState (q a k : Nat) : Phase q a :=
  .pass (decide (k%2=1)) (decide (2≤k))

theorem livePassStep {q a : Nat} (P : LocalProgram q a) (k : Nat)
    (w : Cell a) (input : Fin 3) (h : w.archive ≠ .endMark) :
    localStep P (passState q a k) w input =
      (Sum.inr (passState q a (k+(if w.live then 1 else 0))),
        {w with live := w.live && decide (k%2=1)},.right,false) := by
  cases hl : w.live
  · simp [localStep,passState,h,hl]
  · have parity : decide ((k+1)%2=1) = !(decide (k%2=1)) := by
      by_cases e : k%2=1 <;> simp [e] <;> omega
    have paired : decide (2≤k+1) = (decide (2≤k) || decide (k%2=1)) := by
      by_cases h2 : 2≤k <;> by_cases e : k%2=1 <;> simp [h2,e] <;> omega
    simp [localStep,passState,h,hl,parity,paired]

theorem endPassSingleton {q a : Nat} (P : LocalProgram q a)
    (w : Cell a) (input : Fin 3) (h : w.archive = .endMark) :
    localStep P (passState q a 1) w input =
      (Sum.inr (.backTo .initEnd),w,.left,false) := by
  simp [localStep,passState,h]

theorem endPassEven {q a : Nat} (P : LocalProgram q a) (k : Nat)
    (w : Cell a) (input : Fin 3) (h : w.archive = .endMark)
    (positive : 2≤k) (even : k%2=0) :
    localStep P (passState q a k) w input =
      (Sum.inr (.backTo .appendUnary),w,.left,false) := by
  have ne : k%2≠1 := by omega
  simp [localStep,passState,h,ne,positive]

def repeatHalve : Nat → List Bool → List Bool
  | 0,bs => bs
  | n+1,bs => repeatHalve n (halveMarks 0 bs)

theorem repeatHalve_power (n : Nat) (bs : List Bool)
    (h : markCount bs=2^n) :
    markCount (repeatHalve n bs)=1 := by
  induction n generalizing bs with
  | zero => simpa [repeatHalve] using h
  | succ n ih =>
    apply ih
    have e := halveMarks_count 0 bs
    simp only [Nat.zero_div,Nat.add_zero,Nat.zero_add] at e
    rw [e,h,pow_succ]
    omega

-- Exact clocks of the actual phase layout, with j starting at one.
def evenPassClock (N j : Nat) : Nat := 2*N+2+2*j
def finalPassClock (N n : Nat) : Nat := 2*N+2*n+4
def prefixClock (N : Nat) : Nat → Nat
  | 0 => 2*N+3
  | n+1 => prefixClock N n + evenPassClock N (n+1)

theorem prefixClock_closed (N n : Nat) :
    prefixClock N n = 2*N+3+n*(2*N+2)+n*(n+1) := by
  induction n with
  | zero => simp [prefixClock]
  | succ n ih => rw [prefixClock,ih]; unfold evenPassClock; ring

theorem archiveInitClock_closed (N n : Nat) :
    prefixClock N n+finalPassClock N n =
      (2*n+4)*N+n*n+5*n+7 := by
  rw [prefixClock_closed]
  unfold finalPassClock
  ring

-- The list invariant and pointwise local transition are now explicit.
-- The full tape traversal/marker/shift run induction remains to be
-- welded to encodeRun; the clock formula alone is not such a receipt.
#print axioms halveMarks_count
#print axioms livePassStep
#print axioms repeatHalve_power
#print axioms archiveInitClock_closed



-- §49: replay actual local pass transitions across the archived
-- segment. The list is the consecutive cells seen by a rightward
-- pass; each accepted step moves right and consumes no input.
def markCells {a : Nat} (k : Nat) : List (Cell a) → List (Cell a)
  | [] => []
  | w::ws =>
      {w with live := w.live && decide (k%2=1)} ::
        markCells (k+(if w.live then 1 else 0)) ws

def replayPassCells {q a : Nat} (P : LocalProgram q a) (input : Fin 3) :
    Phase q a → List (Cell a) → Option (Phase q a × List (Cell a))
  | p,[] => some (p,[])
  | p,w::ws =>
      match localStep P p w input with
      | (Sum.inr z,b,.right,false) =>
        (replayPassCells P input z ws).map (fun (t,bs) => (t,b::bs))
      | _ => none

theorem replayPassCells_exact {q a : Nat} (P : LocalProgram q a)
    (input : Fin 3) (k : Nat) (ws : List (Cell a))
    (interior : ∀ w ∈ ws, w.archive ≠ .endMark) :
    replayPassCells P input (passState q a k) ws =
      some (passState q a (k+markCount (ws.map Cell.live)),markCells k ws) := by
  induction ws generalizing k with
  | nil => simp [replayPassCells,markCells,markCount]
  | cons w ws ih =>
    have hw := interior w (by simp)
    have rest : ∀ v ∈ ws, v.archive ≠ .endMark :=
      fun v hv => interior v (List.mem_cons_of_mem _ hv)
    simp only [replayPassCells,livePassStep P k w input hw]
    rw [ih _ rest]
    simp [markCells,markCount,Nat.add_assoc]

theorem markCells_archive {a : Nat} (k : Nat) (ws : List (Cell a)) :
    (markCells k ws).map Cell.archive = ws.map Cell.archive := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => simp [markCells,ih]

theorem markCells_scratch {a : Nat} (k : Nat) (ws : List (Cell a)) :
    (markCells k ws).map Cell.scratch = ws.map Cell.scratch := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => simp [markCells,ih]

theorem markCells_live {a : Nat} (k : Nat) (ws : List (Cell a)) :
    (markCells k ws).map Cell.live = halveMarks k (ws.map Cell.live) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => simp [markCells,halveMarks,ih]

#print axioms replayPassCells_exact
#print axioms markCells_archive
#print axioms markCells_live

-- Full numeric configuration run still requires linking consecutive
-- list cells to head positions and actual tape writes, then end-marker
-- and return transitions. This is not yet the complete phase receipt.


/-! §50: the actual pass over consecutive physical tape cells. The
independent expected writer below is compared with symbolicAdvance,
not with a second list-only simulator. The numeric compiler follows
by the already-established encodeRunFrom. -/
def ReadsSegment {a : Nat} (t : Int → Cell a) : Int → List (Cell a) → Prop
  | _,[] => True
  | h,w::ws => t h=w ∧ ReadsSegment t (h+1) ws

theorem readsSegment_update_before {a : Nat} (t : Int → Cell a)
    (ws : List (Cell a)) (h z : Int) (v : Cell a) (lt : z<h)
    (reads : ReadsSegment t h ws) :
    ReadsSegment (fun i => if i=z then v else t i) h ws := by
  induction ws generalizing h with
  | nil => trivial
  | cons w ws ih =>
      change t h=w ∧ ReadsSegment t (h+1) ws at reads
      change (if h=z then v else t h)=w ∧
        ReadsSegment (fun i => if i=z then v else t i) (h+1) ws
      constructor
      · have ne : h≠z := by omega
        simp [ne,reads.1]
      · apply ih
        · omega
        · exact reads.2

def passWrite {q a : Nat} (k : Nat) (w : Cell a)
    (c : SymbolicConfig q a) : SymbolicConfig q a :=
  ⟨.inr (passState q a (k+(if w.live then 1 else 0))),
    c.head+1,c.cursor,
    fun i => if i=c.head then {w with live := w.live && decide (k%2=1)}
      else c.tape i⟩

theorem passAdvance_exact {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k : Nat) (w : Cell a)
    (reads : c.tape c.head=w) (interior : w.archive≠.endMark) :
    symbolicAdvance P x c (passState q a k) = passWrite k w c := by
  unfold symbolicAdvance
  rw [reads,livePassStep P k w (inputAt x c.cursor) interior]
  simp [passWrite]

def passSegmentEnd {q a : Nat} :
    Nat → List (Cell a) → SymbolicConfig q a → SymbolicConfig q a
  | _,[],c => c
  | k,w::ws,c =>
      passSegmentEnd (k+(if w.live then 1 else 0)) ws (passWrite k w c)

theorem passWrite_readsTail {q a : Nat} (k : Nat) (w : Cell a)
    (ws : List (Cell a)) (c : SymbolicConfig q a)
    (reads : ReadsSegment c.tape c.head (w::ws)) :
    ReadsSegment (passWrite k w c).tape (passWrite k w c).head ws := by
  change c.tape c.head=w ∧ ReadsSegment c.tape (c.head+1) ws at reads
  exact readsSegment_update_before c.tape ws (c.head+1) c.head
    {w with live := w.live && decide (k%2=1)} (by omega) reads.2

theorem symbolicPassSegmentRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k : Nat)
    (ws : List (Cell a)) (fuel : Nat)
    (state : c.state=.inr (passState q a k))
    (reads : ReadsSegment c.tape c.head ws)
    (interior : ∀ w ∈ ws, w.archive≠.endMark) :
    symbolicRunFrom P x (ws.length+fuel) c =
      symbolicRunFrom P x fuel (passSegmentEnd k ws c) := by
  induction ws generalizing c k with
  | nil => simp [passSegmentEnd]
  | cons w ws ih =>
      have hw := interior w (by simp)
      have rest : ∀ v ∈ ws, v.archive≠.endMark :=
        fun v hv => interior v (List.mem_cons_of_mem _ hv)
      have rd : c.tape c.head=w := reads.1
      have step := passAdvance_exact P x c k w rd hw
      have rdTail := passWrite_readsTail k w ws c reads
      simp only [List.length_cons,Nat.succ_add,symbolicRunFrom,state,
        step,passSegmentEnd]
      apply ih
      · rfl
      · exact rdTail
      · exact rest

theorem passSegment_geometry {q a : Nat} (c : SymbolicConfig q a)
    (k : Nat) (ws : List (Cell a))
    (state : c.state=.inr (passState q a k)) :
    (passSegmentEnd k ws c).state =
      .inr (passState q a (k+markCount (ws.map Cell.live))) ∧
    (passSegmentEnd k ws c).head = c.head+(ws.length : Int) ∧
    (passSegmentEnd k ws c).cursor=c.cursor := by
  induction ws generalizing c k with
  | nil => simp [passSegmentEnd,markCount,state]
  | cons w ws ih =>
      have h := ih (passWrite k w c) (k+(if w.live then 1 else 0)) rfl
      obtain ⟨hs,hh,hc⟩ := h
      simp only [passSegmentEnd]
      constructor
      · simpa [markCount,Nat.add_assoc] using hs
      · constructor
        · rw [hh]
          simp [passWrite]
          omega
        · simpa [passWrite] using hc

theorem passSegmentOutside {q a : Nat} (c : SymbolicConfig q a)
    (k : Nat) (ws : List (Cell a)) (i : Int)
    (outside : i<c.head ∨ c.head+(ws.length : Int)≤i) :
    (passSegmentEnd k ws c).tape i=c.tape i := by
  induction ws generalizing c k with
  | nil => rfl
  | cons w ws ih =>
      have hne : i≠c.head := by
        simp only [List.length_cons,Nat.cast_succ] at outside
        omega
      have rest : i<(passWrite k w c).head ∨
          (passWrite k w c).head+(ws.length : Int)≤i := by
        simp only [passWrite,List.length_cons,Nat.cast_succ] at outside ⊢
        omega
      simp only [passSegmentEnd]
      rw [ih (passWrite k w c) (k+(if w.live then 1 else 0)) rest]
      simp [passWrite,hne]

theorem passSegmentMarked {q a : Nat} (c : SymbolicConfig q a)
    (k : Nat) (ws : List (Cell a))
    (reads : ReadsSegment c.tape c.head ws) :
    ReadsSegment (passSegmentEnd k ws c).tape c.head (markCells k ws) := by
  induction ws generalizing c k with
  | nil => trivial
  | cons w ws ih =>
      have rdTail := passWrite_readsTail k w ws c reads
      have first := passSegmentOutside (passWrite k w c)
        (k+(if w.live then 1 else 0)) ws c.head (Or.inl (by simp [passWrite]))
      simp only [passSegmentEnd,markCells,ReadsSegment]
      constructor
      · rw [first]
        simp [passWrite]
      · exact ih (passWrite k w c) (k+(if w.live then 1 else 0)) rdTail

theorem numericPassSegmentRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k : Nat)
    (ws : List (Cell a)) (fuel : Nat)
    (state : c.state=.inr (passState q a k))
    (reads : ReadsSegment c.tape c.head ws)
    (interior : ∀ w ∈ ws, w.archive≠.endMark) :
    runFrom (compile P) x (ws.length+fuel) (encodeConfig P c) =
      runFrom (compile P) x fuel (encodeConfig P (passSegmentEnd k ws c)) := by
  simp only [encodeRunFrom]
  exact symbolicPassSegmentRun P x c k ws fuel state reads interior

#print axioms passAdvance_exact
#print axioms symbolicPassSegmentRun
#print axioms passSegment_geometry
#print axioms passSegmentOutside
#print axioms passSegmentMarked
#print axioms numericPassSegmentRun

-- Return across the actual unchanged archive tape. Both the head
-- location and fixed cursor are represented in the original config.
def returnShift {q a : Nat} (c : SymbolicConfig q a) (k : Nat) :
    SymbolicConfig q a := {c with head := c.head-(k : Int)}

theorem returnAdvance_exact {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (r : ReturnMode)
    (state : c.state=.inr (.backTo r))
    (interior : (c.tape c.head).archive≠.leftMark) :
    symbolicAdvance P x c (.backTo r) = returnShift c 1 := by
  have same : (fun i : Int => if i=c.head then c.tape c.head else c.tape i)=c.tape := by
    funext i
    by_cases h : i=c.head <;> simp [h]
  simp [symbolicAdvance,localStep,interior,returnShift,state,same]

theorem returnShift_add {q a : Nat} (c : SymbolicConfig q a) (k l : Nat) :
    returnShift (returnShift c k) l=returnShift c (k+l) := by
  cases c
  simp [returnShift]
  omega

theorem symbolicReturnSegmentRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (r : ReturnMode) (k fuel : Nat)
    (state : c.state=.inr (.backTo r))
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head-(j : Int))).archive≠.leftMark) :
    symbolicRunFrom P x (k+fuel) c =
      symbolicRunFrom P x fuel (returnShift c k) := by
  induction k generalizing c with
  | zero =>
      have h : returnShift c 0=c := by cases c <;> simp [returnShift]
      simp [h]
  | succ k ih =>
      have h0 : (c.tape c.head).archive≠.leftMark := by
        simpa using interior 0 (by omega)
      have rest : ∀ j : Nat, j<k →
          ((returnShift c 1).tape ((returnShift c 1).head-(j : Int))).archive≠.leftMark := by
        intro j hj
        have h := interior (j+1) (by omega)
        have e : c.head-1-(j : Int)=c.head-((j+1 : Nat) : Int) := by omega
        simpa [returnShift,e] using h
      simp only [Nat.succ_add,symbolicRunFrom,state,
        returnAdvance_exact P x c r state h0]
      rw [ih (returnShift c 1) state rest,returnShift_add]
      congr 2 <;> omega

#print axioms returnAdvance_exact
#print axioms symbolicReturnSegmentRun


/-! §51: actual marker transitions and composition with the physical
return segment. Neither a marker transition nor a scratch scan charges
fresh archive input. The subsequent unary and relocation phases remain
separate from this complete marker-to-marker return. -/
def markerMove {q a : Nat} (c : SymbolicConfig q a) (p : Phase q a)
    (d : Int) : SymbolicConfig q a :=
  {c with state := .inr p, head := c.head+d}

theorem unchangedWrite {a : Nat} (t : Int → Cell a) (h : Int) :
    (fun i => if i=h then t h else t i)=t := by
  funext i
  by_cases e : i=h <;> simp [e]

theorem singletonMarkerAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a)
    (marker : (c.tape c.head).archive=.endMark) :
    symbolicAdvance P x c (passState q a 1) =
      markerMove c (.backTo .initEnd) (-1) := by
  unfold symbolicAdvance
  rw [endPassSingleton P _ _ marker]
  simp [markerMove,unchangedWrite,sub_eq_add_neg]

theorem evenMarkerAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k : Nat)
    (marker : (c.tape c.head).archive=.endMark)
    (positive : 2≤k) (even : k%2=0) :
    symbolicAdvance P x c (passState q a k) =
      markerMove c (.backTo .appendUnary) (-1) := by
  unfold symbolicAdvance
  rw [endPassEven P k _ _ marker positive even]
  simp [markerMove,unchangedWrite,sub_eq_add_neg]

theorem leftMarkerAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (r : ReturnMode)
    (marker : (c.tape c.head).archive=.leftMark) :
    symbolicAdvance P x c (.backTo r) =
      markerMove c (returnPhase r) 1 := by
  simp [symbolicAdvance,localStep,marker,markerMove,unchangedWrite]

-- Actual return through k interior cells AND the left marker. The
-- endpoint is the first archive/scratch cell, not the marker itself.
theorem symbolicReturnThroughMarker {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (r : ReturnMode) (k fuel : Nat)
    (state : c.state=.inr (.backTo r))
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head-(j : Int))).archive≠.leftMark)
    (marker : (c.tape (c.head-(k : Int))).archive=.leftMark) :
    symbolicRunFrom P x (k+1+fuel) c =
      symbolicRunFrom P x fuel
        (markerMove (returnShift c k) (returnPhase r) 1) := by
  rw [show k+1+fuel=k+(fuel+1) by omega,
    symbolicReturnSegmentRun P x c r k (fuel+1) state interior]
  have hstate : (returnShift c k).state=.inr (.backTo r) := state
  have hm : ((returnShift c k).tape (returnShift c k).head).archive=.leftMark := marker
  simp only [symbolicRunFrom,hstate,leftMarkerAdvance P x (returnShift c k) r hm]

theorem numericReturnThroughMarker {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (r : ReturnMode) (k fuel : Nat)
    (state : c.state=.inr (.backTo r))
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head-(j : Int))).archive≠.leftMark)
    (marker : (c.tape (c.head-(k : Int))).archive=.leftMark) :
    runFrom (compile P) x (k+1+fuel) (encodeConfig P c) =
      runFrom (compile P) x fuel
        (encodeConfig P (markerMove (returnShift c k) (returnPhase r) 1)) := by
  simp only [encodeRunFrom]
  exact symbolicReturnThroughMarker P x c r k fuel state interior marker

-- The two actual scratch readers share the same physical rightward
-- scan over unary cells. No writes or cursor changes along the scan.
theorem unaryAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (p : Phase q a)
    (phase : p=.appendUnary ∨ p=.initEnd)
    (unary : (c.tape c.head).scratch=.value .unary) :
    symbolicAdvance P x c p = markerMove c p 1 := by
  rcases phase with rfl|rfl <;>
    simp [symbolicAdvance,localStep,unary,markerMove,unchangedWrite]

theorem markerMove_samePhase_add {q a : Nat} (c : SymbolicConfig q a)
    (p : Phase q a) (k l : Int) :
    markerMove (markerMove c p k) p l=markerMove c p (k+l) := by
  cases c
  simp [markerMove,add_assoc]

theorem symbolicUnaryScan {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (p : Phase q a) (k fuel : Nat)
    (phase : p=.appendUnary ∨ p=.initEnd)
    (state : c.state=.inr p)
    (unary : ∀ j : Nat, j<k →
      (c.tape (c.head+(j : Int))).scratch=.value .unary) :
    symbolicRunFrom P x (k+fuel) c =
      symbolicRunFrom P x fuel (markerMove c p (k : Int)) := by
  induction k generalizing c with
  | zero =>
      have e : markerMove c p 0=c := by cases c; simp_all [markerMove]
      simp [e]
  | succ k ih =>
      have h0 : (c.tape c.head).scratch=.value .unary := by
        simpa using unary 0 (by omega)
      have rest : ∀ j : Nat, j<k →
          ((markerMove c p 1).tape ((markerMove c p 1).head+(j : Int))).scratch=.value .unary := by
        intro j hj
        have h := unary (j+1) (by omega)
        have e : c.head+1+(j : Int)=c.head+((j+1 : Nat) : Int) := by omega
        simpa [markerMove,e] using h
      simp only [Nat.succ_add,symbolicRunFrom,state,unaryAdvance P x c p phase h0]
      rw [ih (markerMove c p 1) rfl rest,markerMove_samePhase_add]
      congr 2 <;> omega

def scratchTurn {q a : Nat} (c : SymbolicConfig q a) (p : Phase q a)
    (s : Scratch a) : SymbolicConfig q a :=
  ⟨.inr p,c.head-1,c.cursor,
    fun i => if i=c.head then {c.tape i with scratch := s} else c.tape i⟩

theorem appendUnaryBlankAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a)
    (blank : (c.tape c.head).scratch=.value .blank) :
    symbolicAdvance P x c .appendUnary =
      scratchTurn c (.backTo .pass) (.value .unary) := by
  simp [symbolicAdvance,localStep,blank,scratchTurn]
  congr 1
  funext i
  by_cases e : i=c.head <;> simp [e]

theorem initEndBlankAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a)
    (blank : (c.tape c.head).scratch=.value .blank) :
    symbolicAdvance P x c .initEnd =
      scratchTurn c (.seekL true) .rightMark := by
  simp [symbolicAdvance,localStep,blank,scratchTurn]
  congr 1
  funext i
  by_cases e : i=c.head <;> simp [e]

#print axioms singletonMarkerAdvance
#print axioms evenMarkerAdvance
#print axioms numericReturnThroughMarker
#print axioms symbolicUnaryScan
#print axioms appendUnaryBlankAdvance
#print axioms initEndBlankAdvance



/-! §51 composition: actual unary scan followed by its terminating
write/turn, with exact continuation clock and unchanged cursor. -/
theorem symbolicAppendUnaryRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .appendUnary)
    (unary : ∀ j : Nat, j<k →
      (c.tape (c.head+(j : Int))).scratch=.value .unary)
    (blank : (c.tape (c.head+(k : Int))).scratch=.value .blank) :
    symbolicRunFrom P x (k+1+fuel) c =
      symbolicRunFrom P x fuel
        (scratchTurn (markerMove c .appendUnary (k : Int))
          (.backTo .pass) (.value .unary)) := by
  rw [show k+1+fuel=k+(fuel+1) by omega,
    symbolicUnaryScan P x c .appendUnary k (fuel+1) (Or.inl rfl) state unary]
  have h : ((markerMove c .appendUnary (k : Int)).tape
      (markerMove c .appendUnary (k : Int)).head).scratch=.value .blank := blank
  simp only [symbolicRunFrom,markerMove,
    appendUnaryBlankAdvance P x (markerMove c .appendUnary (k : Int)) h]

theorem symbolicInitEndRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .initEnd)
    (unary : ∀ j : Nat, j<k →
      (c.tape (c.head+(j : Int))).scratch=.value .unary)
    (blank : (c.tape (c.head+(k : Int))).scratch=.value .blank) :
    symbolicRunFrom P x (k+1+fuel) c =
      symbolicRunFrom P x fuel
        (scratchTurn (markerMove c .initEnd (k : Int))
          (.seekL true) .rightMark) := by
  rw [show k+1+fuel=k+(fuel+1) by omega,
    symbolicUnaryScan P x c .initEnd k (fuel+1) (Or.inr rfl) state unary]
  have h : ((markerMove c .initEnd (k : Int)).tape
      (markerMove c .initEnd (k : Int)).head).scratch=.value .blank := blank
  simp only [symbolicRunFrom,markerMove,
    initEndBlankAdvance P x (markerMove c .initEnd (k : Int)) h]

-- Physical archive is invariant at EVERY address, including both
-- markers, not merely in the transformed list at the end of a pass.
theorem passSegmentArchiveAt {q a : Nat} (c : SymbolicConfig q a)
    (k : Nat) (ws : List (Cell a)) (i : Int)
    (reads : ReadsSegment c.tape c.head ws) :
    ((passSegmentEnd k ws c).tape i).archive=(c.tape i).archive := by
  induction ws generalizing c k with
  | nil => rfl
  | cons w ws ih =>
      have rdTail := passWrite_readsTail k w ws c reads
      simp only [passSegmentEnd]
      rw [ih (passWrite k w c) (k+(if w.live then 1 else 0)) rdTail]
      have readHead : c.tape c.head=w := reads.1
      by_cases e : i=c.head
      · subst i
        simp [passWrite,readHead]
      · simp [passWrite,e]

-- Compose the actual even pass, the right-marker turn, the full
-- physical return, and the left-marker turn. The hypotheses on
-- addresses concern only the original tape, not an assumed result.
theorem symbolicEvenPassReturn {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (ws : List (Cell a)) (fuel : Nat)
    (state : c.state=.inr (passState q a 0))
    (reads : ReadsSegment c.tape c.head ws)
    (interior : ∀ w ∈ ws, w.archive≠.endMark)
    (right : (c.tape (c.head+(ws.length : Int))).archive=.endMark)
    (left : (c.tape (c.head-1)).archive=.leftMark)
    (noLeft : ∀ j : Nat, j<ws.length →
      (c.tape (c.head+(j : Int))).archive≠.leftMark)
    (positive : 2≤markCount (ws.map Cell.live))
    (even : markCount (ws.map Cell.live)%2=0) :
    symbolicRunFrom P x (2*ws.length+2+fuel) c =
      symbolicRunFrom P x fuel
        (markerMove
          (returnShift
            (markerMove (passSegmentEnd 0 ws c) (.backTo .appendUnary) (-1))
            ws.length) .appendUnary 1) := by
  let z := passSegmentEnd 0 ws c
  let d := markerMove z (.backTo .appendUnary) (-1)
  obtain ⟨hs,hh,hcursor⟩ := passSegment_geometry c 0 ws state
  have zs : z.state=.inr (passState q a (markCount (ws.map Cell.live))) := by
    simpa [z] using hs
  have zh : z.head=c.head+(ws.length : Int) := hh
  have zm : (z.tape z.head).archive=.endMark := by
    rw [show (z.tape z.head).archive=(c.tape z.head).archive from
      passSegmentArchiveAt c 0 ws z.head reads,zh]
    exact right
  have turn := evenMarkerAdvance P x z (markCount (ws.map Cell.live)) zm positive even
  have dh : d.head=c.head+(ws.length : Int)-1 := by simp [d,markerMove,zh]; omega
  have di : ∀ j : Nat, j<ws.length →
      (d.tape (d.head-(j : Int))).archive≠.leftMark := by
    intro j hj
    let t := ws.length-1-j
    have ht : t<ws.length := by dsimp [t]; omega
    have addr : d.head-(j : Int)=c.head+(t : Int) := by dsimp [t]; omega
    rw [addr]
    change (z.tape (c.head+(t : Int))).archive≠.leftMark
    rw [show (z.tape (c.head+(t : Int))).archive=
      (c.tape (c.head+(t : Int))).archive from passSegmentArchiveAt c 0 ws _ reads]
    exact noLeft t ht
  have dm : (d.tape (d.head-(ws.length : Int))).archive=.leftMark := by
    have addr : d.head-(ws.length : Int)=c.head-1 := by omega
    rw [addr]
    change (z.tape (c.head-1)).archive=.leftMark
    rw [show (z.tape (c.head-1)).archive=(c.tape (c.head-1)).archive from
      passSegmentArchiveAt c 0 ws _ reads]
    exact left
  rw [show 2*ws.length+2+fuel=ws.length+(ws.length+1+fuel+1) by omega,
    symbolicPassSegmentRun P x c 0 ws (ws.length+1+fuel+1) state reads interior]
  change symbolicRunFrom P x (ws.length+1+fuel+1) z = _
  simp only [symbolicRunFrom,zs,turn]
  exact symbolicReturnThroughMarker P x d .appendUnary ws.length fuel rfl di dm

#print axioms symbolicAppendUnaryRun
#print axioms symbolicInitEndRun
#print axioms passSegmentArchiveAt
#print axioms symbolicEvenPassReturn

-- §53 final singleton pass uses the same physical address and marker geometry.
theorem symbolicSingletonPassReturn {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (ws : List (Cell a)) (fuel : Nat)
    (state : c.state=.inr (passState q a 0))
    (reads : ReadsSegment c.tape c.head ws)
    (interior : ∀ w ∈ ws, w.archive≠.endMark)
    (right : (c.tape (c.head+(ws.length : Int))).archive=.endMark)
    (left : (c.tape (c.head-1)).archive=.leftMark)
    (noLeft : ∀ j : Nat, j<ws.length →
      (c.tape (c.head+(j : Int))).archive≠.leftMark)
    (singleton : markCount (ws.map Cell.live)=1) :
    symbolicRunFrom P x (2*ws.length+2+fuel) c =
      symbolicRunFrom P x fuel
        (markerMove
          (returnShift
            (markerMove (passSegmentEnd 0 ws c) (.backTo .initEnd) (-1))
            ws.length) .initEnd 1) := by
  let z := passSegmentEnd 0 ws c
  let d := markerMove z (.backTo .initEnd) (-1)
  obtain ⟨hs,hh,hcursor⟩ := passSegment_geometry c 0 ws state
  have zs : z.state=.inr (passState q a (markCount (ws.map Cell.live))) := by
    simpa [z] using hs
  have zh : z.head=c.head+(ws.length : Int) := hh
  have zm : (z.tape z.head).archive=.endMark := by
    rw [show (z.tape z.head).archive=(c.tape z.head).archive from
      passSegmentArchiveAt c 0 ws z.head reads,zh]
    exact right
  have turn : symbolicAdvance P x z (passState q a (markCount (ws.map Cell.live))) = d := by
    rw [singleton]
    exact singletonMarkerAdvance P x z zm
  have dh : d.head=c.head+(ws.length : Int)-1 := by simp [d,markerMove,zh]; omega
  have di : ∀ j : Nat, j<ws.length →
      (d.tape (d.head-(j : Int))).archive≠.leftMark := by
    intro j hj
    let t := ws.length-1-j
    have ht : t<ws.length := by dsimp [t]; omega
    have addr : d.head-(j : Int)=c.head+(t : Int) := by dsimp [t]; omega
    rw [addr]
    change (z.tape (c.head+(t : Int))).archive≠.leftMark
    rw [show (z.tape (c.head+(t : Int))).archive=
      (c.tape (c.head+(t : Int))).archive from passSegmentArchiveAt c 0 ws _ reads]
    exact noLeft t ht
  have dm : (d.tape (d.head-(ws.length : Int))).archive=.leftMark := by
    have addr : d.head-(ws.length : Int)=c.head-1 := by omega
    rw [addr]
    change (z.tape (c.head-1)).archive=.leftMark
    rw [show (z.tape (c.head-1)).archive=(c.tape (c.head-1)).archive from
      passSegmentArchiveAt c 0 ws _ reads]
    exact left
  rw [show 2*ws.length+2+fuel=ws.length+(ws.length+1+fuel+1) by omega,
    symbolicPassSegmentRun P x c 0 ws (ws.length+1+fuel+1) state reads interior]
  change symbolicRunFrom P x (ws.length+1+fuel+1) z = _
  simp only [symbolicRunFrom,zs,turn]
  exact symbolicReturnThroughMarker P x d .initEnd ws.length fuel rfl di dm

#print axioms symbolicSingletonPassReturn


/-! §53: actual scratch relocation microcycle on the existing machine.
The input cursor is unchanged and every archive coordinate survives.
The full right-to-left fold and initial findR/shiftR schedule remain
separate. -/
def scratchWriteMove {q a : Nat} (c : SymbolicConfig q a)
    (p : Phase q a) (v : Scratch a) (d : Int) : SymbolicConfig q a :=
  ⟨.inr p,c.head+d,c.cursor,
    fun i => if i=c.head then {c.tape i with scratch := v} else c.tape i⟩

theorem scratchWriteArchive {q a : Nat} (c : SymbolicConfig q a)
    (p : Phase q a) (v : Scratch a) (d i : Int) :
    ((scratchWriteMove c p v d).tape i).archive=(c.tape i).archive := by
  by_cases h : i=c.head <;> simp [scratchWriteMove,h]

theorem shiftReadAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) :
    symbolicAdvance P x c .shiftRead =
      markerMove c (.shiftWrite (c.tape c.head).scratch) 1 := by
  simp [symbolicAdvance,localStep,markerMove,unchangedWrite]

theorem shiftWriteAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (v : Scratch a) :
    symbolicAdvance P x c (.shiftWrite v) =
      scratchWriteMove c (if v=.leftMark then .clearOldL else .shiftBack) v (-1) := by
  simp [symbolicAdvance,localStep,scratchWriteMove,sub_eq_add_neg]
  congr 1
  funext i
  by_cases e : i=c.head <;> simp [e]

theorem shiftBackAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) :
    symbolicAdvance P x c .shiftBack = markerMove c .shiftRead (-1) := by
  simp [symbolicAdvance,localStep,markerMove,unchangedWrite,sub_eq_add_neg]

theorem clearOldAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) :
    symbolicAdvance P x c .clearOldL =
      scratchWriteMove c .afterL (.value .blank) 1 := by
  simp [symbolicAdvance,localStep,scratchWriteMove]
  congr 1
  funext i
  by_cases e : i=c.head <;> simp [e]

theorem afterLeftAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) :
    symbolicAdvance P x c .afterL = markerMove c .read 1 := by
  simp [symbolicAdvance,localStep,markerMove,unchangedWrite]

def shiftInteriorEnd {q a : Nat} (c : SymbolicConfig q a) : SymbolicConfig q a :=
  let v := (c.tape c.head).scratch
  markerMove (scratchWriteMove (markerMove c (.shiftWrite v) 1)
    .shiftBack v (-1)) .shiftRead (-1)

theorem symbolicShiftInteriorRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (fuel : Nat)
    (state : c.state=.inr .shiftRead)
    (notLeft : (c.tape c.head).scratch≠.leftMark) :
    symbolicRunFrom P x (3+fuel) c =
      symbolicRunFrom P x fuel (shiftInteriorEnd c) := by
  rw [show 3+fuel=fuel+1+1+1 by omega]
  simp only [symbolicRunFrom,state,shiftReadAdvance,markerMove,
    shiftWriteAdvance,notLeft,if_false,scratchWriteMove,shiftBackAdvance,
    shiftInteriorEnd]

theorem shiftInteriorGeometry {q a : Nat} (c : SymbolicConfig q a) :
    (shiftInteriorEnd c).head=c.head-1 ∧
    (shiftInteriorEnd c).cursor=c.cursor ∧
    ((shiftInteriorEnd c).tape (c.head+1)).scratch=(c.tape c.head).scratch ∧
    (∀ i, ((shiftInteriorEnd c).tape i).archive=(c.tape i).archive) := by
  constructor
  · simp [shiftInteriorEnd,markerMove,scratchWriteMove]; omega
  constructor
  · rfl
  constructor
  · simp [shiftInteriorEnd,markerMove,scratchWriteMove]
  · intro i
    exact scratchWriteArchive (markerMove c (.shiftWrite (c.tape c.head).scratch) 1)
      .shiftBack (c.tape c.head).scratch (-1) i

def shiftLeftEnd {q a : Nat} (c : SymbolicConfig q a) : SymbolicConfig q a :=
  markerMove (scratchWriteMove
    (scratchWriteMove (markerMove c (.shiftWrite .leftMark) 1)
      .clearOldL .leftMark (-1)) .afterL (.value .blank) 1) .read 1

theorem symbolicShiftLeftRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (fuel : Nat)
    (state : c.state=.inr .shiftRead)
    (left : (c.tape c.head).scratch=.leftMark) :
    symbolicRunFrom P x (4+fuel) c =
      symbolicRunFrom P x fuel (shiftLeftEnd c) := by
  rw [show 4+fuel=fuel+1+1+1+1 by omega]
  simp only [symbolicRunFrom,state,shiftReadAdvance,left,markerMove,
    shiftWriteAdvance,if_pos rfl,scratchWriteMove,clearOldAdvance,
    afterLeftAdvance,shiftLeftEnd]

#print axioms symbolicShiftInteriorRun
#print axioms shiftInteriorGeometry
#print axioms symbolicShiftLeftRun


/-! §54: right-to-left relocation fold. Hypotheses refer to the
original physical scratch interval; unread cells stay unchanged. -/
def shiftInteriorFold {q a : Nat} : Nat → SymbolicConfig q a → SymbolicConfig q a
  | 0,c => c
  | k+1,c => shiftInteriorFold k (shiftInteriorEnd c)

theorem shiftInteriorUnread {q a : Nat} (c : SymbolicConfig q a) (i : Int)
    (h : i≤c.head) : (shiftInteriorEnd c).tape i=c.tape i := by
  have ne : i≠c.head+1 := by omega
  simp [shiftInteriorEnd,markerMove,scratchWriteMove,ne]

theorem symbolicShiftFoldRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .shiftRead)
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head-(j : Int))).scratch≠.leftMark) :
    symbolicRunFrom P x (3*k+fuel) c =
      symbolicRunFrom P x fuel (shiftInteriorFold k c) := by
  induction k generalizing c with
  | zero => simp [shiftInteriorFold]
  | succ k ih =>
      have first : (c.tape c.head).scratch≠.leftMark := by
        simpa using interior 0 (by omega)
      have head := (shiftInteriorGeometry c).1
      have rest : ∀ j : Nat, j<k →
          ((shiftInteriorEnd c).tape ((shiftInteriorEnd c).head-(j : Int))).scratch≠.leftMark := by
        intro j hj
        rw [head,shiftInteriorUnread c _ (by omega)]
        have addr : c.head-1-(j : Int)=c.head-((j+1 : Nat) : Int) := by omega
        rw [addr]
        exact interior (j+1) (by omega)
      rw [show 3*(k+1)+fuel=3+(3*k+fuel) by omega,
        symbolicShiftInteriorRun P x c (3*k+fuel) state first]
      exact ih (shiftInteriorEnd c) rfl rest

theorem shiftFoldGeometry {q a : Nat} (c : SymbolicConfig q a) (k : Nat) :
    (shiftInteriorFold k c).head=c.head-(k : Int) ∧
    (shiftInteriorFold k c).cursor=c.cursor ∧
    (∀ i, ((shiftInteriorFold k c).tape i).archive=(c.tape i).archive) ∧
    (∀ i, i≤c.head-(k : Int) → (shiftInteriorFold k c).tape i=c.tape i) := by
  induction k generalizing c with
  | zero => simp [shiftInteriorFold]
  | succ k ih =>
      obtain ⟨head,cursor,copy,archive⟩ := shiftInteriorGeometry c
      obtain ⟨hh,hc,ha,hu⟩ := ih (shiftInteriorEnd c)
      simp only [shiftInteriorFold]
      refine ⟨?_,hc.trans cursor,?_,?_⟩
      · rw [hh,head]; omega
      · intro i; exact (ha i).trans (archive i)
      · intro i hi
        rw [hu i (by rw [head]; omega),shiftInteriorUnread c i (by omega)]

theorem shiftFoldState {q a : Nat} (c : SymbolicConfig q a) (k : Nat)
    (state : c.state=.inr .shiftRead) :
    (shiftInteriorFold k c).state=.inr .shiftRead := by
  induction k generalizing c with
  | zero => exact state
  | succ k ih => exact ih (shiftInteriorEnd c) rfl

theorem symbolicShiftThroughLeft {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .shiftRead)
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head-(j : Int))).scratch≠.leftMark)
    (left : (c.tape (c.head-(k : Int))).scratch=.leftMark) :
    symbolicRunFrom P x (3*k+4+fuel) c =
      symbolicRunFrom P x fuel (shiftLeftEnd (shiftInteriorFold k c)) := by
  have geom := shiftFoldGeometry c k
  have last : ((shiftInteriorFold k c).tape (shiftInteriorFold k c).head).scratch=.leftMark := by
    rw [geom.1,geom.2.2.2 _ (by omega)]
    exact left
  rw [show 3*k+4+fuel=3*k+(4+fuel) by omega,
    symbolicShiftFoldRun P x c k (4+fuel) state interior]
  exact symbolicShiftLeftRun P x (shiftInteriorFold k c) fuel
    (shiftFoldState c k state) last

theorem numericShiftThroughLeft {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .shiftRead)
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head-(j : Int))).scratch≠.leftMark)
    (left : (c.tape (c.head-(k : Int))).scratch=.leftMark) :
    runFrom (compile P) x (3*k+4+fuel) (encodeConfig P c) =
      runFrom (compile P) x fuel (encodeConfig P (shiftLeftEnd (shiftInteriorFold k c))) := by
  simp only [encodeRunFrom]
  exact symbolicShiftThroughLeft P x c k fuel state interior left

#print axioms symbolicShiftFoldRun
#print axioms shiftFoldGeometry
#print axioms numericShiftThroughLeft


-- §54 complete relocation from findR on the actual machine.
theorem findRAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a)
    (notRight : (c.tape c.head).scratch≠.rightMark) :
    symbolicAdvance P x c .findR=markerMove c .findR 1 := by
  simp [symbolicAdvance,localStep,notRight,markerMove,unchangedWrite]

theorem findRMarkerAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a)
    (right : (c.tape c.head).scratch=.rightMark) :
    symbolicAdvance P x c .findR=markerMove c .shiftR 1 := by
  simp [symbolicAdvance,localStep,right,markerMove,unchangedWrite]

theorem symbolicFindRScan {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .findR)
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head+(j : Int))).scratch≠.rightMark) :
    symbolicRunFrom P x (k+fuel) c =
      symbolicRunFrom P x fuel (markerMove c .findR (k : Int)) := by
  induction k generalizing c with
  | zero =>
      have e : markerMove c .findR 0=c := by cases c; simp_all [markerMove]
      simp [e]
  | succ k ih =>
      have first : (c.tape c.head).scratch≠.rightMark := by
        simpa using interior 0 (by omega)
      have rest : ∀ j : Nat, j<k →
          ((markerMove c .findR 1).tape ((markerMove c .findR 1).head+(j : Int))).scratch≠.rightMark := by
        intro j hj
        have h := interior (j+1) (by omega)
        have e : c.head+1+(j : Int)=c.head+((j+1 : Nat) : Int) := by omega
        simpa [markerMove,e] using h
      simp only [Nat.succ_add,symbolicRunFrom,state,findRAdvance P x c first]
      rw [ih (markerMove c .findR 1) rfl rest,markerMove_samePhase_add]
      congr 2 <;> omega

theorem shiftRAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) :
    symbolicAdvance P x c .shiftR =
      scratchWriteMove c .shiftOld .rightMark (-1) := by
  simp [symbolicAdvance,localStep,scratchWriteMove,sub_eq_add_neg]
  congr 1
  funext i
  by_cases e : i=c.head <;> simp [e]

theorem shiftOldAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) :
    symbolicAdvance P x c .shiftOld=markerMove c .shiftRead (-1) := by
  simp [symbolicAdvance,localStep,markerMove,unchangedWrite,sub_eq_add_neg]

def shiftStart {q a : Nat} (c : SymbolicConfig q a) : SymbolicConfig q a :=
  markerMove (scratchWriteMove (markerMove c .shiftR 1)
    .shiftOld .rightMark (-1)) .shiftRead (-1)

theorem symbolicShiftStartRun {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (fuel : Nat)
    (state : c.state=.inr .findR)
    (right : (c.tape c.head).scratch=.rightMark) :
    symbolicRunFrom P x (3+fuel) c =
      symbolicRunFrom P x fuel (shiftStart c) := by
  rw [show 3+fuel=fuel+1+1+1 by omega]
  simp only [symbolicRunFrom,state,findRMarkerAdvance P x c right,
    markerMove,shiftRAdvance,scratchWriteMove,shiftOldAdvance,shiftStart]

theorem shiftStartUnread {q a : Nat} (c : SymbolicConfig q a) (i : Int)
    (h : i≤c.head) : (shiftStart c).tape i=c.tape i := by
  have ne : i≠c.head+1 := by omega
  simp [shiftStart,markerMove,scratchWriteMove,ne]

-- s=R-h; k=R-L-1. Exact continuation clock s+3k+7
-- = R-h+3(R-L)+4. Only original physical address hypotheses.
theorem symbolicFullRelocation {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (s k fuel : Nat)
    (state : c.state=.inr .findR)
    (scan : ∀ j : Nat, j<s →
      (c.tape (c.head+(j : Int))).scratch≠.rightMark)
    (right : (c.tape (c.head+(s : Int))).scratch=.rightMark)
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head+(s : Int)-1-(j : Int))).scratch≠.leftMark)
    (left : (c.tape (c.head+(s : Int)-1-(k : Int))).scratch=.leftMark) :
    symbolicRunFrom P x (s+3*k+7+fuel) c =
      symbolicRunFrom P x fuel
        (shiftLeftEnd (shiftInteriorFold k (shiftStart (markerMove c .findR (s : Int))))) := by
  let z := markerMove c .findR (s : Int)
  let d := shiftStart z
  have hm : (z.tape z.head).scratch=.rightMark := right
  have dh : d.head=z.head-1 := by simp [d,shiftStart,markerMove,scratchWriteMove]; omega
  have di : ∀ j : Nat, j<k →
      (d.tape (d.head-(j : Int))).scratch≠.leftMark := by
    intro j hj
    rw [dh,show d.tape (z.head-1-(j : Int))=z.tape (z.head-1-(j : Int)) from
      shiftStartUnread z _ (by omega)]
    exact interior j hj
  have dl : (d.tape (d.head-(k : Int))).scratch=.leftMark := by
    rw [dh,show d.tape (z.head-1-(k : Int))=z.tape (z.head-1-(k : Int)) from
      shiftStartUnread z _ (by omega)]
    exact left
  rw [show s+3*k+7+fuel=s+(3+(3*k+4+fuel)) by omega,
    symbolicFindRScan P x c s (3+(3*k+4+fuel)) state scan]
  change symbolicRunFrom P x (3+(3*k+4+fuel)) z = _
  rw [symbolicShiftStartRun P x z (3*k+4+fuel) rfl hm]
  exact symbolicShiftThroughLeft P x d k fuel rfl di dl

#print axioms symbolicFindRScan
#print axioms symbolicFullRelocation


/-! §55: pointwise shifted scratch readout, not merely the relocation
clock. All formulas use the original physical tape addresses. -/
theorem shiftInteriorOutside {q a : Nat} (c : SymbolicConfig q a) (i : Int)
    (ne : i≠c.head+1) :
    (shiftInteriorEnd c).tape i=c.tape i := by
  simp [shiftInteriorEnd,markerMove,scratchWriteMove,ne]

theorem shiftFoldAbove {q a : Nat} (c : SymbolicConfig q a)
    (k : Nat) (i : Int) (above : c.head+1<i) :
    (shiftInteriorFold k c).tape i=c.tape i := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
      have hh := (shiftInteriorGeometry c).1
      simp only [shiftInteriorFold]
      rw [ih (shiftInteriorEnd c) (by rw [hh]; omega)]
      exact shiftInteriorOutside c i (by omega)

theorem shiftFoldCopied {q a : Nat} (c : SymbolicConfig q a)
    (k j : Nat) (hj : j<k) :
    ((shiftInteriorFold k c).tape (c.head-(j : Int)+1)).scratch =
      (c.tape (c.head-(j : Int))).scratch := by
  induction k generalizing c j with
  | zero => omega
  | succ k ih =>
      have hh := (shiftInteriorGeometry c).1
      simp only [shiftInteriorFold]
      cases j with
      | zero =>
          simp only [Nat.cast_zero,sub_zero]
          rw [shiftFoldAbove (shiftInteriorEnd c) k _ (by rw [hh]; omega)]
          exact (shiftInteriorGeometry c).2.2.1
      | succ j =>
          have e : c.head-((j+1 : Nat) : Int)=(shiftInteriorEnd c).head-(j : Int) := by
            rw [hh]; omega
          rw [e,ih (shiftInteriorEnd c) j (by omega)]
          rw [shiftInteriorUnread c _ (by rw [hh]; omega)]

theorem shiftLeftReadout {q a : Nat} (c : SymbolicConfig q a) (i : Int) :
    ((shiftLeftEnd c).tape i).scratch =
      if i=c.head then .value .blank
      else if i=c.head+1 then .leftMark else (c.tape i).scratch := by
  have ne : c.head≠c.head+1 := by omega
  have addr : c.head+1-1=c.head := by omega
  simp [shiftLeftEnd,markerMove,scratchWriteMove,addr]

theorem shiftLeftArchive {q a : Nat} (c : SymbolicConfig q a) (i : Int) :
    ((shiftLeftEnd c).tape i).archive=(c.tape i).archive := by
  simp [shiftLeftEnd,markerMove,scratchWriteMove]
  split <;> simp

theorem shiftLeftGeometry {q a : Nat} (c : SymbolicConfig q a) :
    (shiftLeftEnd c).head=c.head+2 ∧
    (shiftLeftEnd c).cursor=c.cursor ∧
    (shiftLeftEnd c).state=.inr .read := by
  simp [shiftLeftEnd,markerMove,scratchWriteMove]
  omega

-- After traversing the interior, the terminating left-marker operation
-- clears the previous left marker and places the new one one cell right.
theorem shiftThroughLeftReadout {q a : Nat} (c : SymbolicConfig q a)
    (k : Nat) (left : (c.tape (c.head-(k : Int))).scratch=.leftMark) :
    let d := shiftLeftEnd (shiftInteriorFold k c)
    (d.head=c.head-(k : Int)+2) ∧ d.cursor=c.cursor ∧ d.state=.inr .read ∧
    ((d.tape (c.head-(k : Int))).scratch=.value .blank) ∧
    (∀ j : Nat, j≤k →
      (d.tape (c.head-(j : Int)+1)).scratch=(c.tape (c.head-(j : Int))).scratch) ∧
    (∀ i, (d.tape i).archive=(c.tape i).archive) := by
  let z := shiftInteriorFold k c
  have h := shiftFoldGeometry c k
  have g := shiftLeftGeometry z
  refine ⟨?_,g.2.1.trans h.2.1,g.2.2,?_,?_,?_⟩
  · rw [g.1,h.1]
  · rw [shiftLeftReadout,h.1]
    simp
  · intro j hj
    by_cases e : j=k
    · subst j
      rw [shiftLeftReadout,h.1,left]
      have ne : c.head-(k : Int)+1≠c.head-(k : Int) := by omega
      simp [ne]
    · have lt : j<k := by omega
      rw [shiftLeftReadout,h.1]
      have ne1 : c.head-(j : Int)+1≠c.head-(k : Int) := by omega
      have ne2 : c.head-(j : Int)+1≠c.head-(k : Int)+1 := by omega
      simp only [ne1,ne2,if_false]
      exact shiftFoldCopied c k j lt
  · intro i
    exact (shiftLeftArchive z i).trans (h.2.2.1 i)

-- The right-marker acquisition preserves every cell at or to the left
-- of the old right marker and places the new right marker at R+1.
theorem shiftStartReadout {q a : Nat} (c : SymbolicConfig q a) :
    ((shiftStart c).tape (c.head+1)).scratch=.rightMark ∧
    (shiftStart c).head=c.head-1 ∧
    (shiftStart c).cursor=c.cursor ∧
    (∀ i, ((shiftStart c).tape i).archive=(c.tape i).archive) := by
  refine ⟨?_,?_,rfl,?_⟩
  · simp [shiftStart,markerMove,scratchWriteMove]
  · simp [shiftStart,markerMove,scratchWriteMove]; omega
  · intro i
    exact scratchWriteArchive (markerMove c .shiftR 1) .shiftOld .rightMark (-1) i

#print axioms shiftFoldCopied
#print axioms shiftThroughLeftReadout
#print axioms shiftStartReadout


-- Same endpoint as symbolicFullRelocation, now with the entire
-- physical shifted scratch readout and original archive track.
def fullRelocationEnd {q a : Nat} (c : SymbolicConfig q a) (s k : Nat) :
    SymbolicConfig q a :=
  shiftLeftEnd (shiftInteriorFold k (shiftStart (markerMove c .findR (s : Int))))

theorem fullRelocationReadout {q a : Nat} (c : SymbolicConfig q a)
    (s k : Nat)
    (right : (c.tape (c.head+(s : Int))).scratch=.rightMark)
    (left : (c.tape (c.head+(s : Int)-1-(k : Int))).scratch=.leftMark) :
    let R := c.head+(s : Int)
    let L := R-1-(k : Int)
    let d := fullRelocationEnd c s k
    d.head=L+2 ∧ d.cursor=c.cursor ∧ d.state=.inr .read ∧
    (d.tape L).scratch=.value .blank ∧
    (d.tape (R+1)).scratch=(c.tape R).scratch ∧
    (∀ j : Nat, j≤k →
      (d.tape (R-1-(j : Int)+1)).scratch=(c.tape (R-1-(j : Int))).scratch) ∧
    (∀ i, (d.tape i).archive=(c.tape i).archive) := by
  let z := markerMove c .findR (s : Int)
  let a := shiftStart z
  let b := shiftInteriorFold k a
  let d := shiftLeftEnd b
  have hz : z.head=c.head+(s : Int) := rfl
  obtain ⟨newRight,ha,hcursor,harchive⟩ := shiftStartReadout z
  have oldLeft : (a.tape (a.head-(k : Int))).scratch=.leftMark := by
    rw [ha,shiftStartUnread z _ (by omega)]
    exact left
  have h := shiftThroughLeftReadout a k oldLeft
  have hb := (shiftFoldGeometry a k).1
  refine ⟨?_,?_,h.2.2.1,?_,?_,?_,?_⟩
  · rw [h.1,ha,hz]
  · exact h.2.1.trans hcursor
  · rw [← hz,← ha]
    exact h.2.2.2.1
  · rw [← hz,shiftLeftReadout,hb,ha]
    have ne1 : z.head+1≠z.head-1-(k : Int) := by omega
    have ne2 : z.head+1≠z.head-1-(k : Int)+1 := by omega
    simp only [ne1,ne2,if_false]
    rw [shiftFoldAbove a k _ (by rw [ha]; omega),newRight,right]
  · intro j hj
    rw [← hz,← ha,h.2.2.2.2.1 j hj,ha,
      shiftStartUnread z _ (by omega)]
    rfl
  · intro i
    exact (h.2.2.2.2.2 i).trans (harchive i)

#print axioms fullRelocationReadout


/-! §56: close the actual unary-return and initialization seek-left
phases on the original marker geometry. -/
theorem scratchTurnArchive {q a : Nat} (c : SymbolicConfig q a)
    (p : Phase q a) (s : Scratch a) (i : Int) :
    ((scratchTurn c p s).tape i).archive=(c.tape i).archive := by
  by_cases h : i=c.head <;> simp [scratchTurn,h]

theorem scratchTurnOutside {q a : Nat} (c : SymbolicConfig q a)
    (p : Phase q a) (s : Scratch a) (i : Int) (ne : i≠c.head) :
    (scratchTurn c p s).tape i=c.tape i := by
  simp [scratchTurn,ne]

theorem symbolicAppendUnaryReturn {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .appendUnary)
    (unary : ∀ j : Nat, j<k →
      (c.tape (c.head+(j : Int))).scratch=.value .unary)
    (blank : (c.tape (c.head+(k : Int))).scratch=.value .blank)
    (archiveLeft : (c.tape (c.head-1)).archive=.leftMark)
    (archiveInterior : ∀ j : Nat, j<k →
      (c.tape (c.head+(j : Int))).archive≠.leftMark) :
    symbolicRunFrom P x (2*k+2+fuel) c =
      symbolicRunFrom P x fuel
        (markerMove
          (returnShift
            (scratchTurn (markerMove c .appendUnary (k : Int))
              (.backTo .pass) (.value .unary)) k)
          (returnPhase .pass) 1) := by
  let z := markerMove c .appendUnary (k : Int)
  let d := scratchTurn z (.backTo .pass) (.value .unary)
  have dh : d.head=c.head+(k : Int)-1 := rfl
  have di : ∀ j : Nat, j<k →
      (d.tape (d.head-(j : Int))).archive≠.leftMark := by
    intro j hj
    rw [show (d.tape (d.head-(j : Int))).archive=
      (c.tape (d.head-(j : Int))).archive from scratchTurnArchive z _ _ _]
    have e : d.head-(j : Int)=c.head+((k-1-j : Nat) : Int) := by
      rw [dh]; omega
    rw [e]
    exact archiveInterior (k-1-j) (by omega)
  have dl : (d.tape (d.head-(k : Int))).archive=.leftMark := by
    rw [show (d.tape (d.head-(k : Int))).archive=
      (c.tape (d.head-(k : Int))).archive from scratchTurnArchive z _ _ _]
    have e : d.head-(k : Int)=c.head-1 := by rw [dh]; omega
    rw [e]; exact archiveLeft
  rw [show 2*k+2+fuel=k+1+(k+1+fuel) by omega,
    symbolicAppendUnaryRun P x c k (k+1+fuel) state unary blank]
  exact symbolicReturnThroughMarker P x d .pass k fuel rfl di dl

theorem seekLAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (init : Bool)
    (interior : (c.tape c.head).scratch≠.leftMark) :
    symbolicAdvance P x c (.seekL init)=markerMove c (.seekL init) (-1) := by
  simp [symbolicAdvance,localStep,interior,markerMove,unchangedWrite,sub_eq_add_neg]

theorem seekLMarkerAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (init : Bool)
    (marker : (c.tape c.head).scratch=.leftMark) :
    symbolicAdvance P x c (.seekL init)=markerMove c (if init then .init else .read) 1 := by
  simp [symbolicAdvance,localStep,marker,markerMove,unchangedWrite]

theorem symbolicSeekLThrough {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (init : Bool) (k fuel : Nat)
    (state : c.state=.inr (.seekL init))
    (interior : ∀ j : Nat, j<k →
      (c.tape (c.head-(j : Int))).scratch≠.leftMark)
    (left : (c.tape (c.head-(k : Int))).scratch=.leftMark) :
    symbolicRunFrom P x (k+1+fuel) c =
      symbolicRunFrom P x fuel
        (markerMove (markerMove c (.seekL init) (-(k : Int)))
          (if init then .init else .read) 1) := by
  induction k generalizing c with
  | zero =>
      have h : (c.tape c.head).scratch=.leftMark := by simpa using left
      have same : markerMove c (.seekL init) 0=c := by cases c; simp_all [markerMove]
      simpa [symbolicRunFrom,state,seekLMarkerAdvance P x c init h,same]
  | succ k ih =>
      have h : (c.tape c.head).scratch≠.leftMark := by
        simpa using interior 0 (by omega)
      let d := markerMove c (.seekL init) (-1)
      have dh : d.head=c.head-1 := by simp [d,markerMove,sub_eq_add_neg]
      have di : ∀ j : Nat, j<k →
          (d.tape (d.head-(j : Int))).scratch≠.leftMark := by
        intro j hj
        have e : d.head-(j : Int)=c.head-((j+1 : Nat) : Int) := by rw [dh]; omega
        rw [e]; exact interior (j+1) (by omega)
      have dl : (d.tape (d.head-(k : Int))).scratch=.leftMark := by
        have e : d.head-(k : Int)=c.head-((k+1 : Nat) : Int) := by rw [dh]; omega
        rw [e]; exact left
      rw [show k+1+1+fuel=(k+1+fuel)+1 by omega]
      simp only [symbolicRunFrom,state,seekLAdvance P x c init h]
      rw [ih d rfl di dl,markerMove_samePhase_add]
      have addr : (-1 : Int) + -(k : Int)= -((k+1 : Nat) : Int) := by omega
      rw [addr]

theorem symbolicInitEndSeek {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .initEnd)
    (unary : ∀ j : Nat, j<k →
      (c.tape (c.head+(j : Int))).scratch=.value .unary)
    (blank : (c.tape (c.head+(k : Int))).scratch=.value .blank)
    (left : (c.tape (c.head-1)).scratch=.leftMark) :
    symbolicRunFrom P x (2*k+2+fuel) c =
      symbolicRunFrom P x fuel
        (markerMove
          (markerMove (scratchTurn (markerMove c .initEnd (k : Int))
            (.seekL true) .rightMark) (.seekL true) (-(k : Int))) .init 1) := by
  let z := markerMove c .initEnd (k : Int)
  let d := scratchTurn z (.seekL true) .rightMark
  have dh : d.head=c.head+(k : Int)-1 := rfl
  have di : ∀ j : Nat, j<k →
      (d.tape (d.head-(j : Int))).scratch≠.leftMark := by
    intro j hj
    have ne : d.head-(j : Int)≠z.head := by rw [dh]; change _ ≠ c.head+(k : Int); omega
    rw [show d.tape (d.head-(j : Int))=c.tape (d.head-(j : Int)) from
      scratchTurnOutside z _ _ _ ne]
    have e : d.head-(j : Int)=c.head+((k-1-j : Nat) : Int) := by rw [dh]; omega
    rw [e,unary (k-1-j) (by omega)]
    simp
  have dl : (d.tape (d.head-(k : Int))).scratch=.leftMark := by
    have ne : d.head-(k : Int)≠z.head := by rw [dh]; change _ ≠ c.head+(k : Int); omega
    rw [show d.tape (d.head-(k : Int))=c.tape (d.head-(k : Int)) from
      scratchTurnOutside z _ _ _ ne]
    have e : d.head-(k : Int)=c.head-1 := by rw [dh]; omega
    rw [e]; exact left
  rw [show 2*k+2+fuel=k+1+(k+1+fuel) by omega,
    symbolicInitEndRun P x c k (k+1+fuel) state unary blank]
  exact symbolicSeekLThrough P x d true k fuel rfl di dl

#print axioms symbolicAppendUnaryReturn
#print axioms symbolicSeekLThrough
#print axioms symbolicInitEndSeek


/-! §56: literal input archive ingestion. No prebuilt archive or
oracle is supplied to the original machine. -/
def archiveStartEnd {q a : Nat} (c : SymbolicConfig q a) : SymbolicConfig q a :=
  ⟨.inr .archive,c.head+1,c.cursor,
    fun i => if i=c.head then ⟨.leftMark,false,.leftMark⟩ else c.tape i⟩

def archiveBitEnd {q a n : Nat} (x : Table n)
    (c : SymbolicConfig q a) : SymbolicConfig q a :=
  ⟨.inr .archive,c.head+1,c.cursor+1,
    fun i => if i=c.head then
      ⟨if (inputAt x c.cursor).val=0 then .zero else .one,true,.value .blank⟩
      else c.tape i⟩

def archiveDelimiterEnd {q a : Nat} (c : SymbolicConfig q a) : SymbolicConfig q a :=
  ⟨.inr (.backTo .pass),c.head-1,c.cursor,
    fun i => if i=c.head then ⟨.endMark,false,.value .blank⟩ else c.tape i⟩

theorem archiveStartAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) :
    symbolicAdvance P x c .start=archiveStartEnd c := by
  simp [symbolicAdvance,localStep,archiveStartEnd]

theorem archiveBitAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (fits : c.cursor<2^n) :
    symbolicAdvance P x c .archive=archiveBitEnd x c := by
  have ne : (inputAt x c.cursor).val≠2 := by
    simp only [inputAt,dif_pos fits]
    split <;> decide
  simp [symbolicAdvance,localStep,archiveBitEnd,ne,fits]

theorem archiveDelimiterAdvance {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (endInput : 2^n≤c.cursor) :
    symbolicAdvance P x c .archive=archiveDelimiterEnd c := by
  have h : ¬ c.cursor<2^n := by omega
  simp [symbolicAdvance,localStep,archiveDelimiterEnd,inputAt,h]

def archiveIngest {q a n : Nat} (x : Table n) :
    Nat → SymbolicConfig q a → SymbolicConfig q a
  | 0,c => c
  | k+1,c => archiveIngest x k (archiveBitEnd x c)

theorem symbolicArchiveIngest {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (k fuel : Nat)
    (state : c.state=.inr .archive) (fits : c.cursor+k≤2^n) :
    symbolicRunFrom P x (k+fuel) c =
      symbolicRunFrom P x fuel (archiveIngest x k c) := by
  induction k generalizing c with
  | zero => simp [archiveIngest]
  | succ k ih =>
      have h : c.cursor<2^n := by omega
      simp only [Nat.succ_add,symbolicRunFrom,state,archiveBitAdvance P x c h]
      exact ih (archiveBitEnd x c) rfl (by change c.cursor+1+k≤2^n; omega)

theorem archiveIngestGeometry {q a n : Nat} (x : Table n)
    (c : SymbolicConfig q a) (k : Nat) :
    (archiveIngest x k c).head=c.head+(k : Int) ∧
    (archiveIngest x k c).cursor=c.cursor+k ∧
    (∀ i, i<c.head ∨ c.head+(k : Int)≤i →
      (archiveIngest x k c).tape i=c.tape i) := by
  induction k generalizing c with
  | zero => simp [archiveIngest]
  | succ k ih =>
      let d := archiveBitEnd x c
      obtain ⟨hh,hc,ho⟩ := ih d
      simp only [archiveIngest]
      refine ⟨?_,?_,?_⟩
      · rw [hh]; change c.head+1+(k : Int)=_; omega
      · rw [hc]; change c.cursor+1+k=_; omega
      · intro i outside
        have h : i<d.head ∨ d.head+(k : Int)≤i := by
          change i<c.head+1 ∨ c.head+1+(k : Int)≤i
          rcases outside with h|h
          · left; omega
          · right; omega
        rw [ho i h]
        have ne : i≠c.head := by rcases outside with h|h <;> omega
        simp [d,archiveBitEnd,ne]

theorem archiveIngestState {q a n : Nat} (x : Table n)
    (c : SymbolicConfig q a) (k : Nat) (state : c.state=.inr .archive) :
    (archiveIngest x k c).state=.inr .archive := by
  induction k generalizing c with
  | zero => exact state
  | succ k ih => exact ih (archiveBitEnd x c) rfl

theorem archiveIngestReadout {q a n : Nat} (x : Table n)
    (c : SymbolicConfig q a) (k j : Nat) (hj : j<k) :
    (archiveIngest x k c).tape (c.head+(j : Int)) =
      ⟨if (inputAt x (c.cursor+j)).val=0 then .zero else .one,
        true,.value .blank⟩ := by
  induction k generalizing c j with
  | zero => omega
  | succ k ih =>
      let d := archiveBitEnd x c
      simp only [archiveIngest]
      cases j with
      | zero =>
          simp only [Nat.cast_zero,add_zero]
          rw [(archiveIngestGeometry x d k).2.2 _ (Or.inl (by change c.head<c.head+1; omega))]
          simp [d,archiveBitEnd]
      | succ j =>
          have e : c.head+((j+1 : Nat) : Int)=d.head+(j : Int) := by
            change _=c.head+1+(j : Int); omega
          rw [e,ih d j (by omega)]
          have ec : d.cursor+j=c.cursor+(j+1) := by change c.cursor+1+j=_; omega
          rw [ec]

-- Complete literal archive start, all input symbols, delimiter, and
-- return to the first data cell. Input is consumed exactly once.
def archiveLoaded {q a n : Nat} (x : Table n) : SymbolicConfig q a :=
  archiveIngest x (2^n) (archiveStartEnd (symbolicInitial q a))

def archiveReady {q a n : Nat} (x : Table n) : SymbolicConfig q a :=
  markerMove (returnShift (archiveDelimiterEnd (archiveLoaded x)) (2^n))
    (returnPhase .pass) 1

theorem symbolicInitialArchive {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (fuel : Nat) :
    symbolicRunFrom P x (2*2^n+3+fuel) (symbolicInitial q a) =
      symbolicRunFrom P x fuel (archiveReady x) := by
  let c := archiveStartEnd (symbolicInitial q a)
  let z := archiveLoaded (q:=q) (a:=a) x
  let d := archiveDelimiterEnd z
  have geom := archiveIngestGeometry x c (2^n)
  have zh : z.head=1+(2^n : Nat) := by exact geom.1
  have zc : z.cursor=2^n := by exact geom.2.1
  have zs : z.state=.inr .archive := archiveIngestState x c (2^n) rfl
  have dh : d.head=(2^n : Nat) := by change z.head-1=_; omega
  have interior : ∀ j : Nat, j<2^n →
      (d.tape (d.head-(j : Int))).archive≠.leftMark := by
    intro j hj
    have addr : d.head-(j : Int)=1+((2^n-1-j : Nat) : Int) := by rw [dh]; omega
    have ne : d.head-(j : Int)≠z.head := by rw [dh,zh]; omega
    rw [show d.tape (d.head-(j : Int))=z.tape (d.head-(j : Int)) from by simp [d,archiveDelimiterEnd,ne],addr]
    have h := archiveIngestReadout x c (2^n) (2^n-1-j) (by omega)
    change z.tape (1+((2^n-1-j : Nat) : Int))=_ at h
    rw [h]
    split <;> simp
  have marker : (d.tape (d.head-(2^n : Nat))).archive=.leftMark := by
    have addr : d.head-(2^n : Nat)=0 := by rw [dh]; omega
    rw [addr]
    have ne : (0 : Int)≠z.head := by rw [zh]; omega
    change (if (0 : Int)=z.head then _ else z.tape 0).archive=_
    rw [if_neg ne,geom.2.2 0 (Or.inl (by decide))]
    rfl
  rw [show 2*2^n+3+fuel=(2^n+(1+(2^n+1+fuel)))+1 by omega]
  simp only [symbolicRunFrom,symbolicInitial,archiveStartAdvance]
  change symbolicRunFrom P x (2^n+(1+(2^n+1+fuel))) c=_
  rw [symbolicArchiveIngest P x c (2^n) (1+(2^n+1+fuel)) rfl (by simp [c,archiveStartEnd,symbolicInitial])]
  change symbolicRunFrom P x (1+(2^n+1+fuel)) z=_
  rw [show 1+(2^n+1+fuel)=(2^n+1+fuel)+1 by omega]
  simp only [symbolicRunFrom,zs,archiveDelimiterAdvance P x z (by omega)]
  exact symbolicReturnThroughMarker P x d .pass (2^n) fuel rfl interior marker

#print axioms symbolicArchiveIngest
#print axioms archiveIngestReadout
#print axioms symbolicInitialArchive


/-! §57: acquire the actual consecutive archive cells, transport the
live and scratch invariants through each complete even round, and
compose all remaining rounds. No precomputed pass trace is assumed. -/
def readCells {a : Nat} (t : Int → Cell a) (h : Int) : Nat → List (Cell a)
  | 0 => []
  | N+1 => t h :: readCells t (h+1) N

theorem readCells_length {a : Nat} (t : Int → Cell a) (h : Int) (N : Nat) :
    (readCells t h N).length=N := by
  induction N generalizing h with
  | zero => rfl
  | succ N ih => simp [readCells,ih]

theorem readCells_reads {a : Nat} (t : Int → Cell a) (h : Int) (N : Nat) :
    ReadsSegment t h (readCells t h N) := by
  induction N generalizing h with
  | zero => trivial
  | succ N ih => exact ⟨rfl,ih (h+1)⟩

theorem readCells_exact {a : Nat} (t : Int → Cell a) (h : Int)
    (ws : List (Cell a)) (reads : ReadsSegment t h ws) :
    readCells t h ws.length=ws := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    change t h=w ∧ ReadsSegment t (h+1) ws at reads
    simp [readCells,reads.1,ih (h+1) reads.2]

theorem readCells_map_congr {a : Nat} {A : Type} (f : Cell a → A)
    (t u : Int → Cell a) (h : Int) (N : Nat)
    (same : ∀ i, f (t i)=f (u i)) :
    (readCells t h N).map f=(readCells u h N).map f := by
  induction N generalizing h with
  | zero => rfl
  | succ N ih => simp [readCells,same,ih]

theorem readCells_member {a : Nat} (t : Int → Cell a) (h : Int)
    (N : Nat) (w : Cell a) (mem : w∈readCells t h N) :
    ∃ j : Nat, j<N ∧ t (h+(j : Int))=w := by
  induction N generalizing h with
  | zero => simp [readCells] at mem
  | succ N ih =>
    simp only [readCells,List.mem_cons] at mem
    rcases mem with e|rest
    · exact ⟨0,by omega,by simpa using e.symm⟩
    · obtain ⟨j,hj,eq⟩ := ih (h+1) rest
      refine ⟨j+1,by omega,?_⟩
      rw [show h+((j+1 : Nat) : Int)=h+1+(j : Int) by omega]
      exact eq

theorem markCells_length {a : Nat} (k : Nat) (ws : List (Cell a)) :
    (markCells k ws).length=ws.length := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => simp [markCells,ih]

theorem passSegmentScratchAt {q a : Nat} (c : SymbolicConfig q a)
    (k : Nat) (ws : List (Cell a)) (i : Int)
    (reads : ReadsSegment c.tape c.head ws) :
    ((passSegmentEnd k ws c).tape i).scratch=(c.tape i).scratch := by
  induction ws generalizing c k with
  | nil => rfl
  | cons w ws ih =>
    have rdTail := passWrite_readsTail k w ws c reads
    simp only [passSegmentEnd]
    rw [ih (passWrite k w c) (k+(if w.live then 1 else 0)) rdTail]
    have readHead : c.tape c.head=w := reads.1
    by_cases e : i=c.head
    · subst i; simp [passWrite,readHead]
    · simp [passWrite,e]

structure InitPassInvariant {q a : Nat} (c : SymbolicConfig q a)
    (N j m : Nat) : Prop where
  state : c.state=.inr (passState q a 0)
  leftArchive : (c.tape (c.head-1)).archive=.leftMark
  endArchive : (c.tape (c.head+(N : Int))).archive=.endMark
  interior : ∀ i : Nat, i<N →
    (c.tape (c.head+(i : Int))).archive≠.endMark ∧
    (c.tape (c.head+(i : Int))).archive≠.leftMark
  leftScratch : (c.tape (c.head-1)).scratch=.leftMark
  unary : ∀ i : Nat, i<j →
    (c.tape (c.head+(i : Int))).scratch=.value .unary
  blank : ∀ i : Nat, j≤i →
    (c.tape (c.head+(i : Int))).scratch=.value .blank
  live : markCount ((readCells c.tape c.head N).map Cell.live)=2^m
  room : j+m≤N

def passReturnEnd {q a : Nat} (c : SymbolicConfig q a)
    (N : Nat) (mode : ReturnMode) : SymbolicConfig q a :=
  markerMove (returnShift
    (markerMove (passSegmentEnd 0 (readCells c.tape c.head N) c)
      (.backTo mode) (-1)) N) (returnPhase mode) 1

theorem passReturnHead {q a : Nat} (c : SymbolicConfig q a)
    (N : Nat) (mode : ReturnMode)
    (state : c.state=.inr (passState q a 0)) :
    (passReturnEnd c N mode).head=c.head := by
  have h := (passSegment_geometry c 0 (readCells c.tape c.head N) state).2.1
  simp only [readCells_length] at h
  simp [passReturnEnd,markerMove,returnShift,h]
  omega

theorem passReturnArchive {q a : Nat} (c : SymbolicConfig q a)
    (N : Nat) (mode : ReturnMode) (i : Int) :
    ((passReturnEnd c N mode).tape i).archive=(c.tape i).archive :=
  passSegmentArchiveAt c 0 (readCells c.tape c.head N) i
    (readCells_reads c.tape c.head N)

theorem passReturnScratch {q a : Nat} (c : SymbolicConfig q a)
    (N : Nat) (mode : ReturnMode) (i : Int) :
    ((passReturnEnd c N mode).tape i).scratch=(c.tape i).scratch :=
  passSegmentScratchAt c 0 (readCells c.tape c.head N) i
    (readCells_reads c.tape c.head N)

theorem passReturnLive {q a : Nat} (c : SymbolicConfig q a)
    (N : Nat) (mode : ReturnMode)
    (state : c.state=.inr (passState q a 0)) :
    markCount ((readCells (passReturnEnd c N mode).tape
        (passReturnEnd c N mode).head N).map Cell.live)=
      markCount ((readCells c.tape c.head N).map Cell.live)/2 := by
  let ws := readCells c.tape c.head N
  let z := passSegmentEnd 0 ws c
  have rd := passSegmentMarked c 0 ws (readCells_reads c.tape c.head N)
  have len : (markCells 0 ws).length=N := by simp [markCells_length,ws,readCells_length]
  have eq := readCells_exact z.tape c.head (markCells 0 ws) rd
  rw [len] at eq
  rw [passReturnHead c N mode state]
  change markCount ((readCells z.tape c.head N).map Cell.live)=_
  rw [eq,markCells_live]
  simpa using halveMarks_count 0 (ws.map Cell.live)

def evenRoundEnd {q a : Nat} (c : SymbolicConfig q a)
    (N j : Nat) : SymbolicConfig q a :=
  markerMove (returnShift
    (scratchTurn (markerMove (passReturnEnd c N .appendUnary)
      .appendUnary (j : Int)) (.backTo .pass) (.value .unary)) j)
    (returnPhase .pass) 1

theorem evenRoundHead {q a : Nat} (c : SymbolicConfig q a)
    (N j : Nat) (state : c.state=.inr (passState q a 0)) :
    (evenRoundEnd c N j).head=c.head := by
  simp [evenRoundEnd,markerMove,returnShift,scratchTurn,passReturnHead c N .appendUnary state]
  omega

theorem evenRoundScratch {q a : Nat} (c : SymbolicConfig q a)
    (N j : Nat) (state : c.state=.inr (passState q a 0)) (i : Int) :
    ((evenRoundEnd c N j).tape i).scratch=
      if i=c.head+(j : Int) then .value .unary else (c.tape i).scratch := by
  have h := passReturnHead c N .appendUnary state
  by_cases e : i=c.head+(j : Int)
  · simp [evenRoundEnd,markerMove,returnShift,scratchTurn,h,e]
  · simp [evenRoundEnd,markerMove,returnShift,scratchTurn,h,e]
    exact passReturnScratch c N .appendUnary i

theorem evenRoundArchive {q a : Nat} (c : SymbolicConfig q a)
    (N j : Nat) (i : Int) :
    ((evenRoundEnd c N j).tape i).archive=(c.tape i).archive :=
  (scratchTurnArchive (markerMove (passReturnEnd c N .appendUnary)
    .appendUnary (j : Int)) (.backTo .pass) (.value .unary) i).trans
    (passReturnArchive c N .appendUnary i)

theorem evenRoundLive {q a : Nat} (c : SymbolicConfig q a)
    (N j : Nat) (state : c.state=.inr (passState q a 0)) :
    markCount ((readCells (evenRoundEnd c N j).tape
        (evenRoundEnd c N j).head N).map Cell.live)=
      markCount ((readCells c.tape c.head N).map Cell.live)/2 := by
  have h := readCells_map_congr Cell.live (evenRoundEnd c N j).tape
    (passReturnEnd c N .appendUnary).tape c.head N (by
      intro i
      simp [evenRoundEnd,markerMove,returnShift,scratchTurn]
      split <;> rfl)
  rw [evenRoundHead c N j state,h,← passReturnHead c N .appendUnary state]
  exact passReturnLive c N .appendUnary state

theorem evenRoundInvariant {q a : Nat} (c : SymbolicConfig q a)
    (N j m : Nat) (inv : InitPassInvariant c N j (m+1)) :
    InitPassInvariant (evenRoundEnd c N j) N (j+1) m := by
  have h := evenRoundHead c N j inv.state
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · rw [h,evenRoundArchive]; exact inv.leftArchive
  · rw [h,evenRoundArchive]; exact inv.endArchive
  · intro i hi; rw [h,evenRoundArchive]; exact inv.interior i hi
  · rw [h,evenRoundScratch c N j inv.state]
    simpa [show c.head-1≠c.head+(j : Int) by omega] using inv.leftScratch
  · intro i hi
    rw [h,evenRoundScratch c N j inv.state]
    by_cases e : i=j
    · simp [e]
    · have ne : c.head+(i : Int)≠c.head+(j : Int) := by omega
      rw [if_neg ne]
      exact inv.unary i (by omega)
  · intro i hi
    rw [h,evenRoundScratch c N j inv.state,if_neg (by omega)]
    exact inv.blank i (by omega)
  · rw [evenRoundLive c N j inv.state,inv.live,pow_succ]
    omega

theorem symbolicEvenRound {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (N j m fuel : Nat)
    (inv : InitPassInvariant c N j (m+1)) :
    symbolicRunFrom P x (evenPassClock N (j+1)+fuel) c =
      symbolicRunFrom P x fuel (evenRoundEnd c N j) := by
  let ws := readCells c.tape c.head N
  let z := passReturnEnd c N .appendUnary
  have len : ws.length=N := readCells_length _ _ _
  have inside : ∀ w∈ws,w.archive≠.endMark := by
    intro w hw
    obtain ⟨i,hi,e⟩ := readCells_member c.tape c.head N w hw
    rw [← e]; exact (inv.interior i hi).1
  have right : (c.tape (c.head+(ws.length : Int))).archive=.endMark := by
    rw [len]; exact inv.endArchive
  have noLeft : ∀ i : Nat,i<ws.length →
      (c.tape (c.head+(i : Int))).archive≠.leftMark := by
    intro i hi; exact (inv.interior i (by rw [len] at hi; exact hi)).2
  have count : markCount (ws.map Cell.live)=2^(m+1) := inv.live
  have positive : 2≤markCount (ws.map Cell.live) := by rw [count,pow_succ]; positivity
  have even : markCount (ws.map Cell.live)%2=0 := by rw [count,pow_succ]; omega
  have zh := passReturnHead c N .appendUnary inv.state
  have unary : ∀ i : Nat,i<j →
      (z.tape (z.head+(i : Int))).scratch=.value .unary := by
    intro i hi; rw [zh,passReturnScratch]; exact inv.unary i hi
  have blank : (z.tape (z.head+(j : Int))).scratch=.value .blank := by
    rw [zh,passReturnScratch]; exact inv.blank j (by omega)
  have left : (z.tape (z.head-1)).archive=.leftMark := by
    rw [zh,passReturnArchive]; exact inv.leftArchive
  have interior : ∀ i : Nat,i<j →
      (z.tape (z.head+(i : Int))).archive≠.leftMark := by
    intro i hi; rw [zh,passReturnArchive]; exact (inv.interior i (by have := inv.room; omega)).2
  rw [show evenPassClock N (j+1)+fuel=(2*ws.length+2)+(2*j+2+fuel) by
    rw [len]; unfold evenPassClock; omega]
  rw [symbolicEvenPassReturn P x c ws (2*j+2+fuel) inv.state
    (readCells_reads _ _ _) inside right inv.leftArchive noLeft positive even]
  change symbolicRunFrom P x (2*j+2+fuel) _=_
  rw [← show N=ws.length from len.symm]
  change symbolicRunFrom P x (2*j+2+fuel) z=_
  exact symbolicAppendUnaryReturn P x z j fuel rfl unary blank left interior

def remainingRoundClock (N j : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => evenPassClock N (j+1)+remainingRoundClock N (j+1) m

def remainingRounds {q a : Nat} (N j : Nat) :
    Nat → SymbolicConfig q a → SymbolicConfig q a
  | 0,c => c
  | m+1,c => remainingRounds N (j+1) m (evenRoundEnd c N j)

theorem symbolicRemainingRounds {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (N j m fuel : Nat)
    (inv : InitPassInvariant c N j m) :
    symbolicRunFrom P x (remainingRoundClock N j m+fuel) c =
      symbolicRunFrom P x fuel (remainingRounds N j m c) ∧
    InitPassInvariant (remainingRounds N j m c) N (j+m) 0 := by
  induction m generalizing c j with
  | zero => simpa [remainingRoundClock,remainingRounds] using
      (And.intro (rfl : symbolicRunFrom P x fuel c=symbolicRunFrom P x fuel c) inv)
  | succ m ih =>
    have next := evenRoundInvariant c N j m inv
    obtain ⟨run,ready⟩ := ih (evenRoundEnd c N j) (j+1) next
    refine ⟨?_,?_⟩
    · simp only [remainingRoundClock,remainingRounds,Nat.add_assoc]
      rw [symbolicEvenRound P x c N j m
        (remainingRoundClock N (j+1) m+fuel) inv]
      exact run
    · simpa [remainingRounds,Nat.add_assoc,Nat.add_comm m 1] using ready

#print axioms symbolicEvenRound
#print axioms evenRoundInvariant
#print axioms symbolicRemainingRounds


-- The original archive load supplies the induction base, rather than
-- assuming a prebuilt live word or a unary counter.
theorem archiveReadyReadout {q a n : Nat} (x : Table n) :
    let c := archiveReady (q:=q) (a:=a) x
    c.head=1 ∧ c.cursor=2^n ∧
    c.tape 0=⟨.leftMark,false,.leftMark⟩ ∧
    c.tape (1+(2^n : Nat))=⟨.endMark,false,.value .blank⟩ ∧
    (∀ i : Nat, i<2^n →
      c.tape (1+(i : Int))=
        ⟨if (inputAt x i).val=0 then .zero else .one,true,.value .blank⟩) ∧
    (∀ i : Int, 1+(2^n : Nat)<i → c.tape i=blankCell a) := by
  let start := archiveStartEnd (symbolicInitial q a)
  let z := archiveLoaded (q:=q) (a:=a) x
  let c := archiveReady (q:=q) (a:=a) x
  have g := archiveIngestGeometry x start (2^n)
  have zh : z.head=1+(2^n : Nat) := g.1
  have zc : z.cursor=2^n := g.2.1
  have tape : ∀ i : Int, c.tape i=
      if i=z.head then ⟨.endMark,false,.value .blank⟩ else z.tape i := by
    intro i; rfl
  refine ⟨?_,zc,?_,?_,?_,?_⟩
  · change z.head-1-(2^n : Nat)+1=1
    rw [zh]; omega
  · rw [tape,if_neg (by rw [zh]; omega)]
    rw [g.2.2 0 (Or.inl (by decide))]
    rfl
  · rw [tape,← zh,if_pos rfl]
  · intro i hi
    rw [tape,if_neg (by rw [zh]; omega)]
    have h := archiveIngestReadout x start (2^n) i hi
    exact h
  · intro i hi
    rw [tape,if_neg (by rw [zh]; omega)]
    rw [g.2.2 i (Or.inr (by change 1+(2^n : Nat)≤i; omega))]
    simp [start,archiveStartEnd,symbolicInitial,show i≠0 by omega]

theorem readCells_allLive {a : Nat} (t : Int → Cell a) (h : Int) (N : Nat)
    (live : ∀ i : Nat,i<N → (t (h+(i : Int))).live=true) :
    markCount ((readCells t h N).map Cell.live)=N := by
  induction N generalizing h with
  | zero => rfl
  | succ N ih =>
    have first : (t h).live=true := by simpa using live 0 (by omega)
    have rest : ∀ i : Nat,i<N → (t (h+1+(i : Int))).live=true := by
      intro i hi
      rw [show h+1+(i : Int)=h+((i+1 : Nat) : Int) by omega]
      exact live (i+1) (by omega)
    simp [readCells,markCount,first,ih (h+1) rest]

theorem archiveReadyInvariant {q a n : Nat} (x : Table n) :
    InitPassInvariant (archiveReady (q:=q) (a:=a) x) (2^n) 0 n := by
  let c := archiveReady (q:=q) (a:=a) x
  obtain ⟨head,cursor,left,right,inside,outside⟩ := archiveReadyReadout (q:=q) (a:=a) x
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [head]; norm_num; rw [left]
  · rw [head,right]
  · intro i hi; rw [head,inside i hi]; split <;> simp
  · rw [head]; norm_num; rw [left]
  · intro i hi; omega
  · intro i hi
    rw [head]
    rcases lt_trichotomy i (2^n) with less|eq|greater
    · rw [inside i less]
    · subst i; rw [right]
    · rw [outside _ (by omega)]; rfl
  · apply readCells_allLive
    intro i hi; rw [head,inside i hi]
  · simp only [zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have h : 0<2^n := by positivity
      omega

def initFinishEnd {q a : Nat} (c : SymbolicConfig q a) (N j : Nat) :
    SymbolicConfig q a :=
  markerMove
    (markerMove
      (scratchTurn (markerMove (passReturnEnd c N .initEnd) .initEnd (j : Int))
        (.seekL true) .rightMark) (.seekL true) (-(j : Int))) .init 1

theorem symbolicFinalInitRound {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (N j fuel : Nat)
    (inv : InitPassInvariant c N j 0) :
    symbolicRunFrom P x (finalPassClock N j+fuel) c =
      symbolicRunFrom P x fuel (initFinishEnd c N j) := by
  let ws := readCells c.tape c.head N
  let z := passReturnEnd c N .initEnd
  have len : ws.length=N := readCells_length _ _ _
  have inside : ∀ w∈ws,w.archive≠.endMark := by
    intro w hw
    obtain ⟨i,hi,e⟩ := readCells_member c.tape c.head N w hw
    rw [← e]; exact (inv.interior i hi).1
  have right : (c.tape (c.head+(ws.length : Int))).archive=.endMark := by
    rw [len]; exact inv.endArchive
  have noLeft : ∀ i : Nat,i<ws.length →
      (c.tape (c.head+(i : Int))).archive≠.leftMark := by
    intro i hi; exact (inv.interior i (by rw [len] at hi; exact hi)).2
  have single : markCount (ws.map Cell.live)=1 := by simpa using inv.live
  have zh := passReturnHead c N .initEnd inv.state
  have unary : ∀ i : Nat,i<j →
      (z.tape (z.head+(i : Int))).scratch=.value .unary := by
    intro i hi; rw [zh,passReturnScratch]; exact inv.unary i hi
  have blank : (z.tape (z.head+(j : Int))).scratch=.value .blank := by
    rw [zh,passReturnScratch]; exact inv.blank j (by omega)
  have left : (z.tape (z.head-1)).scratch=.leftMark := by
    rw [zh,passReturnScratch]; exact inv.leftScratch
  rw [show finalPassClock N j+fuel=2*ws.length+2+(2*j+2+fuel) by
    rw [len]; unfold finalPassClock; omega]
  rw [symbolicSingletonPassReturn P x c ws (2*j+2+fuel) inv.state
    (readCells_reads _ _ _) inside right inv.leftArchive noLeft single]
  rw [len]
  exact symbolicInitEndSeek P x z j fuel rfl unary blank left

theorem remainingRoundClock_closed (N j m : Nat) :
    remainingRoundClock N j m=m*(2*N+2)+2*j*m+m*(m+1) := by
  induction m generalizing j with
  | zero => simp [remainingRoundClock]
  | succ m ih => rw [remainingRoundClock,ih]; unfold evenPassClock; ring

-- All actual archive initialization phases in one source-written
-- numeric continuation theorem at the pre-existing closed clock.
def archiveInitialized {q a n : Nat} (x : Table n) : SymbolicConfig q a :=
  initFinishEnd (remainingRounds (2^n) 0 n (archiveReady x)) (2^n) n

theorem symbolicArchiveInitializeAll {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (fuel : Nat) :
    symbolicRunFrom P x (((2*n+4)*2^n+n*n+5*n+7)+fuel) (symbolicInitial q a) =
      symbolicRunFrom P x fuel (archiveInitialized x) := by
  let N := 2^n
  let c := archiveReady (q:=q) (a:=a) x
  let z := remainingRounds N 0 n c
  have initial := archiveReadyInvariant (q:=q) (a:=a) x
  have rounds := symbolicRemainingRounds P x c N 0 n (finalPassClock N n+fuel) initial
  have final : InitPassInvariant z N n 0 := by simpa using rounds.2
  have clock : (2*n+4)*N+n*n+5*n+7 =
      2*N+3+remainingRoundClock N 0 n+finalPassClock N n := by
    rw [remainingRoundClock_closed]; unfold finalPassClock; ring
  rw [clock,show 2*N+3+remainingRoundClock N 0 n+finalPassClock N n+fuel=
    (2*N+3)+(remainingRoundClock N 0 n+(finalPassClock N n+fuel)) by omega]
  rw [symbolicInitialArchive P x _,rounds.1]
  exact symbolicFinalInitRound P x z N n fuel final

theorem numericArchiveInitializeAll {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (fuel : Nat) :
    run (compile P) (((2*n+4)*2^n+n*n+5*n+7)+fuel) x =
      runFrom (compile P) x fuel (encodeConfig P (archiveInitialized x)) := by
  unfold run
  rw [← encodeInitial P,encodeRunFrom,encodeRunFrom]
  exact symbolicArchiveInitializeAll P x fuel

#print axioms archiveReadyInvariant
#print axioms symbolicArchiveInitializeAll
#print axioms numericArchiveInitializeAll


/-! §58: fixed finite local program for the actual standard zero-gate
language, not a finite truth-table inventory. Data holds a surviving
projection bit and the current little-endian address bit. -/
def projectionData (alive address : Bool) : Fin 4 :=
  if alive then (if address then 3 else 2) else (if address then 1 else 0)

def projectionAlive (v : Fin 4) : Bool := decide (2≤v.val)
def projectionAddress (v : Fin 4) : Bool := decide (v.val%2=1)
def projectionState (carry seen : Bool) : Fin 5 :=
  if carry then (if seen then 4 else 3) else (if seen then 2 else 1)

def projectionNext (carry seen alive address incoming : Bool) :
    Fin 5 × Fin 4 :=
  let a := alive && decide (address=incoming)
  (projectionState (carry && address) (seen || a),
    projectionData a (xor address carry))

def projectionDelta (q : Fin 5) (s : Payload 4) (b : Fin 3) :
    Sum Bool (Fin 5) × Payload 4 × Move :=
  if q.val=0 then
    match s with
    | .unary => (.inr 0,.data (projectionData true false),.right)
    | .blank => (.inl true,.blank,.stay)
    | _ => (.inl false,s,.stay)
  else
    let carry := decide (3≤q.val)
    let seen := decide (q.val=2 ∨ q.val=4)
    match s with
    | .blank => (.inl seen,.blank,.stay)
    | .unary => (.inl false,s,.stay)
    | .data v =>
      if b.val=2 then (.inl false,s,.stay) else
      let (next,write) := projectionNext carry seen (projectionAlive v)
        (projectionAddress v) (decide (b.val=1))
      (.inr next,.data write,.right)

def projectionProgram : LocalProgram 5 4 :=
  ⟨0,projectionState true false,projectionDelta⟩

theorem projectionData_exact (a v : Bool) :
    projectionAlive (projectionData a v)=a ∧
      projectionAddress (projectionData a v)=v := by
  cases a <;> cases v <;> decide

theorem projectionLocalUpdate (carry seen alive address incoming : Bool) :
    projectionProgram.delta (projectionState carry seen)
      (.data (projectionData alive address)) (if incoming then 1 else 0) =
    (.inr (projectionNext carry seen alive address incoming).1,
      .data (projectionNext carry seen alive address incoming).2,.right) := by
  cases carry <;> cases seen <;> cases alive <;> cases address <;>
    cases incoming <;> rfl

theorem projectionLocalFinish (carry seen : Bool) (b : Fin 3) :
    projectionProgram.delta (projectionState carry seen) .blank b =
      (.inl seen,.blank,.stay) := by
  cases carry <;> cases seen <;> rfl

theorem projectionLocalInit :
    projectionProgram.delta projectionProgram.init .unary 2 =
      (.inr 0,.data (projectionData true false),.right) := rfl

-- Pure survivor semantics for the actual zero-gate prefix. The
-- incrementing address track is separate from these survivor bits.
def projectionSurvives {n : Nat} (x : Table n) (k : Nat) (i : Fin n) : Prop :=
  ∀ j : Fin (2^n), j.val<k → Nat.testBit j.val i.val=x j

theorem projectionSurvives_succ {n : Nat} (x : Table n)
    (k : Fin (2^n)) (i : Fin n) :
    projectionSurvives x (k.val+1) i ↔
      projectionSurvives x k.val i ∧ Nat.testBit k.val i.val=x k := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h k (by omega)⟩
  · rintro ⟨old,bit⟩ j hj
    by_cases lt : j.val<k.val
    · exact old j lt
    · have eq : j=k := Fin.ext (by omega)
      simpa [eq] using bit

-- Growth is two physical transitions before retrying the same
-- finite local state on a formerly implicit blank cell.
def growEnd {q a : Nat} (c : SymbolicConfig q a)
    (p : Fin q) (b : Fin 3) : SymbolicConfig q a :=
  scratchWriteMove
    (scratchWriteMove c (.grow p b) (.value .blank) 1)
    (.sub p b) .rightMark (-1)

theorem symbolicGrowRetry {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) (c : SymbolicConfig q a) (p : Fin q) (b : Fin 3)
    (fuel : Nat) (state : c.state=.inr (.sub p b))
    (right : (c.tape c.head).scratch=.rightMark) :
    symbolicRunFrom P x (2+fuel) c =
      symbolicRunFrom P x fuel (growEnd c p b) := by
  rw [show 2+fuel=fuel+1+1 by omega]
  simp [symbolicRunFrom,state,symbolicAdvance,localStep,right,
    growEnd,scratchWriteMove,sub_eq_add_neg]
  congr 1 <;> omega

theorem growEndGeometry {q a : Nat} (c : SymbolicConfig q a)
    (p : Fin q) (b : Fin 3) :
    (growEnd c p b).head=c.head ∧
    (growEnd c p b).cursor=c.cursor ∧
    (growEnd c p b).state=.inr (.sub p b) ∧
    ((growEnd c p b).tape c.head).scratch=.value .blank ∧
    ((growEnd c p b).tape (c.head+1)).scratch=.rightMark ∧
    (∀ i, ((growEnd c p b).tape i).archive=(c.tape i).archive) := by
  have ne : c.head≠c.head+1 := by omega
  refine ⟨?_,rfl,rfl,?_,?_,?_⟩
  · simp [growEnd,scratchWriteMove]; omega
  · simp [growEnd,scratchWriteMove,ne]
  · simp [growEnd,scratchWriteMove]
  · intro i
    exact (scratchWriteArchive
      (scratchWriteMove c (.grow p b) (.value .blank) 1)
        (.sub p b) .rightMark (-1) i).trans
      (scratchWriteArchive c (.grow p b) (.value .blank) 1 i)

#print axioms projectionLocalUpdate
#print axioms projectionSurvives_succ
#print axioms symbolicGrowRetry
#print axioms growEndGeometry


-- Full actual archive initialization readout: no caller supplies the
-- unary parameter word. The following joins the phase clock to its ABI.
theorem remainingRoundsHead {q a : Nat} (c : SymbolicConfig q a)
    (N j m : Nat) (inv : InitPassInvariant c N j m) :
    (remainingRounds N j m c).head=c.head := by
  induction m generalizing c j with
  | zero => rfl
  | succ m ih =>
    exact (ih (evenRoundEnd c N j) (j+1)
      (evenRoundInvariant c N j m inv)).trans (evenRoundHead c N j inv.state)

theorem remainingRoundsArchive {q a : Nat} (c : SymbolicConfig q a)
    (N j m : Nat) (i : Int) :
    ((remainingRounds N j m c).tape i).archive=(c.tape i).archive := by
  induction m generalizing c j with
  | zero => rfl
  | succ m ih =>
    exact (ih (evenRoundEnd c N j) (j+1)).trans (evenRoundArchive c N j i)

theorem initFinishHead {q a : Nat} (c : SymbolicConfig q a)
    (N j : Nat) (inv : InitPassInvariant c N j 0) :
    (initFinishEnd c N j).head=c.head := by
  simp [initFinishEnd,markerMove,scratchTurn,passReturnHead c N .initEnd inv.state]
  omega

theorem initFinishScratch {q a : Nat} (c : SymbolicConfig q a)
    (N j : Nat) (inv : InitPassInvariant c N j 0) (i : Int) :
    ((initFinishEnd c N j).tape i).scratch=
      if i=c.head+(j : Int) then .rightMark else (c.tape i).scratch := by
  have h := passReturnHead c N .initEnd inv.state
  by_cases e : i=c.head+(j : Int)
  · simp [initFinishEnd,markerMove,scratchTurn,h,e]
  · simp [initFinishEnd,markerMove,scratchTurn,h,e]
    exact passReturnScratch c N .initEnd i

theorem initFinishArchive {q a : Nat} (c : SymbolicConfig q a)
    (N j : Nat) (i : Int) :
    ((initFinishEnd c N j).tape i).archive=(c.tape i).archive :=
  (scratchTurnArchive (markerMove (passReturnEnd c N .initEnd)
    .initEnd (j : Int)) (.seekL true) .rightMark i).trans
    (passReturnArchive c N .initEnd i)

theorem archiveInitializedABI {q a n : Nat} (P : LocalProgram q a)
    (x : Table n) :
    let c := archiveInitialized (q:=q) (a:=a) x
    c.state=.inr .init ∧ c.head=1 ∧
    (c.tape 0).scratch=.leftMark ∧
    (∀ i : Nat,i<n → (c.tape (1+(i : Int))).scratch=.value .unary) ∧
    (c.tape (1+(n : Int))).scratch=.rightMark ∧
    (∀ i : Nat,n<i → (c.tape (1+(i : Int))).scratch=.value .blank) ∧
    (∀ i : Int,(c.tape i).archive=((archiveReady (q:=q) (a:=a) x).tape i).archive) := by
  let d := archiveReady (q:=q) (a:=a) x
  let z := remainingRounds (2^n) 0 n d
  let c := initFinishEnd z (2^n) n
  have inv := archiveReadyInvariant (q:=q) (a:=a) x
  have final : InitPassInvariant z (2^n) n 0 := by
    simpa using (symbolicRemainingRounds P x d (2^n) 0 n 0 inv).2
  have head : z.head=1 :=
    (remainingRoundsHead d (2^n) 0 n inv).trans
      (archiveReadyReadout (q:=q) (a:=a) x).1
  refine ⟨rfl,(initFinishHead z (2^n) n final).trans head,?_,?_,?_,?_,?_⟩
  · rw [initFinishScratch z (2^n) n final,if_neg (by rw [head]; omega)]
    simpa [head] using final.leftScratch
  · intro i hi
    rw [initFinishScratch z (2^n) n final,if_neg (by rw [head]; omega)]
    simpa [head] using final.unary i hi
  · rw [initFinishScratch z (2^n) n final,head,if_pos rfl]
  · intro i hi
    rw [initFinishScratch z (2^n) n final,if_neg (by rw [head]; omega)]
    simpa [head] using final.blank i (by omega)
  · intro i
    exact (initFinishArchive z (2^n) n i).trans
      (remainingRoundsArchive d (2^n) 0 n i)

-- A halted physical result remains the same at any larger clock.
theorem machineRunWidenFrom {n : Nat} (M : Machine) (x : Table n)
    (c : Config M) (k l : Nat) (b : Bool)
    (fits : k≤l) (done : runFrom M x k c=some b) :
    runFrom M x l c=some b := by
  induction k generalizing c l with
  | zero =>
    cases hs : c.state with
    | inl z =>
      cases l <;> simpa [runFrom,hs] using done
    | inr q => simp [runFrom,hs] at done
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      cases hs : c.state with
      | inl z => simpa [runFrom,hs] using done
      | inr q =>
        simp only [runFrom,hs] at done ⊢
        exact ih (advance M x c q) l (by omega) done

-- Actual fixed-program upper receipt, with all work charged, supplies
-- the original calibrated CorrectTail. There is no abstract call
-- to the high-level merge oracle at the final physical clock.
theorem calibratedLocalUpper {q a : Nat} (P : LocalProgram q a)
    (b d c L : Nat) (hb : 0<b) (hc : 0<c) (small : 100*d≤b)
    (upper : ∀ n, L≤n → ∀ x : Table n,
      ∃ (s T work : Nat) (answer : Bool),
        n+1≤s ∧ s^b≤2^n ∧ 2^n<(s+1)^b ∧
        T^100≤(c*2^d)^100*2^(101*n) ∧
        (c*2^d)^100*2^(101*n)<(T+1)^100 ∧
        work≤c*2^n*(n+s+1)^d ∧
        run (compile P) work x=some answer ∧
        (answer=true ↔ Low n s x)) :
    CorrectTail ((1 : ℝ)/(b : ℝ)) (compile P) (c*2^d) L := by
  intro n hn x fail
  obtain ⟨s,T,work,answer,hs,sl,sh,tl,th,w,done,correct⟩ := upper n hn x
  have pow := calibratedWorkPower n s d b c work (by omega) hs small sl w
  have fits := powerBoundFitsClock work (c*2^d) n T pow th
  have result : run (compile P) T x=some answer :=
    machineRunWidenFrom (compile P) x (initial (compile P)) work T answer fits done
  have ff := (rationalFailureExact 1 b n s T (c*2^d) hb
    (by simpa using sl) (by simpa using sh) tl th (compile P) x).mp
      (by simpa using fail)
  rw [result] at ff
  cases answer with
  | false =>
    have contradiction := correct.mpr ff
    contradiction
  | true => exact ff (correct.mp rfl)

#print axioms archiveInitializedABI
#print axioms machineRunWidenFrom
#print axioms calibratedLocalUpper

end ArchiveCompiler



/-! §59: selector-bit recovery on the retained compact quantified
merge. The decision receiver is an explicit premise, not a free
physical oracle. The output is a circuit for the ORIGINAL MergeFits. -/
section QuantifiedSelectorMerge

def selectorExtendible (P : List Bool → Prop) (p : List Bool) (r : Nat) : Prop :=
  ∃ tail : List Bool, tail.length=r ∧ P (p++tail)

def selectSuffix (query : List Bool → Nat → Bool) (p : List Bool) :
    Nat → List Bool
  | 0 => p
  | r+1 =>
    let b := !(query (p++[false]) r)
    selectSuffix query (p++[b]) r

theorem selectSuffix_length (query : List Bool → Nat → Bool)
    (p : List Bool) (r : Nat) :
    (selectSuffix query p r).length=p.length+r := by
  induction r generalizing p with
  | zero => simp [selectSuffix]
  | succ r ih =>
    simp only [selectSuffix]
    rw [ih]
    simp
    omega

theorem selectSuffix_exact (P : List Bool → Prop)
    (query : List Bool → Nat → Bool)
    (exactQuery : ∀ p r, query p r=true ↔ selectorExtendible P p r)
    (p : List Bool) (r : Nat) (inh : selectorExtendible P p r) :
    P (selectSuffix query p r) := by
  induction r generalizing p with
  | zero =>
    obtain ⟨tail,hlen,ht⟩ := inh
    have e : tail=[] := List.length_eq_zero.mp hlen
    simpa [e,selectSuffix] using ht
  | succ r ih =>
    by_cases yes : query (p++[false]) r=true
    · simpa [selectSuffix,yes] using
        ih (p++[false]) ((exactQuery _ _).mp yes)
    · have no : ¬ selectorExtendible P (p++[false]) r :=
        fun h => yes ((exactQuery _ _).mpr h)
      obtain ⟨tail,hlen,hP⟩ := inh
      cases tail with
      | nil => simp at hlen
      | cons b bs =>
        have len : bs.length=r := by simpa using hlen
        cases b with
        | false =>
          exact False.elim (no ⟨bs,len,by simpa [List.append_assoc] using hP⟩)
        | true =>
          have h : selectorExtendible P (p++[true]) r :=
            ⟨bs,len,by simpa [List.append_assoc] using hP⟩
          have q : query (p++[false]) r=false := by
            cases e : query (p++[false]) r <;> simp_all
          simpa [selectSuffix,q] using ih (p++[true]) h

-- One initial existence decision, followed by one per selector bit.
-- This is a call count, NOT a bound on the decision computation.
def selectorDecisionCalls : Nat → Nat
  | 0 => 0
  | r+1 => 1+selectorDecisionCalls r

theorem selectorDecisionCalls_exact (r : Nat) :
    selectorDecisionCalls r=r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [selectorDecisionCalls,ih,Nat.add_comm]

def mergeBySelectors {n : Nat} (s : Nat)
    (width : Nat) (decode : List Bool → Circuit)
    (query : Circuit → Fin (2^n) → Bool → List Bool → Nat → Bool) :
    MergeProcedure n :=
  fun old k b =>
    if query old k b [] width then
      some (decode (selectSuffix (query old k b) [] width))
    else none

theorem mergeBySelectors_exact {n : Nat} (s width : Nat)
    (decode : List Bool → Circuit)
    (coverage : ∀ C : Circuit, legalStandard n C=true → C.gates.length≤s →
      ∃ bits : List Bool, bits.length=width ∧
        legalStandard n (decode bits)=true ∧ (decode bits).gates.length≤s ∧
        ∀ i : Fin (2^n), evalStandard n (decode bits) i.val=evalStandard n C i.val)
    (query : Circuit → Fin (2^n) → Bool → List Bool → Nat → Bool)
    (exactQuery : ∀ old k b p r,
      query old k b p r=true ↔
        selectorExtendible (fun bits => MergeFits s old k b (decode bits)) p r) :
    mergeProcedureExact s (mergeBySelectors s width decode query) := by
  intro old k b
  by_cases h : query old k b [] width=true
  · simp only [mergeBySelectors,h,if_true]
    exact selectSuffix_exact _ (query old k b) (exactQuery old k b)
      [] width ((exactQuery old k b [] width).mp h)
  · have q : query old k b [] width=false := by
      cases e : query old k b [] width <;> simp_all
    simp only [mergeBySelectors,q,Bool.false_eq_true,if_false]
    rintro ⟨C,hC⟩
    obtain ⟨bits,len,legal,cap,eq⟩ := coverage C hC.1 hC.2.1
    apply h
    apply (exactQuery old k b [] width).mpr
    refine ⟨bits,len,?_⟩
    simp only [List.nil_append]
    exact ⟨legal,cap,fun i hi => (eq i).trans (hC.2.2.1 i hi),
      (eq k).trans hC.2.2.2⟩

end QuantifiedSelectorMerge

#print axioms selectSuffix_exact
#print axioms mergeBySelectors_exact


/-! §60: the exact inner negative is equivalent to the required
universal prefix agreement. An ordinary bounded rejecting run,
not timeout, is the receiver. This is the semantic seam of the
actual selector-pinned Cook input and outer tableau. -/
section NestedDecision

def PrefixMismatch {n : Nat} (old candidate : Circuit) (k : Fin (2^n)) : Prop :=
  ∃ i : Fin (2^n), i.val<k.val ∧
    evalStandard n candidate i.val ≠ evalStandard n old i.val

theorem noMismatch_iff_agree {n : Nat} (old candidate : Circuit)
    (k : Fin (2^n)) :
    ¬ PrefixMismatch old candidate k ↔
    ∀ i : Fin (2^n), i.val<k.val →
      evalStandard n candidate i.val=evalStandard n old i.val := by
  classical
  constructor
  · intro no i hi
    by_contra ne
    exact no ⟨i,hi,ne⟩
  · rintro agree ⟨i,hi,ne⟩
    exact ne (agree i hi)

theorem mergeFits_innerNegative {n : Nat} (s : Nat)
    (old candidate : Circuit) (k : Fin (2^n)) (b : Bool)
    (inner : Bool)
    (exactInner : inner=true ↔ PrefixMismatch old candidate k) :
    MergeFits s old k b candidate ↔
    legalStandard n candidate=true ∧ candidate.gates.length≤s ∧
      evalStandard n candidate k.val=b ∧ inner=false := by
  have neg : inner=false ↔ ¬ PrefixMismatch old candidate k := by
    cases inner <;> simp_all
  rw [neg,noMismatch_iff_agree]
  simp only [MergeFits]
  tauto

theorem nestedSelectorExact {n : Nat} (s : Nat) (decode : List Bool → Circuit)
    (old : Circuit) (k : Fin (2^n)) (b : Bool)
    (inner : List Bool → Bool)
    (innerExact : ∀ u, inner u=true ↔ PrefixMismatch old (decode u) k)
    (p : List Bool) (r : Nat) :
    selectorExtendible (fun u => MergeFits s old k b (decode u)) p r ↔
      ∃ tail : List Bool, tail.length=r ∧
        legalStandard n (decode (p++tail))=true ∧
        (decode (p++tail)).gates.length≤s ∧
        evalStandard n (decode (p++tail)) k.val=b ∧ inner (p++tail)=false := by
  constructor
  · rintro ⟨tail,len,h⟩
    exact ⟨tail,len,(mergeFits_innerNegative s old (decode (p++tail)) k b
      (inner (p++tail)) (innerExact _)).mp h⟩
  · rintro ⟨tail,len,h⟩
    exact ⟨tail,len,(mergeFits_innerNegative s old (decode (p++tail)) k b
      (inner (p++tail)) (innerExact _)).mpr h⟩

-- A compiler for bounded actual execution supplies this equality.
-- If it only proves sound rejection, a negative outer result is
-- insufficient. Inner totality at the SAME clock is essential.
theorem nestedBoundedExact {n : Nat} (s : Nat) (decode : List Bool → Circuit)
    (old : Circuit) (k : Fin (2^n)) (b : Bool)
    (execute : List Bool → Option Bool)
    (total : ∀ u, ∃ v : Bool, execute u=some v)
    (sound : ∀ u v, execute u=some v →
      (v=true ↔ PrefixMismatch old (decode u) k))
    (p : List Bool) (r : Nat) :
    selectorExtendible (fun u => MergeFits s old k b (decode u)) p r ↔
      ∃ tail : List Bool, tail.length=r ∧
        legalStandard n (decode (p++tail))=true ∧
        (decode (p++tail)).gates.length≤s ∧
        evalStandard n (decode (p++tail)) k.val=b ∧
        execute (p++tail)=some false := by
  constructor
  · rintro ⟨tail,len,legal,cap,agree,bit⟩
    obtain ⟨v,hv⟩ := total (p++tail)
    have no : ¬ PrefixMismatch old (decode (p++tail)) k :=
      (noMismatch_iff_agree _ _ _).mpr agree
    have vf : v=false := by
      cases v with
      | false => rfl
      | true => exact False.elim (no ((sound _ _ hv).mp rfl))
    exact ⟨tail,len,legal,cap,bit,vf ▸ hv⟩
  · rintro ⟨tail,len,legal,cap,bit,hr⟩
    have no : ¬ PrefixMismatch old (decode (p++tail)) k := by
      intro bad
      have impossible := (sound _ _ hr).mpr bad
      contradiction
    exact ⟨tail,len,legal,cap,(noMismatch_iff_agree _ _ _).mp no,bit⟩

end NestedDecision

#print axioms noMismatch_iff_agree
#print axioms nestedSelectorExact
#print axioms nestedBoundedExact


/-! §61: signed physical folding and the size-only local call envelope.
This proves the carrier/read-write algebra, not the entire finite
control induction for the physical encoder, odometer and simulator. -/
namespace FoldedStandard

structure Tape (A : Type) where
  home : A
  pair : Nat → A × A

def fold {A : Type} (t : Int → A) : Tape A :=
  ⟨t 0,fun i => (t (Int.ofNat (i+1)),t (Int.negSucc i))⟩

def read {A : Type} (t : Tape A) : Int → A
  | .ofNat 0 => t.home
  | .ofNat (i+1) => (t.pair i).1
  | .negSucc i => (t.pair i).2

theorem read_fold {A : Type} (t : Int → A) (i : Int) :
    read (fold t) i=t i := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem fold_read {A : Type} (t : Tape A) :
    fold (read t)=t := by
  cases t
  rfl

def write {A : Type} (t : Tape A) (i : Int) (v : A) : Tape A :=
  match i with
  | .ofNat 0 => {t with home:=v}
  | .ofNat (j+1) => {t with pair:=fun k =>
      if k=j then (v,(t.pair k).2) else t.pair k}
  | .negSucc j => {t with pair:=fun k =>
      if k=j then ((t.pair k).1,v) else t.pair k}

theorem read_write {A : Type} (t : Tape A) (i j : Int) (v : A) :
    read (write t i v) j=if j=i then v else read t j := by
  cases i with
  | ofNat i =>
    cases i with
    | zero =>
      cases j with
      | ofNat j => cases j <;> simp [read,write]
      | negSucc j => simp [read,write]
    | succ i =>
      cases j with
      | ofNat j =>
        cases j with
        | zero => simp [read,write]
        | succ j => by_cases e : j=i <;> simp [read,write,e]
      | negSucc j => by_cases e : j=i <;> simp [read,write,e]
  | negSucc i =>
    cases j with
    | ofNat j =>
      cases j with
      | zero => simp [read,write]
      | succ j => by_cases e : j=i <;> simp [read,write,e]
    | negSucc j => by_cases e : j=i <;> simp [read,write,e]

theorem write_fold {A : Type} (t : Int → A) (i : Int) (v : A) :
    read (write (fold t) i v) = fun j => if j=i then v else t j := by
  funext j
  rw [read_write,read_fold]

-- Paired tape cells are a bounded factor in physical alphabet size:
-- origin (a symbols × head bit), away (two a symbols × three head
-- markers × three clock markers), and one implicit blank.
def scratchAlphabet (a : Nat) : Nat := 2*a+9*a*a+1

def callClock (c d L : Nat) : Nat := c*(L+1)^d

theorem callSpanBound (c d L : Nat) :
    L+callClock c d L+1 ≤ (c+1)*(L+1)^(d+1) := by
  let b:=L+1
  let p:=b^d
  have hb : 1≤b := by dsimp [b]; omega
  have hp : 1≤p := by
    dsimp [p,b]
    positivity
  have h₁ : b≤b*p := by
    simpa using Nat.mul_le_mul_left b hp
  have h₂ : p≤b*p := by
    simpa using Nat.mul_le_mul_right p hb
  have h₃ := Nat.mul_le_mul_left c h₂
  change L+c*p+1 ≤ (c+1)*b^(d+1)
  rw [pow_succ]
  change L+c*p+1 ≤ (c+1)*(p*b)
  calc
    L+c*p+1 = b+c*p := by dsimp [b]; omega
    _ ≤ b*p+c*(b*p) := Nat.add_le_add h₁ h₃
    _ = (c+1)*(p*b) := by ring

-- The implementation has a quadratic envelope in prepared frame
-- size plus the exact clock. This algebra absorbs that envelope
-- into a polynomial of the original serialized input length.
theorem quadraticCallEnvelope (c d L K W : Nat)
    (fits : W≤K*(L+callClock c d L+1)^2) :
    W≤(K*(c+1)^2)*(L+1)^(2*(d+1)) := by
  let a:=L+callClock c d L+1
  let b:=(c+1)*(L+1)^(d+1)
  have h : a≤b := callSpanBound c d L
  have sq : a^2≤b^2 := by
    simpa [pow_two] using Nat.mul_le_mul h h
  calc
    W≤K*a^2 := fits
    _≤K*b^2 := Nat.mul_le_mul_left K sq
    _=(K*(c+1)^2)*(L+1)^(2*(d+1)) := by
      dsimp [b]
      rw [mul_pow,← pow_mul]
      rw [Nat.mul_comm (d+1) 2]
      ring

end FoldedStandard

#print axioms FoldedStandard.read_write
#print axioms FoldedStandard.callSpanBound
#print axioms FoldedStandard.quadraticCallEnvelope

end MCSP

#print axioms tailDual
#print axioms constructiveDual
#print axioms canonicalDual
#print axioms MCSP.hittingDual
#print axioms MCSP.H_to_S
end PNPTerminalConsumerLeaves


/-! §77: direct source accounting for the existing one-defect reverse
reduction. No new SAT grammar; no oracle or polynomial compiler
inhabitant manufactured. Original ordered CNF and debtCNF reused. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain

def debtSource (F : Source) : Source := ⟨F.1+1,debtCNF F.2⟩

private theorem debtClauseSum {n : Nat} (F : CNF n) :
    ((F.map debtClause).map (fun c => 1+c.length)).sum =
      (F.map (fun c => 1+c.length)).sum + F.length := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,
      debtClause,List.length_map] at *
    omega

theorem debtSource_grade (F : Source) :
    grade (debtSource F) = grade F + F.2.length + 3 := by
  rcases F with ⟨n,F⟩
  change n+1+(2+((F.map debtClause).map (fun c => 1+c.length)).sum) =
    n+(F.map (fun c => 1+c.length)).sum+F.length+3
  rw [debtClauseSum]
  omega

private theorem clauseCount_le_gradeSum {n : Nat} (F : CNF n) :
    F.length ≤ (F.map (fun c => 1+c.length)).sum := by
  induction F with
  | nil => decide
  | cons c F ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem debtSource_grade_bounds (F : Source) :
    grade F ≤ grade (debtSource F) ∧
      grade (debtSource F) ≤ 2*grade F+3 := by
  rw [debtSource_grade]
  have h : F.2.length ≤ grade F := by
    have e := clauseCount_le_gradeSum F.2
    unfold grade
    omega
  omega

theorem debtSource_clock (F : Source) (c k : Nat) :
    polyClock c k (grade (debtSource F)) ≤
      polyClock (c*4^k) k (grade F) := by
  have h := (debtSource_grade_bounds F).2
  have b : grade (debtSource F)+1 ≤ 4*(grade F+1) := by omega
  unfold polyClock
  calc
    c*(grade (debtSource F)+1)^k ≤ c*(4*(grade F+1))^k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left b k)
    _ = (c*4^k)*(grade F+1)^k := by rw [mul_pow]; ring

theorem debtSource_inhabited (F : Source) :
    InhabitedSource (debtSource F) ↔ InhabitedSource F := by
  rcases F with ⟨n,F⟩
  exact debtInhabited_iff F

-- A paid ordinary compiler for lift/run/pull/verify transports ANY
-- one-defect-tail success back to original C, using the old finite
-- patch theorem. The premise is exactly the missing physical weld.
theorem debtTailToC {Code : Type} (run : Interpreter Code)
    (patch : TailC run → C run)
    (compilePull : ∀ e c k, ∃ e' c' k', ∀ F,
      hit run e c k (debtSource F) → hit run e' c' k' F)
    (tail : ∃ e c k L, ∀ F, L≤grade (debtSource F) →
      InhabitedSource F → hit run e c k (debtSource F)) : C run := by
  obtain ⟨e,c,k,L,good⟩ := tail
  obtain ⟨e',c',k',pull⟩ := compilePull e c k
  apply patch
  exact ⟨e',c',k',L,fun F large sat =>
    pull F (good F (le_trans large (debtSource_grade_bounds F).1) sat)⟩

-- Reverse direction on the actual one-defect family, not on an
-- arbitrary compression model. S and paid pullback are premises.
theorem separation_on_debtSource {Code : Type} (run : Interpreter Code)
    (compilePull : ∀ e c k, ∃ e' c' k', ∀ F,
      hit run e c k (debtSource F) → hit run e' c' k' F)
    (separate : S run) (e : Code) (c k L : Nat) :
    ∃ F, L≤grade (debtSource F) ∧ InhabitedSource (debtSource F) ∧
      ¬ hit run e c k (debtSource F) := by
  obtain ⟨e',c',k',pull⟩ := compilePull e c k
  obtain ⟨F,large,sat,miss⟩ := separate e' c' k' L
  exact ⟨F,le_trans large (debtSource_grade_bounds F).1,
    (debtSource_inhabited F).2 sat,fun h => miss (pull F h)⟩

#print axioms debtSource_grade
#print axioms debtSource_clock
#print axioms debtTailToC
#print axioms separation_on_debtSource

namespace MCSP

/-! Literal little-endian carry of the §77 retained address. This
is the word-level proof, not yet the compiled finite table proof. -/
def archiveAddressValue : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*archiveAddressValue bs

def archiveAddressCarry : List Bool → List Bool × Bool
  | [] => ([],true)
  | false::bs => (true::bs,false)
  | true::bs => (false::(archiveAddressCarry bs).1,(archiveAddressCarry bs).2)

theorem archiveAddressCarry_length (xs : List Bool) :
    (archiveAddressCarry xs).1.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [archiveAddressCarry,ih]

theorem archiveAddressValue_bound (xs : List Bool) :
    archiveAddressValue xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [archiveAddressValue,List.length_cons,pow_succ,
      if_true,if_false,Bool.false_eq_true] <;> omega

theorem archiveAddressCarry_exact (xs : List Bool) :
    archiveAddressValue (archiveAddressCarry xs).1 +
      (if (archiveAddressCarry xs).2 then 2^xs.length else 0) =
      archiveAddressValue xs+1 := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    cases b with
    | false => simp [archiveAddressCarry,archiveAddressValue]; omega
    | true =>
      cases h : (archiveAddressCarry bs).2 <;>
        simp [archiveAddressCarry,archiveAddressValue,pow_succ,h] at ih ⊢ <;> omega

theorem archiveAddressCarry_overflow (xs : List Bool) :
    (archiveAddressCarry xs).2=true ↔
      archiveAddressValue xs+1=2^xs.length := by
  have h := archiveAddressCarry_exact xs
  have h0 := archiveAddressValue_bound xs
  have h1 := archiveAddressValue_bound (archiveAddressCarry xs).1
  rw [archiveAddressCarry_length] at h1
  cases e : (archiveAddressCarry xs).2 <;> simp [e] at h ⊢ <;> omega

-- Retain the original MergeFits, PrefixFits and Low. UNKNOWN is
-- deliberately not a value in the old Bool terminal machine. It must
-- be eliminated by the exact totality proof before compilation to it.
inductive LocalReceipt where
  | witness (C : Circuit)
  | empty
  | unknown

def localReceiptExact {n : Nat} (s : Nat) (old : Circuit)
    (k : Fin (2^n)) (b : Bool) : LocalReceipt → Prop
  | .witness C => MergeFits s old k b C
  | .empty => ¬ ∃ C, MergeFits s old k b C
  | .unknown => True

def retainedCommit (old : Circuit) (k : Nat) :
    LocalReceipt → Circuit × Nat × Option Bool
  | .witness C => (C,k+1,some true)
  | .empty => (old,k,some false)
  | .unknown => (old,k,none)

theorem retainedCommit_exact {n : Nat} (s : Nat) (x : Table n)
    (old : Circuit) (k : Fin (2^n)) (prior : PrefixFits s k.val x old)
    (receipt : LocalReceipt) (valid : localReceiptExact s old k (x k) receipt) :
    match receipt with
    | .witness C =>
      retainedCommit old k.val receipt = (C,k.val+1,some true) ∧
      PrefixFits s (k.val+1) x C
    | .empty =>
      retainedCommit old k.val receipt = (old,k.val,some false) ∧ ¬ Low n s x
    | .unknown =>
      retainedCommit old k.val receipt = (old,k.val,none) ∧ PrefixFits s k.val x old := by
  cases receipt with
  | witness C =>
    exact ⟨rfl,(mergeFits_iff_prefixFits s x k old C prior).1 valid⟩
  | empty => exact ⟨rfl,mergeEmptyHigh s x k old prior valid⟩
  | unknown => exact ⟨rfl,prior⟩

-- Whole recurrent clock: per-update actual logical transition bound
-- and retained right extent bound must be proved on the emitted table,
-- not inferred from the JS indexed dispatch metric.
theorem recurrentLocalClock_sum (U W : Nat) (costs : List Nat)
    (each : ∀ t ∈ costs, t≤U+4*W+4) :
    costs.sum ≤ costs.length*(U+4*W+4) := by
  induction costs with
  | nil => simp
  | cons t ts ih =>
    have h := each t (by simp)
    have rest : ∀ a ∈ ts, a≤U+4*W+4 :=
      fun a ha => each a (List.mem_cons_of_mem _ ha)
    simp only [List.sum_cons,List.length_cons,Nat.add_mul]
    omega

#print axioms archiveAddressCarry_exact
#print axioms archiveAddressCarry_overflow
#print axioms retainedCommit_exact
#print axioms recurrentLocalClock_sum

end MCSP
end PNPTerminalConsumerLeaves


/-! §78: productive repair cube on the original ordered CNF owner.
GovernedIndexedResidualCubeExact.CommutingActions (Agda PR #1559
0c1ec49b) motivates endpoint coherence; the consumer-preservation
criterion below is stronger than commuting coordinate assignments.
Johl Brown / DASHI agent-assisted. No uniform endpoint acquisition
or algorithm-independent lower bound is supplied by this lemma. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain

section RepairCube
variable {n d : Nat}

def repairVertex (block : Fin n → Fin d) (x y : Assignment n)
    (sel : Fin d → Bool) : Assignment n :=
  fun i => if sel (block i) then y i else x i

def blockSupports (block : Fin n → Fin d) (x : Assignment n)
    (c : List (Literal n)) (j : Fin d) : Prop :=
  ∃ l ∈ c, block l.1 = j ∧ x l.1 = l.2

def stableBlock (block : Fin n → Fin d) (x y : Assignment n)
    (c : List (Literal n)) : Prop :=
  ∃ j, blockSupports block x c j ∧ blockSupports block y c j

theorem evalClause_witness {x : Assignment n} {c : List (Literal n)} :
    evalClause x c=true ↔ ∃ l∈c, x l.1=l.2 := by
  simp [evalClause,List.any_eq_true]

-- This is an exact converse. All old-supporting blocks are moved
-- and every other block is left alone to obtain a bad vertex when
-- no stable block exists. No exponential path enumeration.
theorem stableBlock_iff_allVertices (block : Fin n → Fin d)
    (x y : Assignment n) (c : List (Literal n)) :
    stableBlock block x y c ↔
      ∀ sel, evalClause (repairVertex block x y sel) c=true := by
  classical
  constructor
  · rintro ⟨j,⟨l,hl,hj,hx⟩,⟨m,hm,hk,hy⟩⟩ sel
    apply evalClause_witness.mpr
    cases hs : sel j with
    | false => exact ⟨l,hl,by simp [repairVertex,hj,hs,hx]⟩
    | true => exact ⟨m,hm,by simp [repairVertex,hk,hs,hy]⟩
  · intro all
    by_contra no
    let sel : Fin d → Bool := fun j => decide (blockSupports block x c j)
    obtain ⟨l,hl,hv⟩ := evalClause_witness.mp (all sel)
    by_cases old : blockSupports block x c (block l.1)
    · have hy : y l.1=l.2 := by simpa [repairVertex,sel,old] using hv
      exact no ⟨block l.1,old,⟨l,hl,rfl,hy⟩⟩
    · have hx : x l.1=l.2 := by simpa [repairVertex,sel,old] using hv
      exact old ⟨l,hl,rfl,hx⟩

def selectorLE (a b : Fin d → Bool) : Prop :=
  ∀ j, a j=true → b j=true

theorem initiallyFalseClause_mono (block : Fin n → Fin d)
    (x y : Assignment n) (c : List (Literal n))
    (a b : Fin d → Bool) (le : selectorLE a b)
    (initial : evalClause x c=false)
    (made : evalClause (repairVertex block x y a) c=true) :
    evalClause (repairVertex block x y b) c=true := by
  obtain ⟨l,hl,hv⟩ := evalClause_witness.mp made
  cases h : a (block l.1) with
  | false =>
    have hx : x l.1=l.2 := by simpa [repairVertex,h] using hv
    have impossible : evalClause x c=true := evalClause_witness.mpr ⟨l,hl,hx⟩
    rw [initial] at impossible
    contradiction
  | true =>
    have hy : y l.1=l.2 := by simpa [repairVertex,h] using hv
    exact evalClause_witness.mpr ⟨l,hl,by simp [repairVertex,le _ h,hy]⟩

theorem repairCube_clauseMono (block : Fin n → Fin d)
    (x y : Assignment n) (c : List (Literal n))
    (safe : evalClause x c=true → stableBlock block x y c)
    (a b : Fin d → Bool) (le : selectorLE a b) :
    evalClause (repairVertex block x y a) c=true →
      evalClause (repairVertex block x y b) c=true := by
  intro ha
  cases hc : evalClause x c with
  | false => exact initiallyFalseClause_mono block x y c a b le hc ha
  | true => exact (stableBlock_iff_allVertices block x y c).mp (safe hc) b

theorem repairCube_defectMono (block : Fin n → Fin d)
    (x y : Assignment n) (F : CNF n)
    (safe : ∀ c∈F, evalClause x c=true → stableBlock block x y c)
    (a b : Fin d → Bool) (le : selectorLE a b) :
    defectCount F (repairVertex block x y b) ≤
      defectCount F (repairVertex block x y a) := by
  induction F with
  | nil => simp [defectCount]
  | cons c cs ih =>
    have headSafe := safe c (by simp)
    have tailSafe : ∀ z∈cs, evalClause x z=true → stableBlock block x y z :=
      fun z hz => safe z (List.mem_cons_of_mem _ hz)
    have tail := ih tailSafe
    have mono := repairCube_clauseMono block x y c headSafe a b le
    cases ha : evalClause (repairVertex block x y a) c <;>
      cases hb : evalClause (repairVertex block x y b) c <;>
      simp [defectCount,ha,hb] at tail ⊢ <;> simp_all <;> omega

-- Exact coarsening transport: if a stable block exists before merging
-- axes, its image supports both sheets after merging. No minimum
-- partition or affordable construction of the endpoint is asserted.
theorem stableBlock_coarsen {e : Nat} (block : Fin n → Fin d)
    (coarse : Fin d → Fin e) (x y : Assignment n)
    (c : List (Literal n)) (h : stableBlock block x y c) :
    stableBlock (coarse ∘ block) x y c := by
  obtain ⟨j,⟨l,hl,he,hx⟩,⟨m,hm,hf,hy⟩⟩ := h
  exact ⟨coarse j,⟨l,hl,congrArg coarse he,hx⟩,⟨m,hm,congrArg coarse hf,hy⟩⟩

-- Exact multiplicity receiver on the original false clause support:
-- each occurrence becomes true precisely when at least one of its
-- repairing blocks is activated. Duplicate clauses remain occurrences.
theorem repairCoverage_exact (block : Fin n → Fin d)
    (x y : Assignment n) (c : List (Literal n))
    (initial : evalClause x c=false) (sel : Fin d → Bool) :
    evalClause (repairVertex block x y sel) c=true ↔
      ∃ j, sel j=true ∧ blockSupports block y c j := by
  constructor
  · intro h
    obtain ⟨l,hl,hv⟩ := evalClause_witness.mp h
    cases hs : sel (block l.1) with
    | false =>
      have hx : x l.1=l.2 := by simpa [repairVertex,hs] using hv
      have bad : evalClause x c=true := evalClause_witness.mpr ⟨l,hl,hx⟩
      rw [initial] at bad
      contradiction
    | true =>
      exact ⟨block l.1,hs,⟨l,hl,rfl,by simpa [repairVertex,hs] using hv⟩⟩
  · rintro ⟨j,hs,l,hl,hj,hy⟩
    exact evalClause_witness.mpr ⟨l,hl,by simp [repairVertex,hj,hs,hy]⟩

#print axioms stableBlock_iff_allVertices
#print axioms repairCube_defectMono
#print axioms stableBlock_coarsen
#print axioms repairCoverage_exact
end RepairCube
end PNPTerminalConsumerLeaves


/-! §78 continuation: reverse the repaired cube without supplying an
endpoint. The actual satisfied subformula partition supplies the
hypothesis below (tautologies can first be ignored). Only the OR of
false-clause repair literals may cross components. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain
section ProductiveComponents
variable {n d : Nat}

def productiveMove (F : CNF n) (x y : Assignment n) : Prop :=
  (∀ c∈F, evalClause x c=true → evalClause y c=true) ∧
  ∃ c∈F, evalClause x c=false ∧ evalClause y c=true

def retainedConfined (block : Fin n → Fin d)
    (F : CNF n) (x : Assignment n) : Prop :=
  ∀ c∈F, evalClause x c=true →
    (∃ j, ∀ l∈c, block l.1=j) ∨
      ∃ i, (i,true)∈c ∧ (i,false)∈c

def singleAxis (block : Fin n → Fin d) (x y : Assignment n)
    (j : Fin d) : Assignment n :=
  repairVertex block x y (fun i => decide (i=j))

-- Any productive global endpoint under the source-owned partition
-- has a productive single component projection. The reverse arm is
-- immediate on the same original source. This is exact existence,
-- not a claim that the component query is uniformly affordable.
theorem productiveComponent_iff (block : Fin n → Fin d)
    (F : CNF n) (x : Assignment n)
    (confined : retainedConfined block F x) :
    (∃ y, productiveMove F x y) ↔
      ∃ j y, productiveMove F x (singleAxis block x y j) := by
  constructor
  · rintro ⟨y,retain,c,hc,hfalse,htrue⟩
    obtain ⟨l,hl,hval⟩ := evalClause_witness.mp htrue
    let j := block l.1
    refine ⟨j,y,?_,c,hc,hfalse,?_⟩
    · intro D hD hx
      rcases confined D hD hx with ⟨k,hk⟩ | ⟨i,ht,hf⟩
      · obtain ⟨u,hu,hxu⟩ := evalClause_witness.mp hx
        obtain ⟨v,hv,hyv⟩ := evalClause_witness.mp (retain D hD hx)
        have stable : stableBlock block x y D :=
          ⟨k,⟨u,hu,hk u hu,hxu⟩,⟨v,hv,hk v hv,hyv⟩⟩
        exact (stableBlock_iff_allVertices block x y D).mp stable
          (fun i => decide (i=j))
      · apply evalClause_witness.mpr
        cases hi : singleAxis block x y j i with
        | false => exact ⟨(i,false),hf,hi⟩
        | true => exact ⟨(i,true),ht,hi⟩
    · apply evalClause_witness.mpr
      exact ⟨l,hl,by simp [singleAxis,repairVertex,j,hval]⟩
  · rintro ⟨j,y,h⟩
    exact ⟨singleAxis block x y j,h⟩

theorem productiveComponent_preservesOutside (block : Fin n → Fin d)
    (x y : Assignment n) (j : Fin d) (i : Fin n)
    (outside : block i ≠ j) :
    singleAxis block x y j i=x i := by
  simp [singleAxis,repairVertex,outside]

#print axioms productiveComponent_iff
#print axioms productiveComponent_preservesOutside
end ProductiveComponents
end PNPTerminalConsumerLeaves


/-! §79: incumbent-relative support demand on the ORIGINAL ordered CNF.
Classical Horn closure and disjunctive branching, integrated with the
productive repair cube. The antipodal chart is a Boolean involution,
not a claim of a 3-adic contraction of SAT search. Johl Brown / DASHI,
agent-assisted. No total affordable acquisition assumption. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain
section SupportDemand
variable {n : Nat}

def flipChart (x z : Assignment n) : Assignment n :=
  fun i => if z i then !x i else x i

theorem flipChart_involutive (x z : Assignment n) :
    flipChart (flipChart x z) z=x := by
  funext i
  cases h : z i <;> cases e : x i <;> simp [flipChart,h,e]

def supportLE (z w : Assignment n) : Prop :=
  ∀ i, z i=true → w i=true

def activate (z : Assignment n) (i : Fin n) : Assignment n :=
  fun j => if j=i then true else z j

theorem activate_le {z w : Assignment n} {i : Fin n}
    (le : supportLE z w) (hi : w i=true) :
    supportLE (activate z i) w := by
  intro j hj
  by_cases h : j=i
  · subst j
    exact hi
  · exact le j (by simpa [activate,h] using hj)

-- A satisfying extension of a currently broken clause must choose
-- an initially false literal not yet activated. This is the precise
-- branch-cover lemma; it is not a bound on the number of branches.
theorem supportDemand_branch (x z w : Assignment n)
    (c : List (Literal n)) (le : supportLE z w)
    (broken : evalClause (flipChart x z) c=false)
    (repaired : evalClause (flipChart x w) c=true) :
    ∃ l∈c, x l.1≠l.2 ∧ z l.1=false ∧ w l.1=true := by
  obtain ⟨l,hl,hw⟩ := evalClause_witness.mp repaired
  have hz : flipChart x z l.1≠l.2 := by
    intro h
    have bad := evalClause_witness.mpr ⟨l,hl,h⟩
    rw [broken] at bad
    contradiction
  cases e : z l.1 with
  | true =>
    have e' := le l.1 e
    exact False.elim (hz (by simpa [flipChart,e,e'] using hw))
  | false =>
    have old : x l.1≠l.2 := by simpa [flipChart,e] using hz
    cases t : w l.1 with
    | false => exact False.elim (old (by simpa [flipChart,t] using hw))
    | true => exact ⟨l,hl,old,e,t⟩

def NoSupportExtension (H : CNF n) (x z : Assignment n) : Prop :=
  ∀ w, supportLE z w → ¬ Sat H (flipChart x w)

-- Bottom-up replay of a closed demand node. Every alternative must
-- have a refuted child, including the empty alternative terminal.
theorem supportDemand_refute (H : CNF n) (x z : Assignment n)
    (c : List (Literal n)) (hc : c∈H)
    (broken : evalClause (flipChart x z) c=false)
    (children : ∀ l∈c, x l.1≠l.2 → z l.1=false →
      NoSupportExtension H x (activate z l.1)) :
    NoSupportExtension H x z := by
  intro w le sat
  have trueC : evalClause (flipChart x w) c=true :=
    evalClause_witness.mpr (sat c hc)
  obtain ⟨l,hl,old,absent,chosen⟩ :=
    supportDemand_branch x z w c le broken trueC
  exact children l hl old absent w (activate_le le chosen) sat

-- A single distinct replacement variable yields a forced activation
-- in EVERY extension. In the Horn relative chart this is all that is
-- needed, though the general source may have arbitrarily many branches.
theorem supportDemand_forced (x z w : Assignment n)
    (c : List (Literal n)) (i : Fin n) (le : supportLE z w)
    (broken : evalClause (flipChart x z) c=false)
    (repaired : evalClause (flipChart x w) c=true)
    (unique : ∀ l∈c, x l.1≠l.2 → l.1=i) :
    w i=true := by
  obtain ⟨l,hl,old,_,chosen⟩ :=
    supportDemand_branch x z w c le broken repaired
  simpa [unique l hl old] using chosen

-- All productive endpoints choose a seed from a formerly false
-- clause. This is the root-cover receiver of the negative DAG.
theorem productiveDemand_seed (F : CNF n) (x w : Assignment n)
    (move : productiveMove F x (flipChart x w)) :
    ∃ c∈F, evalClause x c=false ∧
      ∃ l∈c, x l.1≠l.2 ∧ w l.1=true := by
  obtain ⟨_,c,hc,old,new⟩ := move
  obtain ⟨l,hl,hv⟩ := evalClause_witness.mp new
  have hfalse : x l.1≠l.2 := by
    intro h
    have bad := evalClause_witness.mpr ⟨l,hl,h⟩
    rw [old] at bad
    contradiction
  cases h : w l.1 with
  | false => exact False.elim (hfalse (by simpa [flipChart,h] using hv))
  | true => exact ⟨c,hc,old,l,hl,hfalse,h⟩

#print axioms flipChart_involutive
#print axioms supportDemand_branch
#print axioms supportDemand_refute
#print axioms supportDemand_forced
#print axioms productiveDemand_seed
end SupportDemand
end PNPTerminalConsumerLeaves


/-! §80: checked core transport, resolution of the common
obstruction and change of incumbent. Original Sat, flipChart,
supportLE and NoSupportExtension reused. Classical resolution and
subsumption are prior art; Johl Brown / DASHI agent-assisted weld. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain
section SupportCore
variable {n : Nat}

theorem supportCore_upward (H : CNF n) (x k s : Assignment n)
    (dead : NoSupportExtension H x k) (inc : supportLE k s) :
    NoSupportExtension H x s := by
  intro w sw
  exact dead w (fun i hi => sw i (inc i hi))

-- Every originally true literal in c is disabled by k.
-- For every initially false literal, its child obstruction can use
-- only coordinates of k and that literal's own activation.
-- This is the exact common-core resolution rule (not a minimum core).
theorem supportCore_resolve (H : CNF n) (x k : Assignment n)
    (c : List (Literal n)) (hc : c∈H)
    (old : ∀ l∈c, x l.1=l.2 → k l.1=true)
    (children : ∀ l∈c, x l.1≠l.2 →
      ∃ child : Assignment n, NoSupportExtension H x child ∧
        ∀ i, child i=true → i=l.1 ∨ k i=true) :
    NoSupportExtension H x k := by
  intro w kw sat
  obtain ⟨l,hl,hw⟩ := sat c hc
  by_cases eq : x l.1=l.2
  · have active := kw l.1 (old l hl eq)
    cases h : x l.1 <;> simp [flipChart,active,h] at hw eq <;> simp_all
  · have active : w l.1=true := by
      cases e : w l.1 with
      | false => exact False.elim (eq (by simpa [flipChart,e] using hw))
      | true => rfl
    obtain ⟨child,dead,sub⟩ := children l hl eq
    apply dead w _ sat
    intro i hi
    rcases sub i hi with same | inK
    · simpa [same] using active
    · exact kw i inK

-- Guard clauses from the existing verified opposing-path replay
-- are ordinary consequences of H. They are not arbitrary clauses
-- supplied by the caller. This lemma consumes that soundness.
theorem supportCore_of_consequence (H : CNF n) (x k : Assignment n)
    (c : List (Literal n))
    (sound : ∀ y, Sat H y → evalClause y c=true)
    (guard : ∀ l∈c, x l.1=l.2 ∧ k l.1=true) :
    NoSupportExtension H x k := by
  intro w kw sat
  obtain ⟨l,hl,hw⟩ := evalClause_witness.mp (sound _ sat)
  obtain ⟨eq,hk⟩ := guard l hl
  have active := kw l.1 hk
  cases h : x l.1 <;> simp [flipChart,active,h] at hw eq <;> simp_all

-- Source growth transport: previous satisfied clauses are kept.
-- The original-coordinate consequence persists; an old activation
-- mask by itself does NOT persist under a change of incumbent.
theorem supportCore_source_growth (H J : CNF n) (x k : Assignment n)
    (includes : ∀ c∈H, c∈J)
    (dead : NoSupportExtension H x k) :
    NoSupportExtension J x k := by
  intro w kw sat
  exact dead w kw (fun c hc => sat c (includes c hc))

theorem supportGuard_source_growth (H J : CNF n)
    (c : List (Literal n)) (includes : ∀ a∈H, a∈J)
    (sound : ∀ y, Sat H y → evalClause y c=true) :
    ∀ y, Sat J y → evalClause y c=true := by
  intro y sat
  exact sound y (fun a ha => sat a (includes a ha))

#print axioms supportCore_upward
#print axioms supportCore_resolve
#print axioms supportCore_of_consequence
#print axioms supportCore_source_growth
#print axioms supportGuard_source_growth
end SupportCore
end PNPTerminalConsumerLeaves


/-! §81: exact antichain coverage, guarded state publication and
factored extension boundary. Classical subsumption and existential
projection; Johl Brown / DASHI agent-assisted integration. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain
section SupportAntichain
variable {n : Nat}

def coreCovers (L : List (Assignment n)) (s : Assignment n) : Prop :=
  ∃ k∈L, supportLE k s

theorem supportLE_trans {a b c : Assignment n}
    (ab : supportLE a b) (bc : supportLE b c) : supportLE a c :=
  fun i h => bc i (ab i h)

theorem coreCovers_subsumed (L : List (Assignment n)) (k l : Assignment n)
    (hl : l∈L) (sub : supportLE l k) (s : Assignment n) :
    coreCovers (k::L) s ↔ coreCovers L s := by
  constructor
  · rintro ⟨a,ha,hs⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨l,hl,supportLE_trans sub hs⟩
    · exact ⟨a,ha,hs⟩
  · rintro ⟨a,ha,hs⟩
    exact ⟨a,List.mem_cons_of_mem _ ha,hs⟩

-- Retire exactly those old cores containing the newly admitted one.
-- Original proof identifiers are not deleted by this list operation.
noncomputable def coreRetain (k : Assignment n)
    (L : List (Assignment n)) : List (Assignment n) := by
  classical
  exact L.filter (fun l => !decide (supportLE k l))

theorem coreCovers_retire (L : List (Assignment n)) (k s : Assignment n) :
    coreCovers (k::coreRetain k L) s ↔ coreCovers (k::L) s := by
  classical
  constructor
  · rintro ⟨a,ha,hs⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨a,by simp,hs⟩
    · have ha' : a∈L.filter (fun l => !decide (supportLE k l)) := by simpa [coreRetain] using ha
      have orig : a∈L := (List.mem_filter.mp ha').1
      exact ⟨a,List.mem_cons_of_mem _ orig,hs⟩
  · rintro ⟨a,ha,hs⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨a,by simp,hs⟩
    · by_cases sub : supportLE k a
      · exact ⟨k,by simp,supportLE_trans sub hs⟩
      · exact ⟨a,List.mem_cons_of_mem _ (by simp [coreRetain,ha,sub]),hs⟩

theorem coreCovers_sound (H : CNF n) (x : Assignment n)
    (L : List (Assignment n))
    (sound : ∀ k∈L, NoSupportExtension H x k)
    (s : Assignment n) (covered : coreCovers L s) :
    NoSupportExtension H x s := by
  obtain ⟨k,hk,sub⟩ := covered
  exact supportCore_upward H x k s (sound k hk) sub

-- A factor-projection receiver has to preserve the original
-- existential relation, not merely its truth value on seen masks.
def extensionRelation (H : CNF n) (x z : Assignment n) : Prop :=
  ∃ y, Sat H y ∧ ∀ i, z i=true → y i≠x i

theorem extensionRelation_iff (H : CNF n) (x z : Assignment n) :
    extensionRelation H x z ↔
      ∃ w, supportLE z w ∧ Sat H (flipChart x w) := by
  constructor
  · rintro ⟨y,hy,pins⟩
    let w : Assignment n := fun i => decide (y i≠x i)
    have eq : flipChart x w=y := by
      funext i
      cases h : x i <;> cases e : y i <;> simp [flipChart,w,h,e]
    refine ⟨w,fun i hi => by simp [w,pins i hi],?_⟩
    rw [eq]
    exact hy
  · rintro ⟨w,le,hw⟩
    refine ⟨flipChart x w,hw,?_⟩
    intro i hi
    have h := le i hi
    cases e : x i <;> simp [flipChart,h,e]

theorem obstructionProjection_exact (H : CNF n) (x z : Assignment n) :
    NoSupportExtension H x z ↔ ¬ extensionRelation H x z := by
  rw [extensionRelation_iff]
  constructor
  · rintro h ⟨w,le,sat⟩
    exact h w le sat
  · intro h w le sat
    exact h ⟨w,le,sat⟩

-- Guard-before-write specification. A failed reservation has exactly
-- the prior semantic state, while costs spent planning need not be
-- refunded. This does not assert crash-durable physical publication.
def guardedCorePublish (enough : Bool) (old next : List (Assignment n)) :
    List (Assignment n) := if enough then next else old

theorem guardedCorePublish_fault (old next : List (Assignment n)) :
    guardedCorePublish false old next=old := rfl

theorem guardedCorePublish_success (old next : List (Assignment n)) :
    guardedCorePublish true old next=next := rfl

#print axioms coreCovers_retire
#print axioms coreCovers_sound
#print axioms obstructionProjection_exact
end SupportAntichain

-- Reverse family: each group has three coordinates (a,b,t).
-- A model obeys a=>t, b=>t, and at least one t is false.
-- This is the same relation as the explicit 2k+1 CNF clauses.
section TripleFrontier
variable {k : Nat}
abbrev TripleMask (k : Nat) := Fin k → Fin 3 → Bool

def tripleHit (z : TripleMask k) (i : Fin k) : Prop :=
  ∃ j, z i j=true

def tripleModel (y : TripleMask k) : Prop :=
  (∀ i, y i 0=true → y i 2=true) ∧
  (∀ i, y i 1=true → y i 2=true) ∧
  ∃ i, y i 2=false

def tripleExtends (z y : TripleMask k) : Prop :=
  ∀ i j, z i j=true → y i j=true

theorem tripleFrontier_exact (z : TripleMask k) :
    (¬ ∃ y, tripleExtends z y ∧ tripleModel y) ↔ ∀ i, tripleHit z i := by
  classical
  constructor
  · intro no i
    by_contra missing
    let y : TripleMask k := fun h j => if j=2 then decide (tripleHit z h) else z h j
    apply no
    refine ⟨y,?_,?_,?_,i,?_⟩
    · intro h j hj
      by_cases e : j=2
      · have hit : tripleHit z h := ⟨j,hj⟩
        simp [y,e,hit]
      · simp [y,e,hj]
    · intro h ha
      have hz : z h 0=true := by simpa [y] using ha
      have hit : tripleHit z h := ⟨0,hz⟩
      simp [y,hit]
    · intro h hb
      have hz : z h 1=true := by simpa [y] using hb
      have hit : tripleHit z h := ⟨1,hz⟩
      simp [y,hit]
    · simp [y,missing]
  · rintro hit ⟨y,extend,ha,hb,i,hi⟩
    obtain ⟨j,hj⟩ := hit i
    have truth := extend i j hj
    have h : y i 2=true := by
      fin_cases j
      · exact ha i truth
      · exact hb i truth
      · exact truth
    rw [hi] at h
    contradiction

-- Each selector gives a distinct minimal semantic core, and every
-- minimal semantic core is obtained from a selector. This establishes
-- the cardinality via the ordinary finite function carrier.
def tripleChoice (f : Fin k → Fin 3) : TripleMask k :=
  fun i j => decide (j=f i)

theorem tripleChoice_injective :
    Function.Injective (tripleChoice (k:=k)) := by
  intro f g eq
  funext i
  have h := congrFun (congrFun eq i) (f i)
  simpa [tripleChoice] using h.symm

def tripleMinimal (z : TripleMask k) : Prop :=
  (∀ i, tripleHit z i) ∧
  ∀ w : TripleMask k, (∀ i j, w i j=true → z i j=true) →
    (∀ i, tripleHit w i) → w=z

theorem tripleChoice_minimal (f : Fin k → Fin 3) :
    tripleMinimal (tripleChoice f) := by
  refine ⟨fun i => ⟨f i,by simp [tripleChoice]⟩,?_⟩
  intro w sub hit
  funext i j
  obtain ⟨a,ha⟩ := hit i
  have eq : a=f i := by simpa [tripleChoice] using sub i a ha
  by_cases h : j=f i
  · have hj : j=a := h.trans eq.symm
    simpa [tripleChoice,h,hj] using ha
  · cases e : w i j
    · simp [tripleChoice,h,e]
    · exact False.elim (h (by simpa [tripleChoice] using sub i j e))

theorem tripleMinimal_choice (z : TripleMask k) (h : tripleMinimal z) :
    ∃ f : Fin k → Fin 3, tripleChoice f=z := by
  classical
  let f : Fin k → Fin 3 := fun i => Classical.choose (h.1 i)
  refine ⟨f,h.2 _ ?_ (tripleChoice_minimal f).1⟩
  intro i j hj
  have eq : j=f i := by simpa [tripleChoice] using hj
  rw [eq]
  exact Classical.choose_spec (h.1 i)

#print axioms tripleFrontier_exact
#print axioms tripleChoice_injective
#print axioms tripleChoice_minimal
#print axioms tripleMinimal_choice
end TripleFrontier
end PNPTerminalConsumerLeaves


/-! §82: sufficient productive consumer and charged geometric schedule.
Reuse original Sat and productiveMove, not a surrogate full predicate.
Classical exponential restart/portfolio scheduling; Johl Brown / DASHI
agent-assisted integration. Logical reservation bound, not native clock. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain
section SufficientQuery
variable {n : Nat}

def retainedAt (F : CNF n) (x : Assignment n) : CNF n :=
  F.filter (fun c => evalClause x c)

def repairAt (F : CNF n) (x : Assignment n) : List (Literal n) :=
  (F.filter (fun c => !evalClause x c)).flatten

theorem productiveSufficient_exact (F : CNF n) (x y : Assignment n) :
    Sat (retainedAt F x ++ [repairAt F x]) y ↔ productiveMove F x y := by
  constructor
  · intro h
    constructor
    · intro c hc hx
      have hm : c∈retainedAt F x := by simp [retainedAt,hc,hx]
      exact evalClause_witness.mpr (h c (List.mem_append_left _ hm))
    · have hm : repairAt F x∈retainedAt F x ++ [repairAt F x] := by simp
      obtain ⟨l,hl,hy⟩ := h _ hm
      obtain ⟨c,hc,hlc⟩ := List.mem_flatten.mp hl
      have hc' := List.mem_filter.mp hc
      refine ⟨c,hc'.1,?_,evalClause_witness.mpr ⟨l,hlc,hy⟩⟩
      simpa using hc'.2
  · rintro ⟨keep,c,hc,hx,hy⟩ d hd
    rcases List.mem_append.mp hd with hkeep | hrepair
    · have h' := List.mem_filter.mp hkeep
      exact evalClause_witness.mp (keep d h'.1 h'.2)
    · have eq : d=repairAt F x := by simpa using hrepair
      subst d
      obtain ⟨l,hl,hly⟩ := evalClause_witness.mp hy
      refine ⟨l,List.mem_flatten.mpr ⟨c,?_,hl⟩,hly⟩
      simp [repairAt,hc,hx]

-- Includes one scheduling charge and the full reserved quantum for
-- each of three arms. All failed attempts are included.
def adaptiveQuantum (r : Nat) : Nat := 64 * 2^r

def adaptiveReservation : Nat → Nat
  | 0 => 3*(adaptiveQuantum 0+1)
  | r+1 => adaptiveReservation r + 3*(adaptiveQuantum (r+1)+1)

theorem adaptiveQuantum_pos (r : Nat) : 64 ≤ adaptiveQuantum r := by
  induction r with
  | zero => decide
  | succ r ih =>
    simp only [adaptiveQuantum,pow_succ] at *
    omega

theorem adaptiveQuantum_double (r : Nat) :
    adaptiveQuantum (r+1)=2*adaptiveQuantum r := by
  simp [adaptiveQuantum,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem adaptiveReservation_bound (r : Nat) :
    adaptiveReservation r ≤ 7*adaptiveQuantum r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have pos := adaptiveQuantum_pos r
    rw [adaptiveReservation,adaptiveQuantum_double]
    omega

-- If the first sufficient power-of-two quantum is r+1, the
-- cumulative reservation is strictly below fourteen times T.
-- T includes the accepting arm's verification/replay costs.
theorem adaptiveReservation_competitive (r T : Nat)
    (prev : adaptiveQuantum r < T) :
    adaptiveReservation (r+1) < 14*T := by
  have h := adaptiveReservation_bound (r+1)
  rw [adaptiveQuantum_double] at h
  omega

#print axioms productiveSufficient_exact
#print axioms adaptiveReservation_bound
#print axioms adaptiveReservation_competitive
end SufficientQuery
end PNPTerminalConsumerLeaves


/-! §83: fixed-denominator physical threshold initializer. Original
archiveAddressValue and rationalThresholdSandwich reused. Classical
binary addition and bounded repeated multiplication; Johl Brown /
DASHI agent-assisted. Tape/table correspondence remains a separate
proof obligation; the arithmetic recurrence does not assume it. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

def bitNat (a : Bool) : Nat := if a then 1 else 0

def thresholdAdder (a b c : Bool) : Bool × Bool :=
  (decide ((bitNat a + bitNat b + bitNat c) % 2 = 1),
   decide (2 ≤ bitNat a + bitNat b + bitNat c))

theorem thresholdAdder_exact (a b c : Bool) :
    bitNat (thresholdAdder a b c).1 +
      2*bitNat (thresholdAdder a b c).2 =
    bitNat a + bitNat b + bitNat c := by
  cases a <;> cases b <;> cases c <;> decide

-- Little-endian n+1-bit sweep; the final carry is the physical
-- overflow flag. The equal-length premise is the actual row ABI.
def thresholdAdd : List Bool → List Bool → Bool → List Bool × Bool
  | [], _, c => ([],c)
  | _, [], c => ([],c)
  | a::as, b::bs, c =>
    let h := thresholdAdder a b c
    let t := thresholdAdd as bs h.2
    (h.1::t.1,t.2)

theorem thresholdAdd_length (a b : List Bool) (c : Bool)
    (len : a.length=b.length) :
    (thresholdAdd a b c).1.length=a.length := by
  induction a generalizing b c with
  | nil => simp [thresholdAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp [thresholdAdd,ih ys (thresholdAdder x y c).2 len]

theorem thresholdAdd_exact (a b : List Bool) (c : Bool)
    (len : a.length=b.length) :
    archiveAddressValue (thresholdAdd a b c).1 +
      2^a.length * bitNat (thresholdAdd a b c).2 =
    archiveAddressValue a + archiveAddressValue b + bitNat c := by
  induction a generalizing b c with
  | nil =>
    have e : b=[] := List.length_eq_zero_iff.mp (by simpa using len.symm)
    subst b
    simp [thresholdAdd,archiveAddressValue]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      let p := thresholdAdder x y c
      let r := thresholdAdd xs ys p.2
      have h : archiveAddressValue r.1 + 2^xs.length*bitNat r.2 =
          archiveAddressValue xs + archiveAddressValue ys + bitNat p.2 :=
        ih ys p.2 len
      have hbit : bitNat p.1+2*bitNat p.2=bitNat x+bitNat y+bitNat c :=
        thresholdAdder_exact x y c
      change bitNat p.1+2*archiveAddressValue r.1+
          2^(xs.length+1)*bitNat r.2 =
        bitNat x+2*archiveAddressValue xs+
          (bitNat y+2*archiveAddressValue ys)+bitNat c
      rw [pow_succ]
      calc
        bitNat p.1+2*archiveAddressValue r.1+
            (2^xs.length*2)*bitNat r.2 =
          bitNat p.1+2*(archiveAddressValue r.1+2^xs.length*bitNat r.2) := by ring
        _ = _ := by rw [h]; omega

def repeatedThresholdAdd (p : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => repeatedThresholdAdd p j+p

theorem repeatedThresholdAdd_exact (p j : Nat) :
    repeatedThresholdAdd p j = p*j := by
  induction j with
  | zero => simp [repeatedThresholdAdd]
  | succ j ih => simp [repeatedThresholdAdd,ih,Nat.mul_succ]

def thresholdPower (c : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => repeatedThresholdAdd (thresholdPower c j) c

theorem thresholdPower_exact (c b : Nat) : thresholdPower c b=c^b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [thresholdPower,repeatedThresholdAdd_exact,ih,pow_succ]

theorem thresholdOverflow_sound (n c j b : Nat) (hc : 1≤c) (hj : j≤b)
    (overflow : 2^(n+1) ≤ c^j) : 2^n < c^b := by
  have p : 1≤c^(b-j) := by
    have h : 0<c^(b-j) := pow_pos (by omega) _
    omega
  have h : c^j ≤ c^b := calc
    c^j = c^j*1 := by simp
    _ ≤ c^j*c^(b-j) := Nat.mul_le_mul_left _ p
    _ = c^b := by rw [← pow_add]; congr 1; omega
  have pos : 0<2^n := by positivity
  rw [pow_succ] at overflow
  omega

theorem physicalThreshold_sandwich (n b s : Nat) (hb : 0<b)
    (passed : thresholdPower s b≤2^n)
    (failed : 2^n<thresholdPower (s+1) b) :
    threshold ((1 : ℝ)/(b : ℝ)) n=s := by
  rw [thresholdPower_exact] at passed failed
  simpa using rationalThresholdSandwich 1 b n s hb (by simpa using passed) (by simpa using failed)

-- Uniform exponent, even though the finite control and coefficient
-- depend on b. This consumes the actual phase-clock ceiling once
-- the table-to-tape induction supplies it.
theorem thresholdInit_cubic (n s b work : Nat) (hn : 1≤n) (hs : 1≤s)
    (bound : work≤100*(b+1)*(n+2)*(s+2)^2) :
    work≤100*(b+1)*(n+s+1)^3 := by
  have a : n+2≤n+s+1 := by omega
  have d : s+2≤n+s+1 := by omega
  calc
    work ≤ 100*(b+1)*(n+2)*(s+2)^2 := bound
    _ ≤ 100*(b+1)*(n+s+1)*(n+s+1)^2 := by gcongr
    _ = 100*(b+1)*(n+s+1)^3 := by ring

#print axioms thresholdAdd_exact
#print axioms thresholdPower_exact
#print axioms thresholdOverflow_sound
#print axioms physicalThreshold_sandwich
#print axioms thresholdInit_cubic
end MCSP
end PNPTerminalConsumerLeaves


/-! §84: physical stage resource composition. Exact local phase contracts
are still required at emitted-table level. Johl Brown / DASHI agent-assisted;
classical polynomial composition, metered postcondition/write-footprint
pattern from Anthropic Asm/Metered and PEqualNP comp_time (see audit). -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

-- A stage has two separate envelopes; duration never substitutes for
-- a write footprint and vice versa.
structure PhaseEnvelope where
  extentDegree : Nat
  timeDegree : Nat

def h2StageEnvelopes (e : Nat) : List PhaseEnvelope :=
  [⟨6,12⟩,⟨12,24⟩,⟨12*e,24*e⟩,⟨72*e,144*e⟩,
   ⟨144*e,288*e⟩,⟨288*e,576*e⟩,⟨288*e*e,288*e*(4*e+1)⟩,
   ⟨576*e*e,1440*e*e⟩]

theorem h2StageEnvelopes_bound (e : Nat) (he : 1≤e)
    (p : PhaseEnvelope) (hp : p∈h2StageEnvelopes e) :
    p.extentDegree≤1440*e*e ∧ p.timeDegree≤1440*e*e := by
  have h : e≤e*e := by
    calc
      e = e*1 := by simp
      _ ≤ e*e := Nat.mul_le_mul_left e he
  simp only [h2StageEnvelopes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [PhaseEnvelope.extentDegree,PhaseEnvelope.timeDegree] <;>
    constructor <;> nlinarith

-- A fresh local frame may require a larger high-water mark, but its
-- completed retirement does not append a new permanent frame.
def highWater (W : Nat) : List Nat → Nat
  | [] => W
  | x::xs => highWater (max W x) xs

theorem highWater_bounded (W B : Nat) (sizes : List Nat)
    (hW : W≤B) (each : ∀ x∈sizes, x≤B) :
    highWater W sizes≤B := by
  induction sizes generalizing W with
  | nil => exact hW
  | cons x xs ih =>
    apply ih (max W x) (max_le hW (each x (by simp)))
    intro y hy
    exact each y (List.mem_cons_of_mem _ hy)

theorem h2Pow_mono (X a d : Nat) (hX : 1≤X) (h : a≤d) :
    X^a≤X^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have pos : 1≤X^k := by
    have q : 0<X^k := pow_pos (by omega) _
    omega
  rw [pow_add]
  simpa using Nat.mul_le_mul_left (X^a) pos

-- Aggregate already proved physical phases. The hypotheses refer to
-- actual logical transitions and actual relative extent, not host
-- dispatches; the final negative call must also include abort cost.
theorem h2AggregateClock (n s b d C N init U W work : Nat)
    (hN : 1≤N) (hd : 3≤d)
    (hi : init≤100*(b+1)*(n+s+1)^3)
    (hu : U≤C*(n+s+1)^d) (hw : W≤C*(n+s+1)^d)
    (total : work≤(2*n+4)*N+n*n+5*n+7+init+N*(U+4*W+4)+1) :
    work≤(24+5*C+100*(b+1))*N*(n+s+1)^d := by
  let X := n+s+1
  let Y := X^d
  have hX : 1≤X := by dsimp [X]; omega
  have hx : n≤X := by dsimp [X]; omega
  have hY : 1≤Y := by
    dsimp [Y]; have h : 0<X^d := pow_pos (by omega) _
    omega
  have h1 : X≤Y := by
    simpa [Y] using h2Pow_mono X 1 d hX (by omega)
  have h2 : X*X≤Y := by
    simpa [Y,pow_two] using h2Pow_mono X 2 d hX (by omega)
  have h3 : X^3≤Y := h2Pow_mono X 3 d hX hd
  have hNY : Y≤N*Y := by
    simpa using Nat.mul_le_mul_right Y hN
  have hnY : n≤Y := hx.trans h1
  have hn2 : n*n≤Y := (Nat.mul_le_mul hx hx).trans h2
  have archiveA : (2*n+4)*N≤6*N*Y := by
    calc
      (2*n+4)*N ≤ (6*Y)*N := Nat.mul_le_mul_right N (by omega)
      _ = 6*N*Y := by ring
  have archiveB : n*n+5*n+7≤13*N*Y := by
    have v : n*n+5*n+7≤13*Y := by omega
    calc
      _ ≤ 13*Y := v
      _ ≤ 13*(N*Y) := Nat.mul_le_mul_left _ hNY
      _ = _ := by ring
  have initB : init≤100*(b+1)*N*Y := by
    calc
      init ≤ 100*(b+1)*X^3 := hi
      _ ≤ 100*(b+1)*Y := Nat.mul_le_mul_left _ h3
      _ ≤ 100*(b+1)*(N*Y) := Nat.mul_le_mul_left _ hNY
      _ = _ := by ring
  have localB : N*(U+4*W+4)≤(5*C+4)*N*Y := by
    have v : U+4*W+4≤(5*C+4)*Y := by
      change U≤C*Y at hu
      change W≤C*Y at hw
      nlinarith
    calc
      _ ≤ N*((5*C+4)*Y) := Nat.mul_le_mul_left _ v
      _ = _ := by ring
  have last : 1≤N*Y := hY.trans hNY
  calc
    work ≤ (2*n+4)*N+n*n+5*n+7+init+N*(U+4*W+4)+1 := total
    _ ≤ 6*N*Y+13*N*Y+100*(b+1)*N*Y+(5*C+4)*N*Y+N*Y := by omega
    _ = (24+5*C+100*(b+1))*N*(n+s+1)^d := by dsimp [Y,X]; ring

-- Acceptance padding under the original deterministic transition.
-- Once accept is reached, it cannot be lost by extending the clock.
theorem h2Absorbing_iterate {State : Type} (step : State → State)
    (accept : State) (stable : step accept=accept) (k : Nat) :
    (step^[k]) accept=accept := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,stable]

#print axioms h2StageEnvelopes_bound
#print axioms highWater_bounded
#print axioms h2AggregateClock
#print axioms h2Absorbing_iterate
end MCSP
end PNPTerminalConsumerLeaves


/-! §84: the exact three-way physical receiver must discharge UNKNOWN
before it is erased to the existing Boolean/Option merge ABI.
These lemmas do not assert that the physical table meets the premise. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

def receiptMerge {n : Nat}
    (receive : Circuit → Fin (2^n) → Bool → LocalReceipt) :
    MergeProcedure n := fun old k b =>
  match receive old k b with
  | .witness C => some C
  | .empty => none
  | .unknown => none

theorem receiptMerge_exact {n : Nat} (s : Nat)
    (receive : Circuit → Fin (2^n) → Bool → LocalReceipt)
    (exact : ∀ old k b, localReceiptExact s old k b (receive old k b))
    (total : ∀ old k b, receive old k b ≠ .unknown) :
    mergeProcedureExact s (receiptMerge receive) := by
  intro old k b
  have h := exact old k b
  have t := total old k b
  cases e : receive old k b with
  | witness C => simpa [receiptMerge,e,localReceiptExact] using h
  | empty => simpa [receiptMerge,e,localReceiptExact] using h
  | unknown => exact False.elim (t e)

theorem receiptMerge_full {n : Nat} (hn : 0<n) (s : Nat) (x : Table n)
    (receive : Circuit → Fin (2^n) → Bool → LocalReceipt)
    (exact : ∀ old k b, localReceiptExact s old k b (receive old k b))
    (total : ∀ old k b, receive old k b ≠ .unknown) :
    (∃ C, prefixRun x (receiptMerge receive) (2^n) = some C) ↔ Low n s x :=
  prefixRun_full_exact hn s x _ (receiptMerge_exact s receive exact total)

-- Native diagnostic receipt is not a negative decision.
theorem unknown_not_boolean_reject (old : Circuit) (k : Nat) :
    (retainedCommit old k .unknown).2.2 = none ∧
    (retainedCommit old k .empty).2.2 = some false := by
  exact ⟨rfl,rfl⟩

#print axioms receiptMerge_exact
#print axioms receiptMerge_full
#print axioms unknown_not_boolean_reject
end MCSP
end PNPTerminalConsumerLeaves


/-! §85: reachable consumer sufficiency on the ORIGINAL prefix recurrence.
Johl Brown / DASHI, agent-assisted. Reuse the existing ConsumerDescent /
future-safe geometry, with original MergeFits and PrefixFits as semantic
owners. Equality of extension languages does not imply equality of selected
witness circuits, actual physical paths, or resource expenditure. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

-- The consumer is the full candidate-extension predicate, not the syntax
-- of the incumbent. Both legal incumbents realize the identical prefix.
theorem h2MergeConsumer_samePrefix {n : Nat} (s : Nat)
    (x : Table n) (k : Fin (2^n)) (old other C : Circuit)
    (left : PrefixFits s k.val x old)
    (right : PrefixFits s k.val x other) :
    MergeFits s old k (x k) C ↔ MergeFits s other k (x k) C :=
  (mergeFits_iff_prefixFits s x k old C left).trans
    (mergeFits_iff_prefixFits s x k other C right).symm

-- In particular a certified empty receipt is independent of the choice
-- of legal incumbent on the same original prefix fibre.
theorem h2EmptyConsumer_samePrefix {n : Nat} (s : Nat)
    (x : Table n) (k : Fin (2^n)) (old other : Circuit)
    (left : PrefixFits s k.val x old)
    (right : PrefixFits s k.val x other) :
    (¬ ∃ C, MergeFits s old k (x k) C) ↔
      (¬ ∃ C, MergeFits s other k (x k) C) := by
  constructor
  · intro no h
    obtain ⟨C,hC⟩ := h
    exact no ⟨C,(h2MergeConsumer_samePrefix s x k old other C left right).2 hC⟩
  · intro no h
    obtain ⟨C,hC⟩ := h
    exact no ⟨C,(h2MergeConsumer_samePrefix s x k old other C left right).1 hC⟩

-- Unlike receiptMerge_exact, the local premise is only on legal prefix
-- boundaries, with the actual next bit. Malformed/off-fibre calls need
-- not be turned into Boolean rejection. UNKNOWN still cannot occur there.
theorem h2PrefixRun_admitted {n : Nat} (hn : 0<n) (s : Nat)
    (x : Table n) (receive : Circuit → Fin (2^n) → Bool → LocalReceipt)
    (admitted : ∀ old (i : Fin (2^n)), PrefixFits s i.val x old →
      localReceiptExact s old i (x i) (receive old i (x i)) ∧
        receive old i (x i) ≠ .unknown)
    (k : Nat) (hk : k≤2^n) :
    prefixResult s k x (prefixRun x (receiptMerge receive) k) := by
  induction k with
  | zero =>
    change PrefixFits s 0 x ⟨[],0⟩
    refine ⟨?_,by simp,?_⟩
    · simp [legalStandard,legalGates,hn]
    · intro i hi
      omega
  | succ k ih =>
    have hlt : k < 2^n := by omega
    have prev := ih (by omega)
    let i : Fin (2^n) := ⟨k,hlt⟩
    cases ep : prefixRun x (receiptMerge receive) k with
    | none =>
      have empty : ¬ ∃ C, PrefixFits s k x C := by
        simpa [ep,prefixResult] using prev
      have step : prefixRun x (receiptMerge receive) (k+1) = none := by
        simp [prefixRun,hlt,ep]
      rw [step]
      change ¬ ∃ C, PrefixFits s (k+1) x C
      rintro ⟨C,legal,cap,agree⟩
      exact empty ⟨C,legal,cap,fun j hj => agree j (by omega)⟩
    | some old =>
      have prior : PrefixFits s i.val x old := by
        simpa [ep,prefixResult,i] using prev
      have step : prefixRun x (receiptMerge receive) (k+1) =
          receiptMerge receive old i (x i) := by
        simp [prefixRun,hlt,ep,i]
      rw [step]
      obtain ⟨valid,total⟩ := admitted old i prior
      cases er : receive old i (x i) with
      | unknown => exact False.elim (total er)
      | empty =>
        have empty : ¬ ∃ C, MergeFits s old i (x i) C := by
          simpa [er,localReceiptExact] using valid
        simp only [receiptMerge,er,prefixResult]
        rintro ⟨C,hC⟩
        exact empty ⟨C,(mergeFits_iff_prefixFits s x i old C prior).2 hC⟩
      | witness C =>
        have good : MergeFits s old i (x i) C := by
          simpa [er,localReceiptExact] using valid
        simpa [receiptMerge,er,prefixResult,i] using
          (mergeFits_iff_prefixFits s x i old C prior).1 good

theorem h2PrefixFull_admitted {n : Nat} (hn : 0<n) (s : Nat)
    (x : Table n) (receive : Circuit → Fin (2^n) → Bool → LocalReceipt)
    (admitted : ∀ old (i : Fin (2^n)), PrefixFits s i.val x old →
      localReceiptExact s old i (x i) (receive old i (x i)) ∧
        receive old i (x i) ≠ .unknown) :
    (∃ C, prefixRun x (receiptMerge receive) (2^n) = some C) ↔ Low n s x := by
  have h := h2PrefixRun_admitted hn s x receive admitted (2^n) (le_refl _)
  cases e : prefixRun x (receiptMerge receive) (2^n) with
  | none =>
    have empty : ¬ ∃ C, PrefixFits s (2^n) x C := by
      simpa [e,prefixResult] using h
    have high : ¬ Low n s x := fun low =>
      empty ((prefixFull_iff_low s x).2 low)
    simp [high]
  | some C =>
    have good : PrefixFits s (2^n) x C := by
      simpa [e,prefixResult] using h
    have low := (prefixFull_iff_low s x).1 ⟨C,good⟩
    simp [low]

-- Finite fixed-degree Cartesian odometer: count independently of
-- concrete mask alphabet size. This is the arithmetic receiver, not a
-- correspondence proof for the emitter's digit/carry transition rows.
def h2OdometerCount (radix : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => radix * h2OdometerCount radix d

theorem h2OdometerCount_exact (radix d : Nat) :
    h2OdometerCount radix d = radix^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [h2OdometerCount,ih,pow_succ,Nat.mul_comm]

#print axioms h2MergeConsumer_samePrefix
#print axioms h2EmptyConsumer_samePrefix
#print axioms h2PrefixRun_admitted
#print axioms h2PrefixFull_admitted
#print axioms h2OdometerCount_exact
end MCSP
end PNPTerminalConsumerLeaves


/-! §86: exact arithmetic meter of the original Cartesian clock rows.
Johl Brown / DASHI agent-assisted. The source-level row derivation is in
the terminal roadmap. This arithmetic is not itself the emitted-machine
simulation or the calibrated H lower bound. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

-- Counts lower-coordinate wraps, including the terminal overflow.
def h2ClockWraps (radix : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, J => J/radix + h2ClockWraps radix d (J/radix)

theorem h2ClockWraps_bound (radix d J : Nat) :
    h2ClockWraps radix d J ≤ d*J := by
  induction d generalizing J with
  | zero => simp [h2ClockWraps]
  | succ d ih =>
    have h : J/radix ≤ J := Nat.div_le_self _ _
    calc
      h2ClockWraps radix (d+1) J
          = J/radix + h2ClockWraps radix d (J/radix) := rfl
      _ ≤ J + d*J :=
        Nat.add_le_add h ((ih (J/radix)).trans (Nat.mul_le_mul_left d h))
      _ = (d+1)*J := by ring

-- J = (L+1)^p. No host indexed skips are subtracted.
def h2ClockRowMeter (c p L J : Nat) : Nat :=
  L+3 + J*(c+L+3) + (J-1)*(L+5) + c*J*J +
    (2*L+3)*h2ClockWraps (L+1) p J

theorem h2ClockRowMeter_bound (c p L J : Nat) (hc : 1≤c) (hJ : 1≤J) :
    h2ClockRowMeter c p L J ≤ 20*(p+1)*(L+c*J+2)*(c*J+1) := by
  let T := c*J
  let B := L+T+2
  have hJT : J≤T := by
    dsimp [T]
    simpa using Nat.mul_le_mul_right J hc
  have hcT : c≤T := by
    dsimp [T]
    simpa using Nat.mul_le_mul_left c hJ
  have hTB : T≤B := by dsimp [B]; omega
  have h1 : L+3≤2*B := by dsimp [B]; omega
  have h2 : c+L+3≤2*B := by dsimp [B]; omega
  have h3 : L+5≤3*B := by dsimp [B]; omega
  have h4 : 2*L+3≤2*B := by dsimp [B]; omega
  have a : J*(c+L+3)≤T*(2*B) := Nat.mul_le_mul hJT h2
  have b : (J-1)*(L+5)≤T*(3*B) :=
    Nat.mul_le_mul ((Nat.sub_le _ _).trans hJT) h3
  have c' : c*J*J≤T*B :=
    Nat.mul_le_mul_left T (hJT.trans hTB)
  have w : h2ClockWraps (L+1) p J≤p*T :=
    (h2ClockWraps_bound (L+1) p J).trans (Nat.mul_le_mul_left p hJT)
  have e : (2*L+3)*h2ClockWraps (L+1) p J≤(2*B)*(p*T) :=
    Nat.mul_le_mul h4 w
  calc
    h2ClockRowMeter c p L J ≤ 2*B+T*(2*B)+T*(3*B)+T*B+(2*B)*(p*T) := by
      unfold h2ClockRowMeter
      omega
    _ ≤ 20*(p+1)*B*(T+1) := by
      have eq : 20*(p+1)*B*(T+1) =
          (2*B+T*(2*B)+T*(3*B)+T*B+(2*B)*(p*T)) +
          (20*p*B+18*p*B*T+18*B+14*B*T) := by ring
      rw [eq]
      exact Nat.le_add_right _ _
    _ = _ := rfl

#print axioms h2ClockWraps_bound
#print axioms h2ClockRowMeter_bound
end MCSP
end PNPTerminalConsumerLeaves


/-! §87: directly consume the original three terminal routes, not
new terminal definitions. Johl Brown / DASHI agent-assisted.
Classical finite descent, fooling sets and polynomial composition
are prior art; existing original CNF and MCSP owners are reused. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain

-- Multiplicity matters: retain every original clause occurrence.
theorem terminalNoBreak_defect_le {n : Nat} (F : CNF n)
    (x y : Assignment n)
    (keep : ∀ c∈F, evalClause x c=true → evalClause y c=true) :
    defectCount F y ≤ defectCount F x := by
  induction F with
  | nil => simp [defectCount]
  | cons c cs ih =>
    have tail := ih (fun z hz => keep z (List.mem_cons_of_mem _ hz))
    cases hx : evalClause x c with
    | true =>
      have hy := keep c (by simp) hx
      simpa [defectCount,hx,hy] using tail
    | false =>
      cases hy : evalClause y c <;>
        simp [defectCount,hx,hy] at tail ⊢ <;> omega

theorem terminalProductive_strict {n : Nat} (F : CNF n)
    (x y : Assignment n) (move : productiveMove F x y) :
    defectCount F y < defectCount F x := by
  obtain ⟨keep,c,hc,hx,hy⟩ := move
  induction F with
  | nil => simp at hc
  | cons d ds ih =>
    have tk : ∀ z∈ds, evalClause x z=true → evalClause y z=true :=
      fun z hz => keep z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hc with eq | mem
    · subst d
      have tail := terminalNoBreak_defect_le ds x y tk
      simp [defectCount,hx,hy] at tail ⊢
      omega
    · have tail := ih tk mem
      cases hd : evalClause x d with
      | true =>
        have he := keep d (by simp) hd
        simpa [defectCount,hd,he] using tail
      | false =>
        cases he : evalClause y d <;>
          simp [defectCount,hd,he] at tail ⊢ <;> omega

-- On an inhabited original source, the next productive query is
-- inhabited at EVERY nonzero-defect incumbent, not just planted ones.
theorem terminalProductive_exists {n : Nat} (F : CNF n)
    (x w : Assignment n) (sat : Sat F w) (bad : 0<defectCount F x) :
    productiveMove F x w := by
  have notsat : ¬ Sat F x := fun h => by
    have z := (defectCount_zero_iff F x).2 h
    omega
  have broken : ∃ c∈F, evalClause x c=false := by
    classical
    by_contra no
    apply notsat
    intro c hc
    apply evalClause_witness.mp
    cases e : evalClause x c with
    | true => rfl
    | false => exact False.elim (no ⟨c,hc,e⟩)
  obtain ⟨c,hc,hx⟩ := broken
  exact ⟨fun d hd _ => evalClause_witness.mpr (sat d hd),
    c,hc,hx,evalClause_witness.mpr (sat c hc)⟩

-- Bounded, executable semantic receiver. Refusal is NONE, not UNSAT.
-- The query is the existing retainedAt ++ [repairAt] producer.
def terminalRepairRun {n : Nat} (F : CNF n)
    (acquire : Assignment n → Option (Assignment n)) :
    Nat → Assignment n → Option (Assignment n)
  | 0, x => if defectCount F x = 0 then some x else none
  | fuel+1, x =>
    if defectCount F x = 0 then some x
    else (acquire x).bind (terminalRepairRun F acquire fuel)

theorem terminalRepairRun_sound {n : Nat} (F : CNF n)
    (acquire : Assignment n → Option (Assignment n))
    (fuel : Nat) (x y : Assignment n)
    (out : terminalRepairRun F acquire fuel x = some y) : Sat F y := by
  induction fuel generalizing x with
  | zero =>
    by_cases h : defectCount F x=0
    · have e : x=y := by simpa [terminalRepairRun,h] using out
      subst y
      exact (defectCount_zero_iff F x).1 h
    · simp [terminalRepairRun,h] at out
  | succ k ih =>
    by_cases h : defectCount F x=0
    · have e : x=y := by simpa [terminalRepairRun,h] using out
      subst y
      exact (defectCount_zero_iff F x).1 h
    · cases e : acquire x with
      | none => simp [terminalRepairRun,h,e] at out
      | some z =>
        apply ih z
        simpa [terminalRepairRun,h,e] using out

theorem terminalRepairRun_complete {n : Nat} (F : CNF n)
    (acquire : Assignment n → Option (Assignment n))
    (paidQuery : ∀ x, 0<defectCount F x →
      ∃ y, acquire x=some y ∧ Sat (retainedAt F x ++ [repairAt F x]) y)
    (fuel : Nat) (x : Assignment n) (cap : defectCount F x≤fuel) :
    ∃ y, terminalRepairRun F acquire fuel x=some y ∧ Sat F y := by
  induction fuel generalizing x with
  | zero =>
    have h : defectCount F x=0 := by omega
    exact ⟨x,by simp [terminalRepairRun,h],(defectCount_zero_iff F x).1 h⟩
  | succ k ih =>
    by_cases h : defectCount F x=0
    · exact ⟨x,by simp [terminalRepairRun,h],(defectCount_zero_iff F x).1 h⟩
    · obtain ⟨z,ez,sz⟩ := paidQuery x (by omega)
      have strict := terminalProductive_strict F x z
        ((productiveSufficient_exact F x z).1 sz)
      obtain ⟨y,ey,sy⟩ := ih z (by omega)
      exact ⟨y,by simpa [terminalRepairRun,h,ez] using ey,sy⟩

-- Direct S receiver: only the forward paid coverage is needed.
-- Neither finite patch nor canonical realization is needed in this
-- direction; no arbitrary failed diagnostic becomes an inhabited miss.
theorem terminalCanonicalMisses_to_S {Code : Type} (run : Interpreter Code)
    (raw : CanonicalRaw)
    (covers : ∀ e c k, ∃ j L, ∀ F : Source, L ≤ grade F →
      hit run e c k F → score (raw j F.1) F.2 = true)
    (misses : CanonicalMisses raw) : S run := by
  intro e c k L
  obtain ⟨j,K,cover⟩ := covers e c k
  obtain ⟨F,large,sat,miss⟩ := misses j (max L K)
  refine ⟨F,(le_max_left L K).trans large,sat,?_⟩
  intro h
  have yes := cover F ((le_max_right L K).trans large) h
  rw [miss] at yes
  contradiction

-- Reverse direction only requires actual canonical realization.
theorem terminalS_to_CanonicalMisses {Code : Type} (run : Interpreter Code)
    (raw : CanonicalRaw)
    (realizes : ∀ j, ∃ e c k, ∀ F : Source,
      score (raw j F.1) F.2=true → hit run e c k F)
    (separate : S run) : CanonicalMisses raw := by
  intro j L
  obtain ⟨e,c,k,pull⟩ := realizes j
  obtain ⟨F,large,sat,miss⟩ := separate e c k L
  refine ⟨F,large,sat,?_⟩
  cases h : score (raw j F.1) F.2 with
  | false => rfl
  | true => exact False.elim (miss (pull F h))

namespace MCSP

-- Actual same-run fooling set. A compressed cut code must retain the
-- FULL configuration on these traces. If it has too few values then
-- there is a genuine failure of the original machine at its clock.
-- Neither existence of a sufficiently large source family nor an
-- all-machine time-to-cut-capacity bound is supplied here.
theorem terminalCutCapacity_failure {n : Nat} (mu : ℝ)
    (M : Machine) (c k : Nat) {I K : Type} [Fintype I] [Fintype K]
    (X : I → Table n) (Z : I → I → Table n) (t : I → Nat)
    (code : I → K)
    (low : ∀ i, Low n (threshold mu n) (X i))
    (time : ∀ i, t i ≤ nearClock c n)
    (before : ∀ i j, j<t i → (traceAt M (X i) j).cursor<k)
    (after : ∀ i, k≤(traceAt M (X i) (t i)).cursor)
    (left : ∀ i j (a : Fin (2^n)), a.val<k → Z i j a=X i a)
    (right : ∀ i j (a : Fin (2^n)), k≤a.val → Z i j a=X j a)
    (high : ∀ i j, i≠j → ¬ Low n (threshold mu n) (Z i j))
    (faithful : ∀ i j, code i=code j →
      traceAt M (X i) (t i)=traceAt M (X j) (t j))
    (small : Fintype.card K<Fintype.card I) :
    ∃ x : Table n, Failure mu M c n x := by
  classical
  by_contra no
  have correct : ∀ x : Table n, ¬ Failure mu M c n x :=
    fun x h => no ⟨x,h⟩
  have accept : ∀ i, run M (nearClock c n) (X i)=some true := by
    intro i
    by_contra bad
    exact correct (X i) ((failure_iff_three_arms mu M c n (X i)).2
      (Or.inl ⟨low i,bad⟩))
  have inject : Function.Injective code := by
    intro i j eq
    by_contra distinct
    rcases le_total (t i) (t j) with h | h
    · exact correct (Z i j) (midpoint_collision_failure mu M
        (X i) (X j) (Z i j) c k (t i) (t j) h (time j)
        (left i j) (right i j) (before i) (after j)
        (faithful i j eq) (accept j) (high i j distinct))
    · exact correct (Z j i) (midpoint_collision_failure mu M
        (X j) (X i) (Z j i) c k (t j) (t i) h (time i)
        (left j i) (right j i) (before j) (after i)
        (faithful j i eq.symm) (accept i) (high j i (Ne.symm distinct)))
  have bound := Fintype.card_le_of_injective code inject
  omega

-- Direct H2 composition: no new exponent depending on the denominator.
theorem terminalAggregatePower (n s b d C N init U W work : Nat)
    (hN : N=2^n) (hd : 3≤d) (hs : 1≤s) (hn : n+1≤s)
    (hb : 100*d≤b) (root : s^b≤2^n)
    (hi : init≤100*(b+1)*(n+s+1)^3)
    (hu : U≤C*(n+s+1)^d) (hw : W≤C*(n+s+1)^d)
    (total : work≤(2*n+4)*N+n*n+5*n+7+init+N*(U+4*W+4)+1) :
    work^100 ≤ ((24+5*C+100*(b+1))*2^d)^100*2^(101*n) := by
  subst N
  have pos : 1≤(2:Nat)^n := by positivity
  exact calibratedWorkPower n s d b (24+5*C+100*(b+1)) work hs hn hb root
    (h2AggregateClock n s b d C (2^n) init U W work pos hd hi hu hw total)

#print axioms terminalNoBreak_defect_le
#print axioms terminalProductive_strict
#print axioms terminalProductive_exists
#print axioms terminalRepairRun_sound
#print axioms terminalRepairRun_complete
#print axioms terminalCanonicalMisses_to_S
#print axioms terminalS_to_CanonicalMisses
#print axioms terminalCutCapacity_failure
#print axioms terminalAggregatePower
end MCSP
end PNPTerminalConsumerLeaves


/-! §88: original actual online tape: crossing receipts and physical
charge, not full-configuration equality. Johl Brown / DASHI agent-assisted.
Classical crossing sequences and counting prior art. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

def actualCrosses {n : Nat} (M : Machine) (x : Table n) (b : Int) (t : Nat) : Prop :=
  ((traceAt M x t).head≤b ∧ b<(traceAt M x (t+1)).head) ∨
  (b<(traceAt M x t).head ∧ (traceAt M x (t+1)).head≤b)

-- Sparse timestamped receipt. The head coordinate is retained for
-- explicit ControlEq, not charged as a full tape snapshot.
noncomputable def actualCutReceipt {n : Nat} (M : Machine) (x : Table n)
    (b : Int) (t : Nat) :
    Option (Sum Bool (Fin (M.extraStates+1)) × Int × Nat) := by
  classical
  exact if actualCrosses M x b t then
    some ((traceAt M x (t+1)).state,
      (traceAt M x (t+1)).head,(traceAt M x (t+1)).cursor)
  else none

theorem actualReceipt_crosses {n : Nat} (M : Machine) (X Y : Table n)
    (b : Int) (t : Nat)
    (eq : actualCutReceipt M X b t=actualCutReceipt M Y b t) :
    actualCrosses M X b t ↔ actualCrosses M Y b t := by
  classical
  by_cases hx : actualCrosses M X b t <;>
    by_cases hy : actualCrosses M Y b t <;>
    simp [actualCutReceipt,hx,hy] at eq ⊢

theorem actualReceipt_control {n : Nat} (M : Machine) (X Y : Table n)
    (b : Int) (t : Nat)
    (eq : actualCutReceipt M X b t=actualCutReceipt M Y b t)
    (cross : actualCrosses M X b t) :
    ControlEq (traceAt M X (t+1)) (traceAt M Y (t+1)) := by
  classical
  have hy := (actualReceipt_crosses M X Y b t eq).1 cross
  have e : ((traceAt M X (t+1)).state,
      (traceAt M X (t+1)).head,(traceAt M X (t+1)).cursor) =
      ((traceAt M Y (t+1)).state,
      (traceAt M Y (t+1)).head,(traceAt M Y (t+1)).cursor) := by
    simpa [actualCutReceipt,cross,hy] using eq
  exact ⟨congrArg Prod.fst e,congrArg (fun z => z.2.1) e,
    congrArg (fun z => z.2.2) e⟩

-- Side synchronization follows from actual matched crossing events
-- and the original common initial head, not a separate oracle.
theorem actualReceipt_side {n : Nat} (M : Machine) (X Y : Table n)
    (b T : Nat) (cut : Int)
    (eq : ∀ t, t<T → actualCutReceipt M X cut t=actualCutReceipt M Y cut t)
    (hb : b≤T) :
    (traceAt M X b).head≤cut ↔ (traceAt M Y b).head≤cut := by
  induction b with
  | zero => rfl
  | succ t ih =>
    have prev := ih (by omega)
    have crossing := actualReceipt_crosses M X Y cut t (eq t (by omega))
    unfold actualCrosses at crossing
    by_cases a : (traceAt M X t).head≤cut <;>
      by_cases c : (traceAt M X (t+1)).head≤cut <;>
      by_cases d : (traceAt M Y t).head≤cut <;>
      by_cases e : (traceAt M Y (t+1)).head≤cut <;>
      simp_all [not_le]

theorem actualReceipt_splice {n : Nat} (M : Machine) (X Y Z : Table n)
    (cut : Int) (T : Nat)
    (eq : ∀ t, t<T → actualCutReceipt M X cut t=actualCutReceipt M Y cut t)
    (readL : ∀ t, t<T → (traceAt M X t).head≤cut →
      ∀ q, (traceAt M X t).state=Sum.inr q →
        inputAt Z (traceAt M X t).cursor=inputAt X (traceAt M X t).cursor)
    (readR : ∀ t, t<T → cut<(traceAt M X t).head →
      ∀ q, (traceAt M Y t).state=Sum.inr q →
        inputAt Z (traceAt M Y t).cursor=inputAt Y (traceAt M Y t).cursor)
    (hx : run M T X=some true) (hy : run M T Y=some true) :
    run M T Z=some true := by
  apply online_splice_accept M X Y Z cut T
  · intro t ht
    exact actualReceipt_side M X Y t T cut eq ht
  · intro t ht crossing
    exact actualReceipt_control M X Y cut t (eq t ht) crossing
  · exact readL
  · exact readR
  · exact hx
  · exact hy

-- Actual one event per physical step (including frozen terminal ticks,
-- which yield no event). No inferred logical graph-edge charge.
def actualCrossEvents {n : Nat} (M : Machine) (x : Table n) : Nat → List (Option Int)
  | 0 => []
  | t+1 => PNPMultiCutCrossing.crossingEvent
      (traceAt M x t).head (traceAt M x (t+1)).head :: actualCrossEvents M x t

theorem actualCrossEvents_length {n : Nat} (M : Machine) (x : Table n) (T : Nat) :
    (actualCrossEvents M x T).length=T := by
  induction T with
  | zero => rfl
  | succ t ih => simp [actualCrossEvents,ih]

theorem actualCrossEvents_charge {n : Nat} (M : Machine) (x : Table n)
    (T : Nat) (cuts : Finset Int) :
    (∑ cut ∈ cuts, PNPMultiCutCrossing.cutCount cut (actualCrossEvents M x T))≤T := by
  calc
    _ ≤ (actualCrossEvents M x T).length :=
      PNPMultiCutCrossing.disjoint_cut_charge cuts (actualCrossEvents M x T)
    _ = T := actualCrossEvents_length M x T

theorem actualTick_unit {n : Nat} (M : Machine) (x : Table n) (z : Config M) :
    (tick M x z).head=z.head-1 ∨
    (tick M x z).head=z.head ∨ (tick M x z).head=z.head+1 := by
  cases h : z.state with
  | inl v => simp [tick,h]
  | inr q =>
    simp only [tick,h]
    unfold advance
    rcases hd : M.delta q (z.tape z.head) (inputAt x z.cursor) with ⟨st,w,mv,k⟩
    cases mv <;> simp [hd]

theorem actualCrosses_event {n : Nat} (M : Machine) (x : Table n)
    (b : Int) (t : Nat) :
    actualCrosses M x b t ↔
      PNPMultiCutCrossing.crossingEvent (traceAt M x t).head
        (traceAt M x (t+1)).head=some b := by
  have unit := actualTick_unit M x (traceAt M x t)
  change (traceAt M x (t+1)).head=(traceAt M x t).head-1 ∨
    (traceAt M x (t+1)).head=(traceAt M x t).head ∨
    (traceAt M x (t+1)).head=(traceAt M x t).head+1 at unit
  unfold actualCrosses
  rcases unit with h | h | h
  · rw [h,PNPMultiCutCrossing.left_event]
    simp only [Option.some.injEq]
    omega
  · rw [h,PNPMultiCutCrossing.stay_event]
    simp
  · rw [h,PNPMultiCutCrossing.right_event]
    simp only [Option.some.injEq]
    omega

#print axioms actualReceipt_splice
#print axioms actualCrossEvents_charge
#print axioms actualCrosses_event
end MCSP
end PNPTerminalConsumerLeaves


/-! §88: bound the actual sufficient query's source size on every
incumbent, rather than assuming a uniform query grade. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain

theorem productiveQuery_occurrenceBound {n : Nat} (F : CNF n)
    (x : Assignment n) :
    ((retainedAt F x).map (fun c => 1+c.length)).sum +
      (repairAt F x).length ≤
    (F.map (fun c => 1+c.length)).sum := by
  induction F with
  | nil => simp [retainedAt,repairAt]
  | cons c cs ih =>
    cases h : evalClause x c <;>
      simp [retainedAt,repairAt,h] at ih ⊢ <;> omega

theorem productiveQuery_gradeBound {n : Nat} (F : CNF n)
    (x : Assignment n) :
    grade ⟨n,retainedAt F x ++ [repairAt F x]⟩ ≤ grade ⟨n,F⟩+1 := by
  have h := productiveQuery_occurrenceBound F x
  simp only [grade,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

theorem terminalDefect_le_clauses {n : Nat} (F : CNF n) (x : Assignment n) :
    defectCount F x≤F.length :=
  List.length_filter_le _ _

theorem terminalRepairRun_clauseBudget {n : Nat} (F : CNF n)
    (acquire : Assignment n → Option (Assignment n))
    (paidQuery : ∀ x, 0<defectCount F x →
      ∃ y, acquire x=some y ∧ Sat (retainedAt F x ++ [repairAt F x]) y)
    (x : Assignment n) :
    ∃ y, terminalRepairRun F acquire F.length x=some y ∧ Sat F y :=
  terminalRepairRun_complete F acquire paidQuery F.length x
    (terminalDefect_le_clauses F x)

#print axioms productiveQuery_gradeBound
#print axioms terminalRepairRun_clauseBudget
end PNPTerminalConsumerLeaves


/-! §89: sparse timestamped actual receipt, exact physical length.
Johl Brown / DASHI agent-assisted; original online machine and
crossing event owner retained. No all-machine lower bound inferred. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

abbrev CrossingPayload (M : Machine) :=
  Sum Bool (Fin (M.extraStates+1)) × Int × Nat

noncomputable def sparseActualReceipt {n : Nat} (M : Machine)
    (x : Table n) (cut : Int) : Nat → List (Nat × CrossingPayload M)
  | 0 => []
  | t+1 =>
    match actualCutReceipt M x cut t with
    | none => sparseActualReceipt M x cut t
    | some r => (t,r)::sparseActualReceipt M x cut t

theorem sparseActualReceipt_mem {n : Nat} (M : Machine) (x : Table n)
    (cut : Int) (T t : Nat) (r : CrossingPayload M) :
    (t,r)∈sparseActualReceipt M x cut T ↔
      t<T ∧ actualCutReceipt M x cut t=some r := by
  classical
  induction T with
  | zero => simp [sparseActualReceipt]
  | succ k ih =>
    cases e : actualCutReceipt M x cut k with
    | none =>
      simp only [sparseActualReceipt,e,ih]
      constructor
      · rintro ⟨ht,hr⟩
        exact ⟨by omega,hr⟩
      · rintro ⟨ht,hr⟩
        have ne : t≠k := by
          intro he
          subst t
          rw [e] at hr
          contradiction
        exact ⟨by omega,hr⟩
    | some s =>
      simp only [sparseActualReceipt,e,List.mem_cons,ih,Prod.mk.injEq]
      constructor
      · rintro (⟨ht,hr⟩ | ⟨ht,hr⟩)
        · subst t
          subst r
          exact ⟨by omega,e⟩
        · exact ⟨by omega,hr⟩
      · rintro ⟨ht,hr⟩
        by_cases he : t=k
        · subst t
          rw [e] at hr
          exact Or.inl ⟨rfl,Option.some.inj hr.symm⟩
        · exact Or.inr ⟨by omega,hr⟩

theorem sparseActualReceipt_dense {n : Nat} (M : Machine)
    (X Y : Table n) (cut : Int) (T : Nat)
    (eq : sparseActualReceipt M X cut T=sparseActualReceipt M Y cut T) :
    ∀ t, t<T → actualCutReceipt M X cut t=actualCutReceipt M Y cut t := by
  intro t ht
  cases hx : actualCutReceipt M X cut t with
  | none =>
    cases hy : actualCutReceipt M Y cut t with
    | none => rfl
    | some s =>
      have m := (sparseActualReceipt_mem M Y cut T t s).2 ⟨ht,hy⟩
      rw [← eq] at m
      have bad := (sparseActualReceipt_mem M X cut T t s).1 m
      rw [hx] at bad
      simp at bad
  | some s =>
    have m := (sparseActualReceipt_mem M X cut T t s).2 ⟨ht,hx⟩
    rw [eq] at m
    exact ((sparseActualReceipt_mem M Y cut T t s).1 m).2.symm

theorem sparseActualReceipt_length {n : Nat} (M : Machine)
    (x : Table n) (cut : Int) (T : Nat) :
    (sparseActualReceipt M x cut T).length =
      PNPMultiCutCrossing.cutCount cut (actualCrossEvents M x T) := by
  classical
  induction T with
  | zero => rfl
  | succ t ih =>
    have h := actualCrosses_event M x cut t
    by_cases cross : actualCrosses M x cut t
    · have ev := h.mp cross
      simp [sparseActualReceipt,actualCutReceipt,cross,actualCrossEvents,
        PNPMultiCutCrossing.cutCount,ev,ih]
    · have ev : PNPMultiCutCrossing.crossingEvent (traceAt M x t).head
          (traceAt M x (t+1)).head≠some cut := fun e => cross (h.mpr e)
      simp [sparseActualReceipt,actualCutReceipt,cross,actualCrossEvents,
        PNPMultiCutCrossing.cutCount,ev,ih]

theorem sparseActualReceipt_charge {n : Nat} (M : Machine)
    (x : Table n) (T : Nat) (cuts : Finset Int) :
    (∑ cut ∈ cuts, (sparseActualReceipt M x cut T).length)≤T := by
  simpa only [sparseActualReceipt_length] using
    actualCrossEvents_charge M x T cuts

-- Unlike the dense per-time array, these receipts have exactly one
-- entry for each actual charged physical boundary crossing.
theorem sparseActualReceipt_splice {n : Nat} (M : Machine) (X Y Z : Table n)
    (cut : Int) (T : Nat)
    (eq : sparseActualReceipt M X cut T=sparseActualReceipt M Y cut T)
    (readL : ∀ t, t<T → (traceAt M X t).head≤cut →
      ∀ q, (traceAt M X t).state=Sum.inr q →
        inputAt Z (traceAt M X t).cursor=inputAt X (traceAt M X t).cursor)
    (readR : ∀ t, t<T → cut<(traceAt M X t).head →
      ∀ q, (traceAt M Y t).state=Sum.inr q →
        inputAt Z (traceAt M Y t).cursor=inputAt Y (traceAt M Y t).cursor)
    (hx : run M T X=some true) (hy : run M T Y=some true) :
    run M T Z=some true :=
  actualReceipt_splice M X Y Z cut T
    (sparseActualReceipt_dense M X Y cut T eq) readL readR hx hy

#print axioms sparseActualReceipt_dense
#print axioms sparseActualReceipt_length
#print axioms sparseActualReceipt_charge
#print axioms sparseActualReceipt_splice
end MCSP
end PNPTerminalConsumerLeaves


namespace PNPTerminalConsumerLeaves
namespace MCSP

theorem actualTick_cursor_bound {n : Nat} (M : Machine) (x : Table n)
    (z : Config M) (cap : z.cursor≤2^n) :
    (tick M x z).cursor≤2^n := by
  cases h : z.state with
  | inl v => simpa [tick,h] using cap
  | inr q =>
    simp only [tick,h]
    unfold advance
    rcases hd : M.delta q (z.tape z.head) (inputAt x z.cursor) with ⟨st,w,mv,k⟩
    simp only [hd]
    split <;> simp_all <;> omega

theorem actualTrace_cursor_bound {n : Nat} (M : Machine) (x : Table n)
    (t : Nat) : (traceAt M x t).cursor≤2^n := by
  induction t with
  | zero => simp [traceAt,replay,initial]
  | succ t ih =>
    exact actualTick_cursor_bound M x (traceAt M x t) ih

theorem actualCross_arrival {n : Nat} (M : Machine) (x : Table n)
    (cut : Int) (t : Nat) (cross : actualCrosses M x cut t) :
    (traceAt M x (t+1)).head=cut ∨
      (traceAt M x (t+1)).head=cut+1 := by
  have unit := actualTick_unit M x (traceAt M x t)
  change (traceAt M x (t+1)).head=(traceAt M x t).head-1 ∨
    (traceAt M x (t+1)).head=(traceAt M x t).head ∨
    (traceAt M x (t+1)).head=(traceAt M x t).head+1 at unit
  unfold actualCrosses at cross
  omega

-- Every actual sparse entry uses one timestamp, finite state,
-- one direction bit and a bounded original input cursor.
abbrev FiniteCrossing (M : Machine) (n T : Nat) :=
  Fin T × Sum Bool (Fin (M.extraStates+1)) × Bool × Fin (2^n+1)

noncomputable def sparseEntryCode {n : Nat} (M : Machine) (T : Nat)
    (cut : Int) (a : Nat × CrossingPayload M) : FiniteCrossing M n (T+1) :=
  (⟨a.1%(T+1),Nat.mod_lt _ (by omega)⟩,a.2.1,
    decide (a.2.2.1=cut+1),
    ⟨a.2.2.2%(2^n+1),Nat.mod_lt _ (by omega)⟩)

def sparseEntryDecode {n : Nat} (M : Machine) (T : Nat) (cut : Int)
    (a : FiniteCrossing M n (T+1)) : Nat × CrossingPayload M :=
  (a.1.val,a.2.1,if a.2.2.1 then cut+1 else cut,a.2.2.2.val)

theorem sparseEntry_roundtrip {n : Nat} (M : Machine) (x : Table n)
    (T : Nat) (cut : Int) (a : Nat × CrossingPayload M)
    (mem : a∈sparseActualReceipt M x cut T) :
    sparseEntryDecode (n := n) M T cut (sparseEntryCode (n := n) M T cut a)=a := by
  classical
  rcases a with ⟨t,q,h,p⟩
  obtain ⟨ht,hr⟩ := (sparseActualReceipt_mem M x cut T t (q,h,p)).1 mem
  have cross : actualCrosses M x cut t := by
    by_contra bad
    simp [actualCutReceipt,bad] at hr
  have e : ((traceAt M x (t+1)).state,
      (traceAt M x (t+1)).head,(traceAt M x (t+1)).cursor)=(q,h,p) := by
    simpa [actualCutReceipt,cross] using hr
  have eh := congrArg (fun z => z.2.1) e
  have ep := congrArg (fun z => z.2.2) e
  have hp : p<2^n+1 := by
    have b := actualTrace_cursor_bound M x (t+1)
    omega
  have hh := actualCross_arrival M x cut t cross
  rw [eh] at hh
  have ht' : t<T+1 := by omega
  rcases hh with he | he
  · simp [sparseEntryDecode,sparseEntryCode,Nat.mod_eq_of_lt ht',
      Nat.mod_eq_of_lt hp,he]
  · simp [sparseEntryDecode,sparseEntryCode,Nat.mod_eq_of_lt ht',
      Nat.mod_eq_of_lt hp,he]

#print axioms sparseEntry_roundtrip
end MCSP
end PNPTerminalConsumerLeaves


/-! §89: exact one-defect sufficient-query reverse witness on the
original CNF, with its actual linear source grade. No new solver. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain

theorem productiveDebtQuery_pull {n : Nat} (F : CNF n)
    (seed : Assignment n) (y : Assignment (n+1))
    (valid : Sat (retainedAt (debtCNF F) (debtLift seed false) ++
      [repairAt (debtCNF F) (debtLift seed false)]) y) :
    Sat F (debtPull y) := by
  have move := (productiveSufficient_exact (debtCNF F)
    (debtLift seed false) y).1 valid
  have strict := terminalProductive_strict (debtCNF F) (debtLift seed false) y move
  rw [debtSeed_one] at strict
  have zero : defectCount (debtCNF F) y=0 := by omega
  exact ((debtSat_iff F y).1 ((defectCount_zero_iff _ _).1 zero)).2

theorem productiveDebtQuery_iff {n : Nat} (F : CNF n) (seed : Assignment n) :
    (∃ y : Assignment (n+1),
      Sat (retainedAt (debtCNF F) (debtLift seed false) ++
        [repairAt (debtCNF F) (debtLift seed false)]) y) ↔
    InhabitedSource ⟨n,F⟩ := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨debtPull y,productiveDebtQuery_pull F seed y hy⟩
  · rintro ⟨w,hw⟩
    have sat : Sat (debtCNF F) (debtLift w true) :=
      (debtSat_iff F _).2 ⟨debtLift_switch w true, by
        have eq : debtPull (debtLift w true)=w := by
          funext i
          exact debtLift_port w true i
        rw [eq]
        exact hw⟩
    have bad : 0<defectCount (debtCNF F) (debtLift seed false) := by
      rw [debtSeed_one]
      decide
    exact ⟨debtLift w true,(productiveSufficient_exact (debtCNF F)
      (debtLift seed false) (debtLift w true)).2
      (terminalProductive_exists _ _ _ sat bad)⟩

theorem productiveDebtQuery_grade {n : Nat} (F : CNF n) (seed : Assignment n) :
    grade ⟨n+1,retainedAt (debtCNF F) (debtLift seed false) ++
      [repairAt (debtCNF F) (debtLift seed false)]⟩≤2*grade ⟨n,F⟩+4 := by
  have a := productiveQuery_gradeBound (debtCNF F) (debtLift seed false)
  have b := (debtSource_grade_bounds (⟨n,F⟩ : Source)).2
  change grade ⟨n+1,debtCNF F⟩≤2*grade ⟨n,F⟩+3 at b
  omega

#print axioms productiveDebtQuery_pull
#print axioms productiveDebtQuery_iff
#print axioms productiveDebtQuery_grade
end PNPTerminalConsumerLeaves


/-! §90: crossing-cursor boundary agreement is sufficient for the
actual input read guard, even when the one-way input head stays.
Original online machine, splice and sparse charge are reused.
Johl Brown / DASHI, agent-assisted; crossing-sequence prior art. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

theorem actualTrace_cursor_mono {n : Nat} (M : Machine) (X : Table n) :
    Monotone (fun t : Nat => (traceAt M X t).cursor) := by
  apply monotone_nat_of_le_succ
  intro t
  exact tick_cursor_ge M X (traceAt M X t)

private theorem changeBetween (P : Nat → Prop) (a b : Nat)
    (ab : a≤b) (different : ¬ (P a ↔ P b)) :
    ∃ v, a≤v ∧ v<b ∧ ¬ (P v ↔ P (v+1)) := by
  classical
  induction b with
  | zero =>
    have e : a=0 := by omega
    subst a
    exact False.elim (different Iff.rfl)
  | succ b ih =>
    by_cases e : P b ↔ P (b+1)
    · have h : a≤b := by
        by_contra hn
        have h' : a=b+1 := by omega
        subst a
        exact different Iff.rfl
      obtain ⟨v,ha,hb,hv⟩ := ih h (fun h' => different (h'.trans e))
      exact ⟨v,ha,by omega,hv⟩
    · by_cases h : a≤b
      · exact ⟨b,h,by omega,e⟩
      · have h' : a=b+1 := by omega
        subst a
        exact False.elim (different Iff.rfl)

private theorem actualSideChange {n : Nat} (M : Machine) (X : Table n)
    (cut : Int) (a b : Nat) (ab : a≤b)
    (different : ¬ ((traceAt M X a).head≤cut ↔ (traceAt M X b).head≤cut)) :
    ∃ v, a≤v ∧ v<b ∧ actualCrosses M X cut v := by
  obtain ⟨v,ha,hb,hv⟩ := changeBetween
    (fun t => (traceAt M X t).head≤cut) a b ab different
  refine ⟨v,ha,hb,?_⟩
  unfold actualCrosses
  by_cases h : (traceAt M X v).head≤cut
  · left
    exact ⟨h,lt_of_not_ge (fun hn => hv ⟨fun _ => hn,fun _ => h⟩)⟩
  · right
    refine ⟨lt_of_not_ge h,?_⟩
    by_contra hn
    exact hv ⟨fun hh => False.elim (h hh),fun hh => False.elim (hn hh)⟩

-- If two donors see the same index from opposite sides, a crossing
-- at that cursor is unavoidable. Equal arrival cursor is part of
-- the ORIGINAL receipt; no equality of whole tape or read mask used.
theorem oppositeRead_crossCursor {n : Nat} (M : Machine) (X Y : Table n)
    (cut : Int) (T t u i : Nat)
    (eq : ∀ v, v<T → actualCutReceipt M X cut v=actualCutReceipt M Y cut v)
    (ht : t<T) (hu : u<T)
    (left : (traceAt M X t).head≤cut)
    (right : cut<(traceAt M Y u).head)
    (xt : (traceAt M X t).cursor=i)
    (yu : (traceAt M Y u).cursor=i) :
    ∃ v, v<T ∧ actualCrosses M X cut v ∧
      (traceAt M X (v+1)).cursor=i := by
  have rx : ¬ (traceAt M X u).head≤cut := fun h =>
    (not_le_of_gt right) ((actualReceipt_side M X Y u T cut eq (by omega)).1 h)
  have mx := actualTrace_cursor_mono M X
  have my := actualTrace_cursor_mono M Y
  rcases le_total t u with h | h
  · obtain ⟨v,hv,hvu,cross⟩ := actualSideChange M X cut t u h
      (fun same => rx (same.mp left))
    have vT : v<T := by omega
    have ec := (actualReceipt_control M X Y cut v (eq v vT) cross).cursor
    have lo := mx (show t≤v+1 by omega)
    have hi := my (show v+1≤u by omega)
    exact ⟨v,vT,cross,by omega⟩
  · obtain ⟨v,hv,hvt,cross⟩ := actualSideChange M X cut u t h
      (fun same => rx (same.mpr left))
    have vT : v<T := by omega
    have ec := (actualReceipt_control M X Y cut v (eq v vT) cross).cursor
    have lo := my (show u≤v+1 by omega)
    have hi := mx (show v+1≤t by omega)
    exact ⟨v,vT,cross,by omega⟩

def leftReadIndex {n : Nat} (M : Machine) (X : Table n)
    (cut : Int) (T : Nat) (i : Fin (2^n)) : Prop :=
  ∃ t, t<T ∧ (traceAt M X t).head≤cut ∧ (traceAt M X t).cursor=i.val

noncomputable def boundaryHybrid {n : Nat} (M : Machine)
    (X Y : Table n) (cut : Int) (T : Nat) : Table n := by
  classical
  exact fun i => if leftReadIndex M X cut T i then X i else Y i

-- One Boolean at each crossing cursor suffices as overlap guard.
-- At EOF the inputAt value is already fixed. All cursor-stay
-- observations are covered, including observations before consumption.
theorem boundaryHybrid_accept {n : Nat} (M : Machine) (X Y : Table n)
    (cut : Int) (T : Nat)
    (eq : sparseActualReceipt M X cut T=sparseActualReceipt M Y cut T)
    (boundary : ∀ v, v<T → actualCrosses M X cut v →
      ∀ i : Fin (2^n), (traceAt M X (v+1)).cursor=i.val → X i=Y i)
    (hx : run M T X=some true) (hy : run M T Y=some true) :
    run M T (boundaryHybrid M X Y cut T)=some true := by
  classical
  have dense := sparseActualReceipt_dense M X Y cut T eq
  apply sparseActualReceipt_splice M X Y (boundaryHybrid M X Y cut T) cut T eq
  · intro t ht hl q hq
    unfold inputAt
    split
    · rename_i h
      have e : leftReadIndex M X cut T ⟨(traceAt M X t).cursor,h⟩ :=
        ⟨t,ht,hl,rfl⟩
      simp [boundaryHybrid,e]
    · rfl
  · intro t ht hr q hq
    unfold inputAt
    split
    · rename_i h
      let i : Fin (2^n) := ⟨(traceAt M Y t).cursor,h⟩
      change (if boundaryHybrid M X Y cut T i then (1:Fin 3) else 0) =
        (if Y i then 1 else 0)
      by_cases e : leftReadIndex M X cut T i
      · obtain ⟨u,hu,hl,xi⟩ := e
        have ry : cut<(traceAt M Y t).head :=
          lt_of_not_ge (fun h' => (not_le_of_gt hr)
            ((actualReceipt_side M X Y t T cut dense (by omega)).2 h'))
        obtain ⟨v,hv,cross,vc⟩ := oppositeRead_crossCursor M X Y cut T u t i.val
          dense hu ht hl ry xi rfl
        have bit := boundary v hv cross i vc
        simp [boundaryHybrid,e,bit]
      · simp [boundaryHybrid,e]
    · rfl
  · exact hx
  · exact hy

#print axioms oppositeRead_crossCursor
#print axioms boundaryHybrid_accept
end MCSP
end PNPTerminalConsumerLeaves


namespace PNPTerminalConsumerLeaves
namespace MCSP

-- §90 continuation: one fixed partition for the entire receipt
-- class, not a per-donor mask. Any overlap between left-owned and
-- right-observed indices lies on a guarded crossing cursor.
noncomputable def receiptClassHybrid {n : Nat} (M : Machine)
    (A : Table n → Prop) (X Y : Table n) (cut : Int) (T : Nat) : Table n := by
  classical
  exact fun i => if ∃ W, A W ∧ leftReadIndex M W cut T i then X i else Y i

theorem receiptClassHybrid_accept {n : Nat} (M : Machine) (A : Table n → Prop)
    (cut : Int) (T : Nat)
    (same : ∀ X Y, A X → A Y →
      sparseActualReceipt M X cut T=sparseActualReceipt M Y cut T)
    (guard : ∀ X Y, A X → A Y → ∀ v, v<T → actualCrosses M X cut v →
      ∀ i : Fin (2^n), (traceAt M X (v+1)).cursor=i.val → X i=Y i)
    (X Y : Table n) (ax : A X) (ay : A Y)
    (hx : run M T X=some true) (hy : run M T Y=some true) :
    run M T (receiptClassHybrid M A X Y cut T)=some true := by
  classical
  have eq := same X Y ax ay
  have dense := sparseActualReceipt_dense M X Y cut T eq
  apply sparseActualReceipt_splice M X Y (receiptClassHybrid M A X Y cut T) cut T eq
  · intro t ht hl q hq
    unfold inputAt
    split
    · rename_i h
      have e : ∃ W, A W ∧ leftReadIndex M W cut T ⟨(traceAt M X t).cursor,h⟩ :=
        ⟨X,ax,t,ht,hl,rfl⟩
      simp [receiptClassHybrid,e]
    · rfl
  · intro t ht hr q hq
    unfold inputAt
    split
    · rename_i h
      let i : Fin (2^n) := ⟨(traceAt M Y t).cursor,h⟩
      change (if receiptClassHybrid M A X Y cut T i then (1:Fin 3) else 0) =
        (if Y i then 1 else 0)
      by_cases e : ∃ W, A W ∧ leftReadIndex M W cut T i
      · obtain ⟨W,aw,u,hu,hl,wi⟩ := e
        have ry : cut<(traceAt M Y t).head :=
          lt_of_not_ge (fun h' => (not_le_of_gt hr)
            ((actualReceipt_side M X Y t T cut dense (by omega)).2 h'))
        have wy := sparseActualReceipt_dense M W Y cut T (same W Y aw ay)
        obtain ⟨v,hv,cross,vc⟩ := oppositeRead_crossCursor M W Y cut T u t i.val
          wy hu ht hl ry wi rfl
        have bits : X i=Y i :=
          (guard W X aw ax v hv cross i vc).symm.trans
            (guard W Y aw ay v hv cross i vc)
        have own : ∃ W', A W' ∧ leftReadIndex M W' cut T i :=
          ⟨W,aw,u,hu,hl,wi⟩
        simp [receiptClassHybrid,own,bits]
      · simp [receiptClassHybrid,e]
    · rfl
  · exact hx
  · exact hy

#print axioms receiptClassHybrid_accept
end MCSP
end PNPTerminalConsumerLeaves


/-! §91: finite ordered event history, independent physical residence
segments. Hennie crossing-sequence prior art; Johl Brown / DASHI,
agent-assisted extension to separate one-way input and actual tape.
No global all-machine small-threshold discrepancy assumed. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

theorem replay_add_exact {n : Nat} (M : Machine) (X : Table n)
    (a b : Nat) (z : Config M) :
    replay M X (a+b) z = replay M X b (replay M X a z) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change tick M X (replay M X (a+b) z) =
      tick M X (replay M X b (replay M X a z))
    rw [ih]

-- Replay ONE actual donor residence segment at an arbitrary global
-- start time. Only its own work region is copied; the other regions
-- remain untouched. The final transition may leave the region.
theorem regionReplay_exact {n : Nat} (M : Machine) (X Z : Table n)
    (inside : Int → Prop) (k : Nat) (x z : Config M)
    (entry : ControlEq z x)
    (tape : ∀ p, inside p → z.tape p=x.tape p)
    (heads : ∀ j, j<k → inside (replay M X j x).head)
    (reads : ∀ j, j<k → ∀ q, (replay M X j x).state=Sum.inr q →
      inputAt Z (replay M X j x).cursor=inputAt X (replay M X j x).cursor) :
    ControlEq (replay M Z k z) (replay M X k x) ∧
      (∀ p, inside p → (replay M Z k z).tape p=(replay M X k x).tape p) ∧
      (∀ p, ¬inside p → (replay M Z k z).tape p=z.tape p) := by
  induction k with
  | zero => exact ⟨entry,tape,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨ctl,mem,off⟩ := ih
      (fun j hj => heads j (by omega)) (fun j hj => reads j (by omega))
    let a := replay M Z k z
    let d := replay M X k x
    have hd : inside d.head := heads k (by omega)
    have hm : a.tape a.head=d.tape d.head := by
      rw [ctl.head]
      exact mem d.head hd
    have hr : ∀ q, a.state=Sum.inr q → inputAt Z a.cursor=inputAt X d.cursor := by
      intro q hq
      rw [ctl.cursor]
      exact reads k (by omega) q (ctl.state.symm.trans hq)
    obtain ⟨next,same⟩ := tick_agree M Z X a d ctl hm hr
    change ControlEq (tick M Z a) (tick M X d) ∧
      (∀ p, inside p → (tick M Z a).tape p=(tick M X d).tape p) ∧
      (∀ p, ¬inside p → (tick M Z a).tape p=z.tape p)
    refine ⟨next,fun p hp => same p (mem p hp),?_⟩
    intro p hp
    have ne : p≠a.head := by
      intro e
      apply hp
      rw [e,ctl.head]
      exact hd
    rw [tick_tape_off M Z a p ne]
    exact off p hp

-- A donor's next visit to a region starts with precisely the tape
-- it left there, regardless of how long its other visits took.
theorem replay_region_untouched {n : Nat} (M : Machine) (X : Table n)
    (inside : Int → Prop) (k : Nat) (x : Config M)
    (heads : ∀ j, j<k → ¬inside (replay M X j x).head) :
    ∀ p, inside p → (replay M X k x).tape p=x.tape p := by
  induction k with
  | zero => intro p hp; rfl
  | succ k ih =>
    intro p hp
    have ne : p≠(replay M X k x).head := by
      intro e
      apply heads k (by omega)
      simpa [← e] using hp
    change (tick M X (replay M X k x)).tape p=x.tape p
    rw [tick_tape_off M X _ p ne]
    exact ih (fun j hj => heads j (by omega)) p hp

-- Clock failure includes timeout. An eventual accepting HIGH hybrid
-- cannot be a correct rejection at the original cap, even when its
-- physical splice takes longer than either individual donor.
theorem eventualHighAccept_failure {n : Nat} (mu : ℝ) (M : Machine)
    (c t : Nat) (Z : Table n)
    (accept : run M t Z=some true)
    (high : ¬ Low n (threshold mu n) Z) :
    Failure mu M c n Z := by
  have noReject : run M (nearClock c n) Z≠some false := by
    intro reject
    rcases le_total t (nearClock c n) with h | h
    · have ex := runFrom_extend M Z t (nearClock c n-t) (initial M) true accept
      rw [Nat.add_sub_of_le h] at ex
      change run M (nearClock c n) Z=some true at ex
      rw [reject] at ex
      contradiction
    · have ex := runFrom_extend M Z (nearClock c n) (t-nearClock c n)
        (initial M) false reject
      rw [Nat.add_sub_of_le h] at ex
      change run M t Z=some false at ex
      rw [accept] at ex
      contradiction
  cases h : run M (nearClock c n) Z with
  | none => simp [Failure,h]
  | some v =>
    cases v
    · exact False.elim (noReject h)
    · exact acceptsHigh_failure mu M c n Z h high

-- Two complementary selections partition exactly the source residence
-- segments. This is a time sum, not a charge for artificial timestamps.
theorem complementaryResidence_cost (x y : List Nat) (choose : List Bool)
    (hx : x.length=choose.length) (hy : y.length=choose.length) :
    (List.zipWith (fun p b => if b then p.1 else p.2) (x.zip y) choose).sum +
    (List.zipWith (fun p b => if b then p.2 else p.1) (x.zip y) choose).sum =
      x.sum+y.sum := by
  induction choose generalizing x y with
  | nil => cases x <;> cases y <;> simp_all
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases y with
      | nil => simp at hy
      | cons d ds =>
        have h := ih as ds (by simpa using hx) (by simpa using hy)
        cases b <;> simp only [List.zip_cons_cons,List.zipWith_cons_cons,
          List.sum_cons,if_true,if_false] <;> omega

#print axioms regionReplay_exact
#print axioms replay_region_untouched
#print axioms eventualHighAccept_failure
#print axioms complementaryResidence_cost
end MCSP
end PNPTerminalConsumerLeaves


namespace PNPTerminalConsumerLeaves
namespace MCSP

-- Actual ordered residence schedule: the j-th segment selects one
-- original donor, one region and its actual duration. No copying of
-- data from an inactive donor's other regions.
def residenceClock {I : Type} (owner : Nat → I) (times : I → Nat → Nat) :
    Nat → Nat
  | 0 => 0
  | j+1 => residenceClock owner times j +
      (times (owner j) (j+1)-times (owner j) j)

theorem traceAt_add_exact {n : Nat} (M : Machine) (X : Table n) (a b : Nat) :
    traceAt M X (a+b)=replay M X b (traceAt M X a) :=
  replay_add_exact M X a b (initial M)

-- Uniform induction on the actual ordered visit list (including
-- reentries). Start-time controls agree at handoffs, not at the final
-- halt, where the chosen donor's own outcome suffices.
theorem orderedResidenceMatch {n : Nat} {I : Type} (M : Machine)
    (X : I → Table n) (Z : Table n) (i0 : I)
    (region : I → Int → Prop) (owner : Nat → I)
    (times : I → Nat → Nat) (count : Nat)
    (disjoint : ∀ i k p, i≠k → region i p → ¬region k p)
    (start : ∀ i, times i 0=0)
    (mono : ∀ i j, j<count → times i j≤times i (j+1))
    (sync : ∀ j, j<count → ∀ i k,
      ControlEq (traceAt M (X i) (times i j)) (traceAt M (X k) (times k j)))
    (heads : ∀ i j, j<count → ∀ t, times i j≤t → t<times i (j+1) →
      region (owner j) (traceAt M (X i) t).head)
    (reads : ∀ j, j<count → ∀ t,
      times (owner j) j≤t → t<times (owner j) (j+1) →
      ∀ q, (traceAt M (X (owner j)) t).state=Sum.inr q →
      inputAt Z (traceAt M (X (owner j)) t).cursor=
        inputAt (X (owner j)) (traceAt M (X (owner j)) t).cursor)
    : ∀ j, j≤count →
      (∀ i p, region i p →
        (traceAt M Z (residenceClock owner times j)).tape p=
          (traceAt M (X i) (times i j)).tape p) ∧
      (∃ i, ControlEq (traceAt M Z (residenceClock owner times j))
        (traceAt M (X i) (times i j))) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    constructor
    · intro i p hp
      simp [residenceClock,start,traceAt,replay,initial]
    · refine ⟨i0,?_⟩
      rw [start]
      exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    intro hj
    have lt : j<count := by omega
    obtain ⟨mem,k,hk⟩ := ih (by omega)
    let i := owner j
    let d := times i (j+1)-times i j
    let z := traceAt M Z (residenceClock owner times j)
    let x := traceAt M (X i) (times i j)
    have hd : times i j+d=times i (j+1) :=
      Nat.add_sub_of_le (mono i j lt)
    have headLocal : ∀ u, u<d → region i (replay M (X i) u x).head := by
      intro u hu
      change region i (replay M (X i) u (traceAt M (X i) (times i j))).head
      rw [← traceAt_add_exact]
      apply heads i j lt (times i j+u) (by omega)
      omega
    have readLocal : ∀ u, u<d → ∀ q, (replay M (X i) u x).state=Sum.inr q →
        inputAt Z (replay M (X i) u x).cursor=
          inputAt (X i) (replay M (X i) u x).cursor := by
      intro u hu
      dsimp [x]
      rw [← traceAt_add_exact]
      exact reads j lt (times i j+u) (by omega) (by omega)
    obtain ⟨ctl,same,off⟩ := regionReplay_exact M (X i) Z (region i) d x z
      (hk.trans (sync j lt k i)) (mem i) headLocal readLocal
    have hz : traceAt M Z (residenceClock owner times (j+1))=replay M Z d z := by
      exact traceAt_add_exact M Z (residenceClock owner times j) d
    have hx : traceAt M (X i) (times i (j+1))=replay M (X i) d x := by
      rw [← hd]
      exact traceAt_add_exact M (X i) (times i j) d
    constructor
    · intro r p hp
      by_cases eq : r=i
      · subst r
        rw [hz,hx]
        exact same p hp
      · have out : ¬region i p := disjoint r i p eq hp
        let dr := times r (j+1)-times r j
        have hr : times r j+dr=times r (j+1) :=
          Nat.add_sub_of_le (mono r j lt)
        have stay : ∀ u, u<dr →
            ¬region r (replay M (X r) u (traceAt M (X r) (times r j))).head := by
          intro u hu
          rw [← traceAt_add_exact]
          exact disjoint i r _ (Ne.symm eq)
            (heads r j lt (times r j+u) (by omega) (by omega))
        have untouched := replay_region_untouched M (X r) (region r) dr
          (traceAt M (X r) (times r j)) stay p hp
        rw [hz,off p out,mem r p hp,← untouched,← traceAt_add_exact,hr]
    · refine ⟨i,?_⟩
      rw [hz,hx]
      exact ctl

theorem orderedResidenceSplice {n : Nat} {I : Type} (M : Machine)
    (X : I → Table n) (Z : Table n) (i0 : I)
    (region : I → Int → Prop) (owner : Nat → I)
    (times : I → Nat → Nat) (count : Nat)
    (disjoint : ∀ i k p, i≠k → region i p → ¬region k p)
    (start : ∀ i, times i 0=0)
    (mono : ∀ i j, j<count → times i j≤times i (j+1))
    (sync : ∀ j, j<count → ∀ i k,
      ControlEq (traceAt M (X i) (times i j)) (traceAt M (X k) (times k j)))
    (heads : ∀ i j, j<count → ∀ t, times i j≤t → t<times i (j+1) →
      region (owner j) (traceAt M (X i) t).head)
    (reads : ∀ j, j<count → ∀ t,
      times (owner j) j≤t → t<times (owner j) (j+1) →
      ∀ q, (traceAt M (X (owner j)) t).state=Sum.inr q →
      inputAt Z (traceAt M (X (owner j)) t).cursor=
        inputAt (X (owner j)) (traceAt M (X (owner j)) t).cursor)
    (accept : ∀ i, run M (times i count) (X i)=some true) :
    run M (residenceClock owner times count) Z=some true := by
  classical
  have inv := orderedResidenceMatch M X Z i0 region owner times count
    disjoint start mono sync heads reads
  obtain ⟨_,i,ctl⟩ := inv count le_rfl
  have h := accept i
  rw [run,runFrom_replay] at h ⊢
  change outcome (traceAt M Z (residenceClock owner times count))=some true
  change outcome (traceAt M (X i) (times i count))=some true at h
  unfold outcome at h ⊢
  rw [ctl.state]
  exact h

#print axioms orderedResidenceSplice
end MCSP
end PNPTerminalConsumerLeaves


/-! §92: receipt-only input ownership. No per-donor mask search.
The final residence has no artificial common end cursor. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

def lastArrivalOwner {I : Type} (initialOwner : I) (owner : Nat → I)
    (cursor : Nat → Nat) (p : Nat) : Nat → I
  | 0 => initialOwner
  | k+1 => if cursor k≤p then owner k
      else lastArrivalOwner initialOwner owner cursor p k

theorem lastArrivalOwner_exact {I : Type} (initialOwner : I)
    (owner : Nat → I) (cursor : Nat → Nat) (p j count : Nat)
    (hj : j<count) (lo : cursor j≤p)
    (hi : ∀ k, j<k → k<count → p<cursor k) :
    lastArrivalOwner initialOwner owner cursor p count=owner j := by
  induction count with
  | zero => omega
  | succ k ih =>
    by_cases e : j=k
    · subst j
      simp [lastArrivalOwner,lo]
    · have jk : j<k := by omega
      have nk : ¬cursor k≤p := by
        have h := hi k jk (by omega)
        omega
      simpa [lastArrivalOwner,nk] using ih jk (fun v hv vk => hi v hv (by omega))

-- Matching actual arrival cursors plus one guarded bit at each
-- handoff suffice for all original inputAt observations, even stays.
theorem arrivalOwner_reads {n : Nat} {I : Type} (M : Machine)
    (X : I → Table n) (i0 : I) (owner : Nat → I)
    (times : I → Nat → Nat) (count : Nat)
    (cursor : Nat → Nat)
    (monoTime : ∀ i j, j<count → times i j≤times i (j+1))
    (monoCursor : Monotone cursor)
    (arrival : ∀ i j, j<count → (traceAt M (X i) (times i j)).cursor=cursor j)
    (guard : ∀ j, 0<j → j<count → ∀ (p : Fin (2^n)), cursor j=p.val →
      ∀ i k, X i p=X k p)
    (j t : Nat) (hj : j<count)
    (ht : times (owner j) j≤t) (ht' : t<times (owner j) (j+1)) :
    inputAt (fun p => X (lastArrivalOwner i0 owner cursor p.val count) p)
        (traceAt M (X (owner j)) t).cursor =
      inputAt (X (owner j)) (traceAt M (X (owner j)) t).cursor := by
  classical
  let p := (traceAt M (X (owner j)) t).cursor
  have lo : cursor j≤p := by
    have h := actualTrace_cursor_mono M (X (owner j)) ht
    rw [arrival (owner j) j hj] at h
    exact h
  by_cases inRange : p<2^n
  · change inputAt (fun i => X (lastArrivalOwner i0 owner cursor i.val count) i) p =
        inputAt (X (owner j)) p
    simp only [inputAt,dif_pos inRange]
    let v : Fin (2^n) := ⟨p,inRange⟩
    by_cases overlap : ∃ k, 0<k ∧ k<count ∧ cursor k=p
    · obtain ⟨k,kpos,hk,eq⟩ := overlap
      have same := guard k kpos hk v eq (lastArrivalOwner i0 owner cursor p count) (owner j)
      rw [same]
    · have hi : ∀ k, j<k → k<count → p<cursor k := by
        intro k jk hk
        have next : j+1<count := by omega
        have h := actualTrace_cursor_mono M (X (owner j)) (show t≤times (owner j) (j+1) by omega)
        rw [arrival (owner j) (j+1) next] at h
        have h' := monoCursor (show j+1≤k by omega)
        have le : p≤cursor k := h.trans h'
        by_contra bad
        exact overlap ⟨k,by omega,hk,by omega⟩
      rw [lastArrivalOwner_exact i0 owner cursor p j count hj lo hi]
  · simp [inputAt,p,inRange]

theorem guardedOrderedResidence_accept {n : Nat} {I : Type} (M : Machine)
    (X : I → Table n) (i0 : I) (region : I → Int → Prop)
    (owner : Nat → I) (times : I → Nat → Nat) (count : Nat)
    (cursor : Nat → Nat)
    (disjoint : ∀ i k p, i≠k → region i p → ¬region k p)
    (start : ∀ i, times i 0=0)
    (mono : ∀ i j, j<count → times i j≤times i (j+1))
    (sync : ∀ j, j<count → ∀ i k,
      ControlEq (traceAt M (X i) (times i j)) (traceAt M (X k) (times k j)))
    (heads : ∀ i j, j<count → ∀ t, times i j≤t → t<times i (j+1) →
      region (owner j) (traceAt M (X i) t).head)
    (monoCursor : Monotone cursor)
    (arrival : ∀ i j, j<count → (traceAt M (X i) (times i j)).cursor=cursor j)
    (guard : ∀ j, 0<j → j<count → ∀ (p : Fin (2^n)), cursor j=p.val →
      ∀ i k, X i p=X k p)
    (accept : ∀ i, run M (times i count) (X i)=some true) :
    run M (residenceClock owner times count)
      (fun p => X (lastArrivalOwner i0 owner cursor p.val count) p)=some true := by
  apply orderedResidenceSplice M X _ i0 region owner times count
    disjoint start mono sync heads
  · intro j hj t ht ht' q hq
    exact arrivalOwner_reads M X i0 owner times count cursor mono monoCursor
      arrival guard j t hj ht ht'
  · exact accept

#print axioms guardedOrderedResidence_accept
end MCSP
end PNPTerminalConsumerLeaves


namespace PNPTerminalConsumerLeaves
namespace MCSP

-- Preserve liveness at every interior tick of the actual mixed
-- residence execution. Matching only final acceptance is insufficient
-- for an overrun claim because the machine freezes after halt.
theorem orderedResidenceLive {n : Nat} {I : Type} (M : Machine)
    (X : I → Table n) (Z : Table n) (i0 : I)
    (region : I → Int → Prop) (owner : Nat → I)
    (times : I → Nat → Nat) (count : Nat)
    (disjoint : ∀ i k p, i≠k → region i p → ¬region k p)
    (start : ∀ i, times i 0=0)
    (mono : ∀ i j, j<count → times i j≤times i (j+1))
    (sync : ∀ j, j<count → ∀ i k,
      ControlEq (traceAt M (X i) (times i j)) (traceAt M (X k) (times k j)))
    (heads : ∀ i j, j<count → ∀ t, times i j≤t → t<times i (j+1) →
      region (owner j) (traceAt M (X i) t).head)
    (reads : ∀ j, j<count → ∀ t,
      times (owner j) j≤t → t<times (owner j) (j+1) →
      ∀ q, (traceAt M (X (owner j)) t).state=Sum.inr q →
        inputAt Z (traceAt M (X (owner j)) t).cursor=
          inputAt (X (owner j)) (traceAt M (X (owner j)) t).cursor)
    (live : ∀ i j, j<count → ∀ t, times i j≤t → t<times i (j+1) →
      ∃ q, (traceAt M (X i) t).state=Sum.inr q) :
    ∀ t, t<residenceClock owner times count →
      ∃ q, (traceAt M Z t).state=Sum.inr q := by
  have inv := orderedResidenceMatch M X Z i0 region owner times count
    disjoint start mono sync heads reads
  have step : ∀ j, j≤count → ∀ t, t<residenceClock owner times j →
      ∃ q, (traceAt M Z t).state=Sum.inr q := by
    intro j
    induction j with
    | zero => intro hj t ht; simp [residenceClock] at ht
    | succ j ih =>
      intro hj t ht
      by_cases before : t<residenceClock owner times j
      · exact ih (by omega) t before
      have jlt : j<count := by omega
      let i := owner j
      let d := t-residenceClock owner times j
      have dt : residenceClock owner times j+d=t := Nat.add_sub_of_le (by omega)
      have hd : d<times i (j+1)-times i j := by
        change t<residenceClock owner times j+(times i (j+1)-times i j) at ht
        dsimp [d]
        omega
      let x := traceAt M (X i) (times i j)
      let z := traceAt M Z (residenceClock owner times j)
      obtain ⟨mem,k,hk⟩ := inv j (by omega)
      have headLocal : ∀ u, u<d → region i (replay M (X i) u x).head := by
        intro u hu
        dsimp [x]
        rw [← traceAt_add_exact]
        exact heads i j jlt _ (by omega) (by omega)
      have readLocal : ∀ u, u<d → ∀ q, (replay M (X i) u x).state=Sum.inr q →
          inputAt Z (replay M (X i) u x).cursor=
            inputAt (X i) (replay M (X i) u x).cursor := by
        intro u hu
        dsimp [x]
        rw [← traceAt_add_exact]
        exact reads j jlt _ (by omega) (by omega)
      obtain ⟨ctl,_,_⟩ := regionReplay_exact M (X i) Z (region i) d x z
        (hk.trans (sync j jlt k i)) (mem i) headLocal readLocal
      obtain ⟨q,hq⟩ := live i j jlt (times i j+d) (by omega) (by omega)
      refine ⟨q,?_⟩
      rw [← dt,traceAt_add_exact]
      change (replay M Z d z).state=Sum.inr q
      rw [ctl.state]
      rw [traceAt_add_exact] at hq
      exact hq
  exact step count le_rfl

theorem liveAtClock_failure {n : Nat} (mu : ℝ) (M : Machine) (c : Nat)
    (Z : Table n) (q : Fin (M.extraStates+1))
    (live : (traceAt M Z (nearClock c n)).state=Sum.inr q) :
    Failure mu M c n Z := by
  have timeout : run M (nearClock c n) Z=none := by
    rw [run,runFrom_replay]
    change outcome (traceAt M Z (nearClock c n))=none
    simp [outcome,live]
  simp [Failure,timeout]

-- Exact receipt-class time obstruction, including a LOW hybrid.
-- Under global correctness every admitted regional recombination's
-- first-halt clock must fit, even if no high hybrid exists.
theorem guardedResidenceOverrun_failure {n : Nat} {I : Type}
    (mu : ℝ) (M : Machine) (c : Nat)
    (X : I → Table n) (i0 : I) (region : I → Int → Prop)
    (owner : Nat → I) (times : I → Nat → Nat) (count : Nat)
    (cursor : Nat → Nat)
    (disjoint : ∀ i k p, i≠k → region i p → ¬region k p)
    (start : ∀ i, times i 0=0)
    (mono : ∀ i j, j<count → times i j≤times i (j+1))
    (sync : ∀ j, j<count → ∀ i k,
      ControlEq (traceAt M (X i) (times i j)) (traceAt M (X k) (times k j)))
    (heads : ∀ i j, j<count → ∀ t, times i j≤t → t<times i (j+1) →
      region (owner j) (traceAt M (X i) t).head)
    (monoCursor : Monotone cursor)
    (arrival : ∀ i j, j<count → (traceAt M (X i) (times i j)).cursor=cursor j)
    (guard : ∀ j, 0<j → j<count → ∀ (p : Fin (2^n)), cursor j=p.val →
      ∀ i k, X i p=X k p)
    (live : ∀ i j, j<count → ∀ t, times i j≤t → t<times i (j+1) →
      ∃ q, (traceAt M (X i) t).state=Sum.inr q)
    (over : nearClock c n<residenceClock owner times count) :
    Failure mu M c n (fun p => X (lastArrivalOwner i0 owner cursor p.val count) p) := by
  let Z : Table n := fun p => X (lastArrivalOwner i0 owner cursor p.val count) p
  have reads : ∀ j, j<count → ∀ t,
      times (owner j) j≤t → t<times (owner j) (j+1) →
      ∀ q, (traceAt M (X (owner j)) t).state=Sum.inr q →
        inputAt Z (traceAt M (X (owner j)) t).cursor=
          inputAt (X (owner j)) (traceAt M (X (owner j)) t).cursor := by
    intro j hj t ht ht' q hq
    exact arrivalOwner_reads M X i0 owner times count cursor mono monoCursor
      arrival guard j t hj ht ht'
  obtain ⟨q,hq⟩ := orderedResidenceLive M X Z i0 region owner times count
    disjoint start mono sync heads reads live (nearClock c n) over
  exact liveAtClock_failure mu M c Z q hq

#print axioms orderedResidenceLive
#print axioms guardedResidenceOverrun_failure
end MCSP
end PNPTerminalConsumerLeaves


/-! §92: literal local binary port projection and global reopening.
Classical cutset conditioning / existential variable elimination.
Original CNF, witness and one-defect owners retained. Johl Brown /
DASHI agent-assisted; no universal bounded local scope assumed. -/
namespace PNPTerminalConsumerLeaves
open PNPFixedSourceGain

def portPattern {n : Nat} (scope : List (Fin n)) (x : Assignment n) :
    Fin scope.length → Bool := fun i => x (scope.get i)

def portBlocker {n : Nat} (scope : List (Fin n))
    (b : Fin scope.length → Bool) : List (Literal n) :=
  (List.finRange scope.length).map (fun i => (scope.get i,!(b i)))

theorem portBlocker_exact {n : Nat} (scope : List (Fin n))
    (b : Fin scope.length → Bool) (x : Assignment n) :
    (∃ l∈portBlocker scope b, x l.1=l.2) ↔ portPattern scope x≠b := by
  classical
  constructor
  · rintro ⟨l,hm,hx⟩ eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    have e := congrFun eq i
    change x (scope.get i)=b i at e
    change x (scope.get i)= !(b i) at hx
    rw [e] at hx
    cases b i <;> simp at hx
  · intro h
    have diff : ∃ i, x (scope.get i)≠b i := by
      by_contra no
      apply h
      funext i
      by_contra ne
      exact no ⟨i,ne⟩
    obtain ⟨i,hi⟩ := diff
    refine ⟨(scope.get i,!(b i)),List.mem_map.mpr ⟨i,by simp,rfl⟩,?_⟩
    change x (scope.get i)= !(b i)
    cases e : b i <;> cases g : x (scope.get i) <;> simp_all

def localPortProjection {n : Nat} (scope : List (Fin n))
    (bad : List (Fin scope.length → Bool)) : CNF n :=
  bad.map (portBlocker scope)

-- The exact finite bad-pattern inventory is furnished by the actual
-- residual binary decisions, not by semantic enumeration on all n ports.
theorem localPortProjection_exact {n : Nat} (G : CNF n)
    (scope : List (Fin n)) (bad : List (Fin scope.length → Bool))
    (exactBad : ∀ b, b∈bad ↔ ¬∃ y : Assignment n,
      Sat G y ∧ portPattern scope y=b)
    (x : Assignment n) :
    Sat (localPortProjection scope bad) x ↔
      ∃ y : Assignment n, Sat G y ∧ portPattern scope y=portPattern scope x := by
  classical
  constructor
  · intro h
    by_contra no
    have mem := (exactBad (portPattern scope x)).2 no
    have clause : portBlocker scope (portPattern scope x)∈localPortProjection scope bad :=
      List.mem_map.mpr ⟨_,mem,rfl⟩
    exact ((portBlocker_exact scope _ x).1 (h _ clause)) rfl
  · rintro ⟨y,hy,agree⟩ c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    apply (portBlocker_exact scope b x).2
    intro eq
    exact (exactBad b).1 hb ⟨y,hy,agree.trans eq⟩

theorem localPortProjection_width {n : Nat} (scope : List (Fin n))
    (bad : List (Fin scope.length → Bool)) (width : scope.length≤2) :
    ∀ c∈localPortProjection scope bad, c.length≤2 := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  simpa [portBlocker] using width

noncomputable def reopenPortComponents {n : Nat} {I : Type}
    (owner : Fin n → Option I) (x : Assignment n)
    (witnesses : I → Assignment n) : Assignment n :=
  fun v => match owner v with
    | none => x v
    | some j => witnesses j v

theorem reopenPortComponents_exact {n : Nat} {I : Type}
    (F P : CNF n) (G : I → CNF n) (scope : I → List (Fin n))
    (owner : Fin n → Option I) (x : Assignment n) (witnesses : I → Assignment n)
    (pure : ∀ c∈P, ∀ l∈c, owner l.1=none)
    (confined : ∀ j c, c∈G j → ∀ l∈c,
      owner l.1=some j ∨ (owner l.1=none ∧ l.1∈scope j))
    (cover : ∀ c∈F, c∈P ∨ ∃ j, c∈G j)
    (hp : Sat P x) (hl : ∀ j, Sat (G j) (witnesses j))
    (agree : ∀ j, portPattern (scope j) (witnesses j)=portPattern (scope j) x) :
    Sat F (reopenPortComponents owner x witnesses) := by
  intro c hc
  rcases cover c hc with h | ⟨j,hj⟩
  · obtain ⟨l,hm,he⟩ := hp c h
    exact ⟨l,hm,by simp [reopenPortComponents,pure c h l hm,he]⟩
  · obtain ⟨l,hm,he⟩ := hl j c hj
    rcases confined j c hj l hm with own | ⟨p,hs⟩
    · exact ⟨l,hm,by simp [reopenPortComponents,own,he]⟩
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hs
      have eq := congrFun (agree j) i
      change witnesses j ((scope j).get i)=x ((scope j).get i) at eq
      rw [hi] at eq
      exact ⟨l,hm,by simp [reopenPortComponents,p,← eq,he]⟩

-- One global original port assignment admitted by all witnesses projected
-- CNFs suffices; no search through the Cartesian product of witnesses
-- witness tables. Choice here is the proof of existence: the JS
-- producer actually stores each SCC witness during witnesses enumeration.
theorem componentPortProjection_recovery {n : Nat} {I : Type}
    (F P : CNF n) (G : I → CNF n) (scope : I → List (Fin n))
    (bad : (j : I) → List (Fin (scope j).length → Bool))
    (owner : Fin n → Option I) (x : Assignment n)
    (pure : ∀ c∈P, ∀ l∈c, owner l.1=none)
    (confined : ∀ j c, c∈G j → ∀ l∈c,
      owner l.1=some j ∨ (owner l.1=none ∧ l.1∈scope j))
    (cover : ∀ c∈F, c∈P ∨ ∃ j, c∈G j)
    (exactBad : ∀ j b, b∈bad j ↔ ¬∃ y : Assignment n,
      Sat (G j) y ∧ portPattern (scope j) y=b)
    (hp : Sat P x) (proj : ∀ j, Sat (localPortProjection (scope j) (bad j)) x) :
    InhabitedSource ⟨n,F⟩ := by
  classical
  have choices : ∀ j, ∃ y : Assignment n,
      Sat (G j) y ∧ portPattern (scope j) y=portPattern (scope j) x :=
    fun j => (localPortProjection_exact (G j) (scope j) (bad j) (exactBad j) x).1 (proj j)
  choose witnesses hSat hAgree using choices
  exact ⟨reopenPortComponents owner x witnesses,
    reopenPortComponents_exact F P G scope owner x witnesses pure confined cover hp hSat hAgree⟩

#print axioms localPortProjection_exact
#print axioms componentPortProjection_recovery
end PNPTerminalConsumerLeaves


/-! §92: extract ordered events from the original trace, not a
postulated schedule. Region identities are the set of selected cuts
strictly below the physical head. Equal region means no selected
boundary was crossed during a residence. -/
namespace PNPTerminalConsumerLeaves
namespace MCSP

def physicalRegion (cuts : Finset Int) (head : Int) : Finset Int :=
  cuts.filter (fun b => b<head)

noncomputable def selectedEventTimes {n : Nat} (M : Machine) (X : Table n)
    (cuts : Finset Int) (T : Nat) : List Nat := by
  classical
  exact (List.range T).filter (fun t =>
    decide (∃ b∈cuts, actualCrosses M X b t))

theorem selectedEventTimes_mem {n : Nat} (M : Machine) (X : Table n)
    (cuts : Finset Int) (T t : Nat) :
    t∈selectedEventTimes M X cuts T ↔
      t<T ∧ ∃ b∈cuts, actualCrosses M X b t := by
  classical
  simp [selectedEventTimes]

theorem physicalRegion_noCross {n : Nat} (M : Machine) (X : Table n)
    (cuts : Finset Int) (t : Nat)
    (no : ∀ b∈cuts, ¬actualCrosses M X b t) :
    physicalRegion cuts (traceAt M X t).head =
      physicalRegion cuts (traceAt M X (t+1)).head := by
  ext b
  simp only [physicalRegion,Finset.mem_filter]
  by_cases hb : b∈cuts
  · have h := no b hb
    unfold actualCrosses at h
    constructor <;> rintro ⟨_,h'⟩ <;> refine ⟨hb,?_⟩ <;> omega
  · simp [hb]

theorem physicalRegion_residence {n : Nat} (M : Machine) (X : Table n)
    (cuts : Finset Int) (T a t : Nat) (ordered : a≤t) (cap : t≤T)
    (none : ∀ v, a≤v → v<t → v∉selectedEventTimes M X cuts T) :
    physicalRegion cuts (traceAt M X a).head =
      physicalRegion cuts (traceAt M X t).head := by
  induction t with
  | zero =>
    have eq : a=0 := by omega
    subst a
    rfl
  | succ t ih =>
    by_cases eq : a=t+1
    · subst a; rfl
    have h : a≤t := by omega
    have earlier := ih h (by omega) (fun v hv ht => none v hv (by omega))
    have step := physicalRegion_noCross M X cuts t (fun b hb cross =>
      none t h (by omega) ((selectedEventTimes_mem M X cuts T t).2
        ⟨by omega,b,hb,cross⟩))
    exact earlier.trans step

-- Chronological sparse guarded history; times retained separately
-- as witnesses of execution, NOT included in the comparison key.
noncomputable def selectedArrivalHistory {n : Nat} (M : Machine) (X : Table n)
    (cuts : Finset Int) (T : Nat) :
    List (Finset Int × CrossingPayload M × Fin 3) :=
  (selectedEventTimes M X cuts T).map (fun t =>
    let z := traceAt M X (t+1)
    (physicalRegion cuts z.head,(z.state,z.head,z.cursor),inputAt X z.cursor))

theorem selectedArrivalHistory_length {n : Nat} (M : Machine) (X : Table n)
    (cuts : Finset Int) (T : Nat) :
    (selectedArrivalHistory M X cuts T).length≤T := by
  classical
  unfold selectedArrivalHistory selectedEventTimes
  rw [List.length_map]
  calc
    _ ≤ (List.range T).length := List.length_filter_le _ _
    _ = T := List.length_range

-- Actual selected events each have a unique charged physical cut.
theorem selectedEvent_uniqueCut {n : Nat} (M : Machine) (X : Table n)
    (cuts : Finset Int) (T t : Nat)
    (mem : t∈selectedEventTimes M X cuts T) :
    ∃! b : Int, b∈cuts ∧ actualCrosses M X b t := by
  obtain ⟨_,b,hb,cross⟩ := (selectedEventTimes_mem M X cuts T t).1 mem
  refine ⟨b,⟨hb,cross⟩,?_⟩
  intro k hk
  have x := (actualCrosses_event M X b t).1 cross
  have y := (actualCrosses_event M X k t).1 hk.2
  exact Option.some.inj (y.symm.trans x)

#print axioms physicalRegion_residence
#print axioms selectedEvent_uniqueCut
end MCSP
end PNPTerminalConsumerLeaves


/-! §93: exact private path realization of a ternary port clause.
Classical existential clause splitting; DASHI/Johl Brown agent-assisted
application to the existing local binary port receiver. -/
namespace PNPTerminalConsumerLeaves

def privatePortPath (a b c u v : Bool) : Bool :=
  (a || u) && (b || !u || v) && (c || !v)

theorem privatePortPath_lift (a b c : Bool) :
    privatePortPath a b c (!a) (!a && !b) = (a || b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem privatePortPath_reverse (a b c u v : Bool)
    (h : privatePortPath a b c u v = true) :
    (a || b || c) = true := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;>
    simp [privatePortPath] at h ⊢

theorem privatePortPath_exact (a b c : Bool) :
    (∃ u v : Bool, privatePortPath a b c u v = true) ↔
      (a || b || c) = true := by
  constructor
  · rintro ⟨u, v, h⟩
    exact privatePortPath_reverse a b c u v h
  · intro h
    exact ⟨!a, !a && !b, (privatePortPath_lift a b c).trans h⟩

theorem privatePortPath_not_majority_closed :
    privatePortPath true false false false false = true ∧
    privatePortPath false true false true false = true ∧
    privatePortPath false false true true true = true ∧
    ¬ (∃ u v : Bool, privatePortPath false false false u v = true) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [privatePortPath_exact]
  decide

#print axioms privatePortPath_exact
#print axioms privatePortPath_not_majority_closed
end PNPTerminalConsumerLeaves


/-! §94: functional private extension. Classical definitional CNF extension;
DASHI/Johl Brown application to the actual greedy port geometry.
Unlike the path extension, the full source fibre has at most one inhabitant. -/
namespace PNPTerminalConsumerLeaves

def privatePortFunctional (a b c u : Bool) : Bool :=
  (a || u) && (!a || !u) && (b || c || !u)

theorem privatePortFunctional_exact (a b c u : Bool) :
    privatePortFunctional a b c u = true ↔
      (a || b || c) = true ∧ u = !a := by
  cases a <;> cases b <;> cases c <;> cases u <;>
    simp [privatePortFunctional]

theorem privatePortFunctional_unique (a b c : Bool) :
    (∃! u : Bool, privatePortFunctional a b c u = true) ↔
      (a || b || c) = true := by
  constructor
  · rintro ⟨u, h, _⟩
    exact ((privatePortFunctional_exact a b c u).mp h).1
  · intro h
    refine ⟨!a, (privatePortFunctional_exact a b c (!a)).mpr ⟨h, rfl⟩, ?_⟩
    intro u hu
    exact ((privatePortFunctional_exact a b c u).mp hu).2

def privatePortPadding (p r s : Bool) : Bool :=
  (p || r || s) && r && !s

theorem privatePortPadding_exact (p r s : Bool) :
    privatePortPadding p r s = true ↔ r = true ∧ s = false := by
  cases p <;> cases r <;> cases s <;> simp [privatePortPadding]

-- Same original port assignment; no independent private model choices.
theorem functionalPortFamily_exact {I : Type} (a b c u : I → Bool) :
    (∀ i, privatePortFunctional (a i) (b i) (c i) (u i) = true) ↔
      (∀ i, (a i || b i || c i) = true) ∧ u = (fun i => !a i) := by
  constructor
  · intro h
    refine ⟨fun i => ((privatePortFunctional_exact (a i) (b i) (c i) (u i)).mp (h i)).1, ?_⟩
    funext i
    exact ((privatePortFunctional_exact (a i) (b i) (c i) (u i)).mp (h i)).2
  · rintro ⟨h, rfl⟩ i
    exact (privatePortFunctional_exact (a i) (b i) (c i) (!a i)).mpr ⟨h i, rfl⟩

theorem functionalPortFamily_unique {I : Type} (a b c : I → Bool) :
    (∃! u : I → Bool, ∀ i, privatePortFunctional (a i) (b i) (c i) (u i) = true) ↔
      ∀ i, (a i || b i || c i) = true := by
  constructor
  · rintro ⟨u, h, _⟩
    exact ((functionalPortFamily_exact a b c u).mp h).1
  · intro h
    refine ⟨(fun i => !a i), (functionalPortFamily_exact a b c _).mpr ⟨h, rfl⟩, ?_⟩
    intro u hu
    exact ((functionalPortFamily_exact a b c u).mp hu).2

#print axioms privatePortFunctional_exact
#print axioms privatePortPadding_exact
#print axioms functionalPortFamily_unique
end PNPTerminalConsumerLeaves


/-! Source-bound proof replay for the pinned CSLib word-RAM DPLL
preorder log (Refutation.lean, Matthew Doty, eb60e0d5). The executable
adapter must additionally check that every leaf word is the address
of an actual input clause and consume the whole log. -/
namespace PNPTerminalConsumerLeaves
namespace CSLibReplay

inductive Tree (n : Nat) where
  | leaf : List (Literal n) → Tree n
  | branch : Fin n → Bool → Tree n → Tree n → Tree n

def Valid {n : Nat} (F : CNF n) (pins : List (Literal n)) : Tree n → Prop
  | .leaf c => c ∈ F ∧ ∀ l ∈ c, (l.1,!l.2) ∈ pins
  | .branch v b left right =>
    Valid F ((v,b)::pins) left ∧ Valid F ((v,!b)::pins) right

theorem valid_sound {n : Nat} (F : CNF n) (x : Assignment n)
    (t : Tree n) (pins : List (Literal n)) (h : Valid F pins t)
    (agree : ∀ p ∈ pins, x p.1 = p.2) : ¬ Sat F x := by
  induction t generalizing pins with
  | leaf c =>
    intro hs
    obtain ⟨l,hl,he⟩ := hs c h.1
    have ha := agree (l.1,!l.2) (h.2 l hl)
    have e : l.2 = !l.2 := he.symm.trans ha
    cases hb : l.2 <;> simp [hb] at e
  | branch v b left right ihl ihr =>
    by_cases he : x v = b
    · apply ihl ((v,b)::pins) h.1
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact he
      · exact agree p hp
    · have he' : x v = !b := by
        cases hx : x v <;> cases hb : b <;> simp_all
      apply ihr ((v,!b)::pins) h.2
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact he'
      · exact agree p hp

theorem root_no_model {n : Nat} (F : CNF n) (t : Tree n)
    (h : Valid F [] t) : ¬ ∃ x : Assignment n, Sat F x := by
  rintro ⟨x,hx⟩
  exact valid_sound F x t [] h (by simp) hx

#print axioms valid_sound
#print axioms root_no_model
end CSLibReplay
end PNPTerminalConsumerLeaves
