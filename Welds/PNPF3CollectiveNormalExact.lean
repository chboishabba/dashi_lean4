import Mathlib
import Welds.PNPF3SyndromeBoundaryExact

namespace PNPF3CollectiveNormal

open PNPF3SyndromeBoundary

-- Two restrictions can be glued only when they agree on the ENTIRE
-- collective intersection, not on individual factor pairs.
theorem glueValue {r : Nat} (U V : Submodule (ZMod 3) (Syndrome r))
    (f g : Syndrome r →ₗ[ZMod 3] ZMod 3)
    (agree : ∀ x, x ∈ U → x ∈ V → f x = g x)
    (a a' b b' : Syndrome r) (ha : a ∈ U) (ha' : a' ∈ U)
    (hb : b ∈ V) (hb' : b' ∈ V) (eq : a+b = a'+b') :
    f a+g b = f a'+g b' := by
  have e : a-a' = b'-b := by
    calc
      a-a' = (a+b)-(a'+b) := by abel
      _ = (a'+b')-(a'+b) := by rw [eq]
      _ = b'-b := by abel
  have he := agree (a-a') (U.sub_mem ha ha') (by rw [e]; exact V.sub_mem hb' hb)
  have he' : f (a-a') = g (b'-b) := he.trans (congrArg g e)
  simp only [map_sub] at he'
  calc
    f a+g b = (f a-f a')+(f a'+g b) := by abel
    _ = (g b'-g b)+(f a'+g b) := by rw [he']
    _ = f a'+g b' := by abel

-- Local agreement on pairwise intersections is not sufficient:
-- e1,e2,e1+e2 have pairwise zero intersections, yet the three
-- local values are constrained by one collective linear dependence.
theorem collective_relation (f : Syndrome 2 →ₗ[ZMod 3] ZMod 3)
    (a b : Syndrome 2) : f (a+b) = f a+f b := map_add f a b

-- Correct sufficient stopping rule: the retained direction itself
-- must pay the full directional error, including the factor of two.
theorem stop_direction (head actual radius eps : ℚ)
    (error : head-radius ≤ actual) (ready : -eps ≤ head-radius) :
    -eps ≤ actual := ready.trans error

theorem zero_sum_small_tail (a b c radius eps : ℚ)
    (h : a+b+c=0) (hr : radius ≤ eps) :
    -eps ≤ a-radius ∨ -eps ≤ b-radius ∨ -eps ≤ c-radius := by
  by_cases ha : 0 ≤ a
  · exact Or.inl (by linarith)
  by_cases hb : 0 ≤ b
  · exact Or.inr (Or.inl (by linarith))
  exact Or.inr (Or.inr (by linarith))

-- Explicit countercontrol to the weaker amplitude-only test:
-- H=(0,4,4), |character|=4, E=3, w=1, eps=1/8.
theorem amplitude_threshold_insufficient :
    (4:ℚ) > 3+1/8 ∧
    (-8:ℚ)-2*3 < -1/8 ∧ (4:ℚ)-2*3 < -1/8 := by norm_num

end PNPF3CollectiveNormal

namespace PNPCutRankFirewall

-- Full communication rank over F2 is compatible with a linear
-- equality circuit. Equality's matrix is literally the identity.
def equalityMatrix (n : Nat) : Matrix (Fin n → Bool) (Fin n → Bool) (ZMod 2) :=
  fun x y => if x=y then 1 else 0

theorem equalityMatrix_one (n : Nat) : equalityMatrix n = 1 := by
  classical
  ext x y
  simp [equalityMatrix, Matrix.one_apply]

theorem equalityMatrix_det (n : Nat) : (equalityMatrix n).det = 1 := by
  rw [equalityMatrix_one, Matrix.det_one]

end PNPCutRankFirewall

namespace PNPGuardedTranslation

-- Compose two already discovered, selected blocks. The requirement
-- transport pays the original first block's displacement.
theorem displacement_append (a b : List Rule) :
    displacement (a++b) = displacement a+displacement b := by
  induction a with
  | nil => simp [displacement]
  | cons x xs ih =>
    rcases x with ⟨g,d⟩
    simp only [List.cons_append,displacement,ih]
    ring

theorem need_append (a b : List Rule) :
    need (a++b) = max (need a) (need b-displacement a) := by
  induction a with
  | nil => simp [need,displacement]
    have h : 0 ≤ need b := by
      cases b with
      | nil => simp [need]
      | cons x xs => rcases x with ⟨g,d⟩; simp only [need]; exact le_max_left _ _
    omega
  | cons x xs ih =>
    rcases x with ⟨g,d⟩
    simp only [List.cons_append,need,displacement,ih]
    omega

-- A higher-priority guard dominated by another forbidden guard is
-- redundant. This applies to each integer repetition independently.
theorem dominated_guard {ι : Type*} (v a b : ι → ℤ)
    (h : ∀ i, a i ≤ b i) :
    (∀ i, b i ≤ v i) → (∀ i, a i ≤ v i) :=
  fun hb i => (h i).trans (hb i)

end PNPGuardedTranslation


/-! Strict-degree PC3 versus reduced function arithmetic. The pinned
PEqualNP.ProofComplexity.PC3Derivable (4db4bf95) tests unreduced degree.
For the single-variable system x²+1, x³-x over F₃, cap 2 excludes
the field axiom. The coefficient model below is the exact remaining
cap-2 rule fragment, not an import of the external inductive type. -/
namespace PNPStrictPC3Boundary

abbrev Coeff2 := ZMod 3 × ZMod 3 × ZMod 3

def add (p q : Coeff2) : Coeff2 :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
def scale (a : ZMod 3) (p : Coeff2) : Coeff2 :=
  (a*p.1,a*p.2.1,a*p.2.2)
def mulX (p : Coeff2) : Coeff2 := (0,p.1,p.2.1)
def reducedMulX (p : Coeff2) : Coeff2 := (0,p.1+p.2.2,p.2.1)

inductive StrictTwo : Coeff2 → Prop
  | ax : StrictTwo (1,0,1)
  | zero : StrictTwo (0,0,0)
  | plus {p q} : StrictTwo p → StrictTwo q → StrictTwo (add p q)
  | scalar (a) {p} : StrictTwo p → StrictTwo (scale a p)
  | timesX {p} : StrictTwo p → p.2.2 = 0 → StrictTwo (mulX p)

theorem strict_invariant {p : Coeff2} (h : StrictTwo p) :
    p.2.1 = 0 ∧ p.1 = p.2.2 := by
  induction h with
  | ax => exact ⟨rfl,rfl⟩
  | zero => exact ⟨rfl,rfl⟩
  | plus hp hq ihp ihq =>
    simp [add,ihp.1,ihq.1,ihp.2,ihq.2]
  | scalar a hp ih =>
    simp [scale,ih.1,ih.2]
  | timesX hp hd ih =>
    simp [mulX,ih.1,ih.2,hd]

theorem strict_no_refutation : ¬ StrictTwo (1,0,0) := by
  intro h
  have e := (strict_invariant h).2
  change (1 : ZMod 3) = 0 at e
  exact one_ne_zero e

theorem reduced_derivation :
    reducedMulX (1,0,1) = (0,2,0) ∧
    scale 2 (reducedMulX (1,0,1)) = (0,1,0) ∧
    reducedMulX (0,1,0) = (0,0,1) ∧
    add (1,0,1) (scale 2 (0,0,1)) = (1,0,0) := by
  decide

theorem no_root (x : ZMod 3) : x*x+1 ≠ 0 := by
  fin_cases x <;> decide

#print axioms strict_no_refutation
#print axioms reduced_derivation
end PNPStrictPC3Boundary


/-! §96: a reduced coordinate multiplication pays an explicit
Frobenius carry. Algebraic identity over any commutative ring; degree
ledger refers to unreduced monomial multipliers, not function degree.
The full PC3 donor inductive import remains separate. -/
namespace PNPFrobeniusDegreeDebt

theorem base_frobenius (x : ZMod 3) : x^3=x := by
  fin_cases x <;> decide

theorem coordinate_frobenius {r : Nat} (x : Fin r → ZMod 3) :
    (fun i => (x i)^3) = x := by
  funext i
  exact base_frobenius (x i)

theorem monomial_carry {R : Type*} [CommRing R] (a x : R) (k : Nat) :
    a*x^(k+3) - a*x^(k+1) = a*x^k*(x^3-x) := by
  rw [pow_add x k 3, pow_add x k 1, pow_one]
  ring

theorem coordinate_carry {R : Type*} [CommRing R] (a b x : R) :
    x*(a*x^2+b) = a*x+b*x+a*(x^3-x) := by ring

-- The arbitrary number of degree-limited correction terms does not
-- increase the peak degree: addition combines, never multiplies them.
theorem carries_sum {R : Type*} [CommRing R] {I : Type*}
    (s : Finset I) (a b x : I → R) :
    (∑ i ∈ s, x i*(a i*(x i)^2+b i)) =
      (∑ i ∈ s, (a i*x i+b i*x i)) +
      (∑ i ∈ s, a i*((x i)^3-x i)) := by
  classical
  calc
    _ = ∑ i ∈ s, (a i*x i+b i*x i+a i*((x i)^3-x i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact coordinate_carry (a i) (b i) (x i)
    _ = _ := Finset.sum_add_distrib

theorem carry_degree (B h : Nat) (source : h+2≤B) :
    h+3≤B+1 ∧ h+1≤B+1 := by omega

theorem multiplier_prefix_degree (B h k : Nat) (source : h+2≤B)
    (prefix : k≤h) : k+3≤B+1 := by omega

-- Precise linearized receipt: raw product = reduced result + sum
-- of scalar-monomial field axioms. Degree of the multiplied source
-- monomial is h+3; every step deriving the correction has degree
-- at most this. This is not a bound on the number of source terms.
theorem paid_carry {R : Type*} [CommRing R] (a x : R) (h B : Nat)
    (bound : h+2≤B) :
    a*x^(h+3) - a*x^h*(x^3-x) = a*x^(h+1) ∧
      (∀ k≤h, k+3≤B+1) := by
  constructor
  · have e := monomial_carry a x h
    calc
      a*x^(h+3) - a*x^h*(x^3-x) = a*x^(h+3) - (a*x^(h+3)-a*x^(h+1)) := by rw [← e]
      _ = a*x^(h+1) := by ring
  · intro k hk
    exact multiplier_prefix_degree B h k bound hk

#print axioms base_frobenius
#print axioms paid_carry
end PNPFrobeniusDegreeDebt


/-! §97: exact filtration lemma for the strict-PC3 echelon receiver.
Coordinates are monomials ordered by increasing total degree (ties
arbitrary); a high pivot cannot cancel against any later row.
Classical Gaussian elimination / Clegg–Edmonds–Impagliazzo proof search.
Johl Brown / DASHI: original proof-preserving receiver. -/
namespace PNPStrictPC3Filtration

abbrev Coefficients := Nat → ZMod 3

structure WeightedRow where
  pivot : Nat
  row : Coefficients
  weight : ZMod 3

def sumRows : List WeightedRow → Coefficients
  | [] => fun _ => 0
  | a :: as => fun i => a.weight * a.row i + sumRows as i

def RowOK (a : WeightedRow) : Prop :=
  a.row a.pivot = 1 ∧ ∀ i, a.pivot < i → a.row i = 0

def Ordered : List WeightedRow → Prop
  | [] => True
  | a :: as => RowOK a ∧ (∀ b ∈ as, b.pivot < a.pivot) ∧ Ordered as

def Low (cut : Nat) (p : Coefficients) : Prop :=
  ∀ i, cut ≤ i → p i = 0

theorem sum_above (as : List WeightedRow) (i : Nat)
    (h : ∀ a ∈ as, RowOK a ∧ a.pivot < i) :
    sumRows as i = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ as, RowOK b ∧ b.pivot < i :=
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp [sumRows, ha.1.2 i ha.2, ih ht]

theorem ordered_row {as : List WeightedRow} (h : Ordered as)
    (a : WeightedRow) (ha : a ∈ as) : RowOK a := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact h.1
    · exact ih h.2.2 ht

-- Every low-degree linear combination is already a combination of
-- the low-pivot rows. This is why the queue must be degree-first.
theorem low_weights_zero (as : List WeightedRow) (cut : Nat)
    (ord : Ordered as) (low : Low cut (sumRows as)) :
    ∀ a ∈ as, cut ≤ a.pivot → a.weight = 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ha := ord.1
    have ho := ord.2.2
    have htail : ∀ b ∈ as, RowOK b ∧ b.pivot < a.pivot :=
      fun b hb => ⟨ordered_row ho b hb, ord.2.1 b hb⟩
    by_cases hc : cut ≤ a.pivot
    · have hz := low a.pivot hc
      have hw : a.weight = 0 := by
        simpa [sumRows, ha.1, sum_above as a.pivot htail] using hz
      have hl : Low cut (sumRows as) := by
        intro i hi
        simpa [sumRows,hw] using low i hi
      intro b hb hbp
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hw
      · exact ih ho hl b hb hbp
    · intro b hb hbp
      rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (hc hbp)
      · have ht := ord.2.1 b hb
        omega

theorem low_filter_exact (as : List WeightedRow) (cut : Nat)
    (ord : Ordered as) (low : Low cut (sumRows as)) :
    sumRows (as.filter fun a => decide (a.pivot < cut)) = sumRows as := by
  have z := low_weights_zero as cut ord low
  have aux : ∀ bs : List WeightedRow,
      (∀ a ∈ bs, cut ≤ a.pivot → a.weight = 0) →
      sumRows (bs.filter fun a => decide (a.pivot < cut)) = sumRows bs := by
    intro bs
    induction bs with
    | nil => intro; rfl
    | cons b bs ih =>
      intro hb
      have ht := ih (fun a ha => hb a (List.mem_cons_of_mem _ ha))
      by_cases h : b.pivot < cut
      · simp [List.filter_cons,h,sumRows,ht]
      · have hw := hb b (by simp) (by omega)
        simp [List.filter_cons,h,sumRows,hw,ht]
  exact aux as z

-- Exact rule-interface invariant. Once the retained subspace is
-- closed under every admitted variable multiplication, induction
-- on the strict source calculus excludes any absent consequence.
section Closure
variable {P I : Type} [AddCommMonoid P] [SMul (ZMod 3) P]
variable (F : P → Prop) (degree : P → Nat) (mulX : I → P → P) (B : Nat)

inductive Derivable : P → Prop
  | ax {p} : F p → degree p ≤ B → Derivable p
  | zero : Derivable 0
  | add {p q} : Derivable p → Derivable q → Derivable (p+q)
  | smul (c : ZMod 3) {p} : Derivable p → Derivable (c • p)
  | mul (j : I) {p} : Derivable p → degree (mulX j p) ≤ B → Derivable (mulX j p)

theorem closed_contains (C : P → Prop)
    (ax : ∀ p, F p → degree p ≤ B → C p)
    (zero : C 0)
    (add : ∀ p q, C p → C q → C (p+q))
    (smul : ∀ c p, C p → C (c • p))
    (mul : ∀ j p, C p → degree (mulX j p) ≤ B → C (mulX j p))
    {p} (h : Derivable F degree mulX B p) : C p := by
  induction h with
  | ax hf hd => exact ax _ hf hd
  | zero => exact zero
  | add hp hq ihp ihq => exact add _ _ ihp ihq
  | smul c hp ih => exact smul c _ ih
  | mul j hp hd ih => exact mul j _ ih hd

end Closure

#print axioms low_filter_exact
#print axioms closed_contains
end PNPStrictPC3Filtration


/-! §97: pointwise correctness of the original signed Boolean CNF
encoding. Boolean guards are indispensable: the prime field itself
contains a third value. The expanded polynomial receiver is separate
from the original source-counting syndrome folds. -/
namespace PNPStrictPC3BooleanSource

def embed (b : Bool) : ZMod 3 := if b then 1 else 0

theorem guard_iff (x : ZMod 3) : x^2-x=0 ↔ x=0 ∨ x=1 := by
  fin_cases x <;> decide

def falseFactor (sign value : Bool) : ZMod 3 :=
  if sign then 1-embed value else embed value

theorem factor_zero_iff (sign value : Bool) :
    falseFactor sign value=0 ↔ sign=value := by
  cases sign <;> cases value <;> decide

def clauseProduct : List (Bool × Bool) → ZMod 3
  | [] => 1
  | (s,v)::ls => falseFactor s v * clauseProduct ls

theorem clause_zero_iff (ls : List (Bool × Bool)) :
    clauseProduct ls=0 ↔ ∃ l ∈ ls, l.1=l.2 := by
  induction ls with
  | nil => simp [clauseProduct]
  | cons a ls ih =>
    rcases a with ⟨s,v⟩
    simp [clauseProduct,mul_eq_zero,factor_zero_iff,ih]

def encodedClause {n : Nat} (x : Fin n → Bool)
    (c : List (Fin n × Bool)) : ZMod 3 :=
  clauseProduct (c.map fun l => (l.2,x l.1))

theorem encodedClause_exact {n : Nat} (x : Fin n → Bool)
    (c : List (Fin n × Bool)) :
    encodedClause x c=0 ↔ ∃ l ∈ c, x l.1=l.2 := by
  rw [encodedClause,clause_zero_iff]
  constructor
  · rintro ⟨p,hp,eq⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact ⟨l,hl,eq.symm⟩
  · rintro ⟨l,hl,eq⟩
    exact ⟨(l.2,x l.1),List.mem_map.mpr ⟨l,hl,rfl⟩,eq.symm⟩

theorem source_exact {n : Nat} (x : Fin n → Bool)
    (F : List (List (Fin n × Bool))) :
    (∀ c ∈ F, encodedClause x c=0) ↔
      (∀ c ∈ F, ∃ l ∈ c, x l.1=l.2) := by
  constructor
  · intro h c hc
    exact (encodedClause_exact x c).mp (h c hc)
  · intro h c hc
    exact (encodedClause_exact x c).mpr (h c hc)

#print axioms guard_iff
#print axioms source_exact
end PNPStrictPC3BooleanSource


/-! The reduced multiplication filtration is coordinate-specific.
A canonical exponent is 0,1,2; multiplication sends it to 1,2,1.
Among admitted monomials the forbidden output has exactly one
possible preimage (the rest of the exponents is unchanged).
Consequently cancellations cannot hide an unsafe coefficient. -/
namespace PNPReducedPC3Filtration

def nextExponent : Fin 3 → Nat
  | ⟨0,_⟩ => 1
  | ⟨1,_⟩ => 2
  | ⟨2,_⟩ => 1

theorem unsafe_exact (B other : Nat) (e : Fin 3)
    (admitted : other+e.val≤B) :
    B<other+nextExponent e ↔ other+e.val=B ∧ e.val<2 := by
  fin_cases e <;> simp [nextExponent] at * <;> omega

theorem unsafe_injective (B other : Nat) (e f : Fin 3)
    (he : other+e.val≤B) (hf : other+f.val≤B)
    (hu : B<other+nextExponent e)
    (eq : nextExponent e=nextExponent f) : e=f := by
  fin_cases e <;> fin_cases f <;> simp [nextExponent] at * <;> omega

-- Nonnegative monomial inventories; two candidate lists with the
-- same other coordinates have the same other-degree. This is the
-- actual high-output uniqueness, not an assumption of independence.
theorem unique_high_preimage {R : Type} (otherDegree : R → Nat)
    (B : Nat) (a b : R × Fin 3)
    (ha : otherDegree a.1+a.2.val≤B)
    (hb : otherDegree b.1+b.2.val≤B)
    (high : B<otherDegree a.1+nextExponent a.2)
    (eq : (a.1,nextExponent a.2)=(b.1,nextExponent b.2)) : a=b := by
  rcases a with ⟨r,e⟩
  rcases b with ⟨s,f⟩
  have hrs : r=s := congrArg Prod.fst eq
  subst s
  have hef : nextExponent e=nextExponent f := congrArg Prod.snd eq
  have h := unsafe_injective B (otherDegree r) e f ha hb high hef
  subst f
  rfl

#print axioms unsafe_exact
#print axioms unique_high_preimage
end PNPReducedPC3Filtration


/-! §98: signed edge differences, tree reconstruction and strict
linear substitution. The source graph-homomorphism owner is reused
on the Agda side. Classical chromatic/tension correspondence. -/
namespace PNPColourTension

def delta (a b : ZMod 3) : ZMod 3 := b-a

theorem edge_nonzero (a b : ZMod 3) : delta a b ≠ 0 ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

theorem edge_polynomial (a b : ZMod 3) : (b-a)^2-1=0 ↔ a≠b := by
  fin_cases a <;> fin_cases b <;> decide

def walkEnd {V : Type*} (u : V) : List V → V
  | [] => u
  | v::vs => walkEnd v vs

def walkDelta {V : Type*} (x : V → ZMod 3) (u : V) : List V → ZMod 3
  | [] => 0
  | v::vs => delta (x u) (x v) + walkDelta x v vs

theorem walk_telescope {V : Type*} (x : V → ZMod 3) (u : V)
    (vs : List V) : walkDelta x u vs = x (walkEnd u vs)-x u := by
  induction vs generalizing u with
  | nil => simp [walkDelta,walkEnd]
  | cons v vs ih =>
    simp only [walkDelta,walkEnd,ih,delta]
    ring

theorem root_reopen {V : Type*} (x : V → ZMod 3) (u : V)
    (vs : List V) : x u+walkDelta x u vs=x (walkEnd u vs) := by
  rw [walk_telescope]
  ring

theorem chord_residual {V : Type*} (x : V → ZMod 3) (root u v : V)
    (p q : List V) (hp : walkEnd root p=u) (hq : walkEnd root q=v) :
    delta (x u) (x v) - (walkDelta x root q-walkDelta x root p)=0 := by
  rw [walk_telescope,walk_telescope,hp,hq]
  unfold delta
  ring

theorem cubic_sub {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a-b)^3-(a-b)=(a^3-a)-(b^3-b) := by
  have h3 : (3:R)=0 := CharP.cast_eq_zero R 3
  calc
    _ = (a^3-a)-(b^3-b)+3*(a*b^2-a^2*b) := by ring
    _ = _ := by rw [h3]; ring

theorem cubic_add {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a+b)^3-(a+b)=(a^3-a)+(b^3-b) := by
  have h3 : (3:R)=0 := CharP.cast_eq_zero R 3
  calc
    _ = (a^3-a)+(b^3-b)+3*(a^2*b+a*b^2) := by ring
    _ = _ := by rw [h3]; ring

-- A source mulX in the chart expands into admitted variable products.
-- Degree payment uses the original strict rule, not a quotient axiom.
open MvPolynomial
open PNPStrictPC3Filtration

abbrev Poly (I : Type) := MvPolynomial I (ZMod 3)
abbrev D {I : Type} (F : Poly I → Prop) (B : Nat) :=
  Derivable F MvPolynomial.totalDegree (fun j p => X j*p) B

theorem sum_derived {I J : Type} (F : Poly I → Prop) (B : Nat)
    (s : Finset J) (p : J → Poly I) (h : ∀ j∈s, D F B (p j)) :
    D F B (∑ j∈s, p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Derivable.zero : D F B 0)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact Derivable.add (h j (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem linear_mul_derived {I : Type} (F : Poly I → Prop) (B : Nat)
    (p : Poly I) (hp : D F B p) (hd : p.totalDegree+1≤B)
    (s : Finset I) (a : I → ZMod 3) :
    D F B ((∑ i∈s, a i • X i)*p) := by
  classical
  rw [Finset.sum_mul]
  apply sum_derived F B s
  intro i hi
  have hdeg : (X i*p).totalDegree≤B := by
    have h := MvPolynomial.totalDegree_mul (X i : Poly I) p
    rw [MvPolynomial.totalDegree_X] at h
    omega
  have hmul : D F B (X i*p) := Derivable.mul i hp hdeg
  simpa [smul_mul_assoc] using
    (Derivable.smul (a i) hmul : D F B (a i • (X i*p)))

#print axioms root_reopen
#print axioms chord_residual
#print axioms cubic_sub
#print axioms linear_mul_derived
end PNPColourTension


/-! §99: the collective boundary is a representation parameter, not
a lower bound on arbitrary computation. The balanced bipartite edge
cut has a growing graphic-rank intersection; identical neighbourhoods
supply an exact representative quotient independently of that width. -/
namespace PNPCollectiveWidth

-- Merging two nontrivial component rank budgets can only increase
-- the square envelope for the number of bipartite edges.
theorem component_square_merge (a b : ℤ) (ha : 1≤a) (hb : 1≤b) :
    (a+1)^2+(b+1)^2≤(a+b+1)^2 := by
  have h : 0≤(a-1)*(b-1) := mul_nonneg (by omega) (by omega)
  nlinarith

theorem bipartite_component_edges (l r : ℤ) :
    4*(l*r)≤(l+r)^2 := by nlinarith [sq_nonneg (l-r)]

theorem balanced_rank_bound (k a : ℤ) (hk : 1≤k) (ha : 0≤a)
    (edgeEnvelope : 4*k^2≤3*(a+1)^2) : 9*k≤8*(a+1) := by
  by_contra! h
  have pos : 0 < (9*k-8*(a+1))*(9*k+8*(a+1)) :=
    mul_pos (by omega) (by omega)
  nlinarith [sq_nonneg k]

theorem bipartite_width_bound (k a b : ℤ) (hk : 1≤k)
    (ha : 0≤a) (hb : 0≤b)
    (cutA : 4*k^2≤3*(a+1)^2)
    (cutB : 4*k^2≤3*(b+1)^2) :
    k≤4*(a+b-(2*k-1)+1) := by
  have h1 := balanced_rank_bound k a hk ha cutA
  have h2 := balanced_rank_bound k b hk hb cutB
  omega

theorem crown_rank_bound (k a : ℤ) (hk : 2≤k) (ha : 0≤a)
    (edgeEnvelope : 4*k*(k-1)≤3*(a+1)^2) : 9*k≤8*(a+2) := by
  by_contra! h
  have pos : 0 < (9*k-8-8*(a+1))*(9*k-8+8*(a+1)) :=
    mul_pos (by omega) (by omega)
  nlinarith [sq_nonneg k]

theorem crown_width_bound (k a b : ℤ) (hk : 2≤k)
    (ha : 0≤a) (hb : 0≤b)
    (cutA : 4*k*(k-1)≤3*(a+1)^2)
    (cutB : 4*k*(k-1)≤3*(b+1)^2) :
    k≤4*(a+b-(2*k-1)+3) := by
  have h1 := crown_rank_bound k a hk ha cutA
  have h2 := crown_rank_bound k b hk hb cutB
  omega

-- Exact support-class witness: choosing one representative of each
-- nonempty used-colour set respects every complete interclass edge.
theorem support_witness {I : Type} (used : I → Finset (Fin 3))
    (choose : I → Fin 3) (mem : ∀ i, choose i ∈ used i)
    (adj : I → I → Prop)
    (disjoint : ∀ i j, adj i j → Disjoint (used i) (used j)) :
    ∀ i j, adj i j → choose i ≠ choose j := by
  intro i j h eq
  have hj : choose i ∈ used j := by rw [eq]; exact mem j
  exact (Finset.disjoint_left.mp (disjoint i j h)) (mem i) hj

-- Exact representative retraction on the original undirected graph.
theorem same_neighbour_recolour {V : Type} (adj : V → V → Prop)
    (symm : ∀ u v, adj u v → adj v u) (rep : V → V)
    (same : ∀ u v, adj u v ↔ adj (rep u) v)
    (x : V → Fin 3) (proper : ∀ u v, adj u v → x u ≠ x v) :
    ∀ u v, adj u v → x (rep u) ≠ x (rep v) := by
  intro u v h
  have h1 := (same u v).mp h
  have h2 := (same v (rep u)).mp (symm _ _ h1)
  exact proper _ _ (symm _ _ h2)

#print axioms component_square_merge
#print axioms bipartite_width_bound
#print axioms crown_width_bound
#print axioms same_neighbour_recolour
end PNPCollectiveWidth


namespace PNPCollectiveWidth

-- Exact finite-dimensional collective boundary. The union span is
-- the join of the two factor spaces; there is no graph-only analogy.
theorem collective_rank_identity {n : Nat}
    (U V : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Module.finrank (ZMod 3) ↥(U ⊓ V) +
      Module.finrank (ZMod 3) ↥(U ⊔ V) =
    Module.finrank (ZMod 3) ↥U + Module.finrank (ZMod 3) ↥V := by
  rw [Nat.add_comm (Module.finrank (ZMod 3) ↥(U ⊓ V))]
  exact Submodule.finrank_sup_add_finrank_inf_eq U V

#print axioms collective_rank_identity
end PNPCollectiveWidth


/-! §100: the local 27-address chart has exactly four Boolean
input/output lifts. All affine equations use the original prime
field, and the Boolean domain guard is indispensable. -/
namespace PNPFunctionalMotif

def bit (a : Bool) : ZMod 3 := if a then 1 else 0

def gate (a b z w s : Bool) : Prop :=
  bit a + bit b = bit z + 2 * bit w ∧ bit z + bit w + bit s = 1

theorem gate_exact (a b z w s : Bool) :
    gate a b z w s ↔
      z = (a != b) ∧ w = (a && b) ∧ s = !(a || b) := by
  cases a <;> cases b <;> cases z <;> cases w <;> cases s <;> decide

theorem gate_unique (a b : Bool) :
    ∃! t : Bool × Bool × Bool, gate a b t.1 t.2.1 t.2.2 := by
  refine ⟨(a != b, a && b, !(a || b)), ?_, ?_⟩
  · exact (gate_exact _ _ _ _ _).2 ⟨rfl,rfl,rfl⟩
  · rintro ⟨z,w,s⟩ h
    obtain ⟨hz,hw,hs⟩ := (gate_exact _ _ _ _ _).1 h
    subst z
    subst w
    subst s
    rfl

-- Exact squared magnitude of an Eisenstein character sum.
-- A nonmultiple-of-three source mass excludes every zero coefficient.
def energy (h0 h1 h2 : ℤ) : ℤ :=
  (h0-h2)^2-(h0-h2)*(h1-h2)+(h1-h2)^2

theorem energy_zero_equal (h0 h1 h2 : ℤ) :
    energy h0 h1 h2 = 0 → h0 = h1 ∧ h1 = h2 := by
  intro h
  unfold energy at h
  have hs : (h0-h2)^2+(h1-h2)^2+(h0-h1)^2=0 := by nlinarith
  have h0' : h0-h2=0 := by nlinarith [sq_nonneg (h1-h2),sq_nonneg (h0-h1)]
  have h1' : h1-h2=0 := by nlinarith [sq_nonneg (h0-h2),sq_nonneg (h0-h1)]
  omega

theorem nonzero_energy_of_mass (h0 h1 h2 : ℤ)
    (h : ¬ 3 ∣ h0+h1+h2) : energy h0 h1 h2 ≠ 0 := by
  intro hz
  obtain ⟨e,f⟩ := energy_zero_equal h0 h1 h2 hz
  apply h
  refine ⟨h2, ?_⟩
  omega

#print axioms gate_exact
#print axioms gate_unique
#print axioms nonzero_energy_of_mass
end PNPFunctionalMotif


namespace PNPFunctionalMotif

abbrev Triple := Bool × Bool × Bool

-- The clause compiler is a chronological left-fold: its first
-- false-literal bit is the seed, and each next bit appends one gate.
def runChain : Bool → List Bool → Bool × List Triple
  | a, [] => (a,[])
  | a, b::bs =>
      let t := runChain (a && b) bs
      (t.1,(a != b,a && b,!(a || b))::t.2)

def Chain : Bool → List Bool → Bool → List Triple → Prop
  | a, [], out, ts => out=a ∧ ts=[]
  | a, b::bs, out, ts =>
      ∃ z w s rest, ts=(z,w,s)::rest ∧ gate a b z w s ∧
        Chain w bs out rest

theorem chain_exact (a : Bool) (bs : List Bool) (out : Bool)
    (ts : List Triple) :
    Chain a bs out ts ↔ (out,ts)=runChain a bs := by
  induction bs generalizing a out ts with
  | nil => simp [Chain,runChain]
  | cons b bs ih =>
    change (∃ z w s rest, ts=(z,w,s)::rest ∧ gate a b z w s ∧
      Chain w bs out rest) ↔ (out,ts)=runChain a (b::bs)
    constructor
    · rintro ⟨z,w,s,rest,rfl,hg,ht⟩
      obtain ⟨hz,hw,hs⟩ := (gate_exact _ _ _ _ _).1 hg
      subst z
      subst w
      subst s
      have e := (ih (a && b) out rest).mp ht
      simp only [runChain]
      rw [← e]
    · intro h
      let t := runChain (a && b) bs
      have e : (out,ts)=(t.1,(a != b,a && b,!(a || b))::t.2) := h
      have e1 : out=t.1 := congrArg Prod.fst e
      have e2 : ts=(a != b,a && b,!(a || b))::t.2 := congrArg Prod.snd e
      refine ⟨a != b,a && b,!(a || b),t.2,e2,?_,?_⟩
      · exact (gate_exact _ _ _ _ _).2 ⟨rfl,rfl,rfl⟩
      · apply (ih (a && b) out t.2).mpr
        rw [e1]
        exact Prod.eta t

theorem chain_output (a : Bool) (bs : List Bool) :
    (runChain a bs).1=bs.foldl (fun x y => x && y) a := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih (a && b)

theorem chain_has_unique_lift (a : Bool) (bs : List Bool) :
    ∃! t : Bool × List Triple, Chain a bs t.1 t.2 := by
  refine ⟨runChain a bs,?_,?_⟩
  · exact (chain_exact _ _ _ _).mpr (Prod.eta _)
  · rintro ⟨out,ts⟩ h
    exact (chain_exact _ _ _ _).mp h

#print axioms chain_exact
#print axioms chain_has_unique_lift
end PNPFunctionalMotif


namespace PNPFunctionalMotif

-- A single nonzero reference homogenizes every affine row.
-- The same reference is used by all rows and all source coordinates.
theorem homogeneous_row {n : Nat} (a b : Fin n → ZMod 3)
    (t h : ZMod 3) (hh : h≠0) :
    (∑ i, a i*(h*(1+b i))) = h*(t+∑ i, a i) ↔
      (∑ i, a i*b i)=t := by
  classical
  have e : (∑ i, a i*(h*(1+b i))) =
      h*((∑ i, a i)+(∑ i, a i*b i)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [e]
  constructor
  · intro he
    have hz : h*((∑ i, a i*b i)-t)=0 := by
      linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hh)
  · intro he
    rw [he,add_comm t]

theorem signed_bit_reopen (h : ZMod 3) (b : Bool) (hh : h≠0) :
    h*(1+bit b)≠0 ∧ h*(h*(1+bit b))-1=bit b := by
  fin_cases h <;> cases b <;> first | exact False.elim (hh rfl) | decide

-- Use a case split on the three actual residues; no extension field
-- Frobenius or a new scalar codec is introduced.
theorem full_support_bit_unique (h y : ZMod 3) (hh : h≠0) (hy : y≠0) :
    ∃! b : Bool, y=h*(1+bit b) := by
  fin_cases h <;> fin_cases y <;> first | exact False.elim (hh rfl) | exact False.elim (hy rfl) | decide

#print axioms homogeneous_row
#print axioms signed_bit_reopen
#print axioms full_support_bit_unique
end PNPFunctionalMotif


/-! §101: primal full-support contraction. No zero free coordinate is
permitted: free coordinates are an information set of the actual code. -/
namespace PNPPrimalSignedContraction

theorem pair_nonzero_iff (u v : ZMod 3) (hu : u≠0) (hv : v≠0) :
    u+v≠0 ↔ u=v := by
  fin_cases u <;> fin_cases v <;>
    first | exact False.elim (hu rfl) | exact False.elim (hv rfl) | decide

theorem signed_merge_iff (x y s : ZMod 3)
    (hx : x≠0) (hy : y≠0) (hs : s≠0) :
    x+s*y≠0 ↔ y=s*x := by
  fin_cases x <;> fin_cases y <;> fin_cases s <;>
    first | exact False.elim (hx rfl) | exact False.elim (hy rfl) |
      exact False.elim (hs rfl) | decide

theorem projective_nonzero_iff (x s : ZMod 3) (hs : s≠0) :
    s*x≠0 ↔ x≠0 := by
  fin_cases x <;> fin_cases s <;>
    first | exact False.elim (hs rfl) | decide

theorem signed_substitution (a b x y s rest : ZMod 3)
    (h : y=s*x) : rest+a*x+b*y=rest+(a+b*s)*x := by
  rw [h]
  ring

theorem triple_nonzero_iff (u v w : ZMod 3)
    (hu : u≠0) (hv : v≠0) (hw : w≠0) :
    u+v+w≠0 ↔ ¬(u=v ∧ v=w) := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    first | exact False.elim (hu rfl) | exact False.elim (hv rfl) |
      exact False.elim (hw rfl) | decide

-- Given a fixed ordered cut, unstarted row sums are zero. Completed
-- rows have already passed. The remaining crossing coordinates,
-- together with the cut index, determine every suffix acceptance.
theorem continuation_congr {I : Type} (live : I → Prop)
    (p q : I → ZMod 3) (suffix : I → ZMod 3)
    (eq : ∀ i, live i → p i=q i) :
    (∀ i, live i → p i+suffix i≠0) ↔
      (∀ i, live i → q i+suffix i≠0) := by
  constructor
  · intro h i hi
    rw [← eq i hi]
    exact h i hi
  · intro h i hi
    rw [eq i hi]
    exact h i hi

theorem full_support_negation {I : Type} (x : I → ZMod 3) :
    (∀ i, x i≠0) ↔ (∀ i, -x i≠0) := by
  simp

theorem reference_sign_split (x : ZMod 3) (hx : x≠0) :
    x=1 ∨ -x=1 := by
  fin_cases x <;> first | exact False.elim (hx rfl) | decide

theorem reference_sign_disjoint (x : ZMod 3) :
    ¬(x=1 ∧ -x=1) := by
  fin_cases x <;> decide

#print axioms signed_merge_iff
#print axioms signed_substitution
#print axioms triple_nonzero_iff
#print axioms continuation_congr
#print axioms reference_sign_disjoint
end PNPPrimalSignedContraction


/-! §102. Consumer-relative residual quotient: normalize future forms,
union their forbidden values, and discard values impossible on a sign
fibre. This is strictly different from retaining the raw linear image. -/
namespace PNPConsumerResidual

def sign (b : Bool) : ZMod 3 := if b then 2 else 1
def support (x : ZMod 3) : Bool := decide (x ≠ 0)

theorem sign_support (b : Bool) : support (sign b) = true := by
  cases b <;> decide

theorem sign_injective : Function.Injective sign := by
  intro a b h
  have hn : sign false ≠ sign true := by decide
  cases a <;> cases b <;>
    first | rfl | exact False.elim (hn h) | exact False.elim (hn h.symm)

theorem support_reflection (x : ZMod 3) : support (-x) = support x := by
  fin_cases x <;> decide

theorem sign_reflection (b : Bool) : sign (!b) = -sign b := by
  cases b <;> decide

theorem normalize_forbidden (s p t : ZMod 3) (hs : s ≠ 0) :
    p + s*t ≠ 0 ↔ t ≠ -s*p := by
  fin_cases s <;> fin_cases p <;> fin_cases t <;>
    first | exact False.elim (hs rfl) | decide

theorem union_forbidden {I : Type} (S : Finset I) (f : I → ZMod 3)
    (x : ZMod 3) : (∀ i ∈ S, x ≠ f i) ↔ x ∉ S.image f := by
  classical
  constructor
  · intro h hx
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hx
    exact h i hi he.symm
  · intro h i hi he
    exact h (Finset.mem_image.mpr ⟨i,hi,he.symm⟩)

theorem drop_zero_for_sign (x : ZMod 3) (hx : x ≠ 0)
    (S : Finset (ZMod 3)) : x ∉ S.erase 0 ↔ x ∉ S := by
  simp [Finset.mem_erase, hx]

theorem forbidden_complete (S : Finset (ZMod 3))
    (h : ∀ x : ZMod 3, x ≠ 0 → x ∈ S) (b : Bool) : sign b ∈ S := by
  apply h
  cases b <;> decide

-- A row observer retains the actual independent linear forms;
-- matching those values suffices for every row in their span.
theorem retained_row_exact {I J : Type} [Fintype J]
    (a : I → J → ZMod 3) (x y : J → ZMod 3)
    (eq : ∀ i, ∑ j, a i j*x j = ∑ j, a i j*y j)
    (K : Finset I) (c : I → ZMod 3) :
    (∑ i ∈ K, c i * (∑ j, a i j*x j)) =
    (∑ i ∈ K, c i * (∑ j, a i j*y j)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [eq i]

#print axioms normalize_forbidden
#print axioms union_forbidden
#print axioms drop_zero_for_sign
#print axioms retained_row_exact
end PNPConsumerResidual


/-! §103: exact mask transport under situated restrictions, and the
finite-language boundary. No resource lower bound on all algorithms. -/
namespace PNPSituatedResidual

def shift (B : Finset (ZMod 3)) (c : ZMod 3) : Finset (ZMod 3) :=
  B.image (fun t => t-c)

theorem shift_mem (B : Finset (ZMod 3)) (c x : ZMod 3) :
    x ∈ shift B c ↔ x+c ∈ B := by
  unfold shift
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp h
    have e : x+c=t := by rw [← he]; ring
    rw [e]
    exact ht
  · intro h
    exact Finset.mem_image.mpr ⟨x+c,h,by ring⟩

theorem shift_compose (B : Finset (ZMod 3)) (c d : ZMod 3) :
    shift (shift B c) d = shift B (d+c) := by
  ext x
  simp only [shift_mem]
  rw [add_assoc]

theorem shift_union (B C : Finset (ZMod 3)) (c : ZMod 3) :
    shift (B ∪ C) c = shift B c ∪ shift C c := by
  ext x
  simp only [shift_mem, Finset.mem_union]

theorem restrict_accept (B : Finset (ZMod 3)) (c x : ZMod 3) :
    x ∉ shift B c ↔ x+c ∉ B := not_congr (shift_mem B c x)

-- Different original prefix sets can require different futures,
-- even after all pointwise zero/sign distinctions are removed.
def future {n : Nat} (A b : Fin n → Bool) : Prop :=
  ∀ i, A i = true → b i = false

theorem future_injective {n : Nat} (A B : Fin n → Bool)
    (h : ∀ b, future A b ↔ future B b) : A=B := by
  classical
  funext i
  have test (C : Fin n → Bool) :
      future C (fun j => decide (j=i)) ↔ C i=false := by
    constructor
    · intro hc
      cases e : C i with
      | false => rfl
      | true => have q := hc i e; simp at q
    · intro hc j hj
      by_cases e : j=i
      · subst j; rw [hc] at hj; contradiction
      · simp [e]
  have e := h (fun j => decide (j=i))
  rw [test A, test B] at e
  cases ha : A i <;> cases hb : B i <;> simp_all

#print axioms shift_compose
#print axioms shift_union
#print axioms future_injective
end PNPSituatedResidual


/-! §104: selected additive synthesis face, recursive value carry and
complete boundary elimination. Tables are indexed by the full joint
boundary, not by pairwise marginals. -/
namespace PNPHyperfabricSynthesis

def Face (a b c : ZMod 3) : Prop := c = a+b

theorem face_unique (a b : ZMod 3) : ∃! c, Face a b c := by
  exact ⟨a+b,rfl,fun c h => h⟩

theorem pair_left_output (a c : ZMod 3) : ∃ b, Face a b c := by
  refine ⟨c-a,?_⟩
  unfold Face
  ring

theorem pair_right_output (b c : ZMod 3) : ∃ a, Face a b c := by
  refine ⟨c-b,?_⟩
  unfold Face
  ring

theorem pair_projections_not_joint : ¬ Face 0 0 1 := by
  change ¬ ((1 : ZMod 3) = 0 + 0)
  decide

theorem reassociate (a b c : ZMod 3) : (a+b)+c=a+(b+c) :=
  add_assoc a b c

-- Exact one-coordinate existential projection over the complete
-- incident conjunction. The remaining factor is unchanged.
theorem eliminate_exists {A B : Type} (p : A → B → Prop)
    (q : B → Prop) (b : B) :
    (∃ a, p a b ∧ q b) ↔ (∃ a, p a b) ∧ q b := by
  constructor
  · rintro ⟨a,h,k⟩
    exact ⟨⟨a,h⟩,k⟩
  · rintro ⟨⟨a,h⟩,k⟩
    exact ⟨a,h,k⟩

-- Weighted synthesis: disjoint interior assignments multiply,
-- and alternative pivot values add. Independent surviving factors
-- may be pulled out of the finite sum.
theorem eliminate_weight {A : Type} [Fintype A]
    (p : A → ℕ) (q : ℕ) :
    (∑ a, p a * q) = (∑ a, p a)*q := by
  rw [Finset.sum_mul]

theorem unique_face_weight (a b : ZMod 3) (f : ZMod 3 → ℕ) :
    (∑ c : ZMod 3, if c = a+b then f c else 0) = f (a+b) := by
  classical
  simp

inductive SumTree where
  | leaf : ZMod 3 → SumTree
  | join : SumTree → SumTree → SumTree

def value : SumTree → ZMod 3
  | .leaf a => a
  | .join a b => value a + value b

-- A full assignment to the internal synthesis tree.
inductive Lift : SumTree → ZMod 3 → Prop where
  | leaf (a) : Lift (.leaf a) a
  | join {a b x y} : Lift a x → Lift b y → Lift (.join a b) (x+y)

theorem lift_exists (t : SumTree) : Lift t (value t) := by
  induction t with
  | leaf a => exact Lift.leaf a
  | join a b ha hb => exact Lift.join ha hb

theorem lift_exact {t : SumTree} {v : ZMod 3} (h : Lift t v) :
    v=value t := by
  induction h with
  | leaf a => rfl
  | join ha hb ihA ihB => simp [value,ihA,ihB]

theorem lift_unique (t : SumTree) : ∃! v, Lift t v :=
  ⟨value t,lift_exists t,fun _ h => lift_exact h⟩

theorem tree_reassociate (a b c : SumTree) :
    value (.join (.join a b) c)=value (.join a (.join b c)) := by
  exact add_assoc _ _ _

#print axioms face_unique
#print axioms eliminate_exists
#print axioms eliminate_weight
#print axioms unique_face_weight
#print axioms lift_unique
end PNPHyperfabricSynthesis


/-! §105: repeated source directions have an unrestricted ternary
sum for the witness consumer, but not unit counting multiplicity. -/
namespace PNPProjectiveColumnWitness

theorem pair_section (t : ZMod 3) :
    ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ a+b=t := by
  fin_cases t <;> decide

theorem prefix_section (p t : ZMod 3) :
    ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ p+(a+b)=t := by
  obtain ⟨a,b,ha,hb,h⟩ := pair_section (t-p)
  refine ⟨a,b,ha,hb,?_⟩
  rw [h]
  ring

theorem scaled_merge (v s t a b : ZMod 3) :
    (v*s)*a+(v*t)*b=v*(s*a+t*b) := by ring

theorem scaled_pair_section (s t z : ZMod 3) (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ s*a+t*b=z := by
  fin_cases s <;> fin_cases t <;> fin_cases z <;>
    first | exact False.elim (hs rfl) | exact False.elim (ht rfl) | decide

-- A retained group coordinate has a section after any already fixed
-- prefix, including a prefix of arbitrary length.
theorem prefixed_scaled_section (p s t z : ZMod 3)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ p+(s*a+t*b)=z := by
  obtain ⟨a,b,ha,hb,h⟩ := scaled_pair_section s t (z-p) hs ht
  refine ⟨a,b,ha,hb,?_⟩
  rw [h]
  ring

-- The exact residual consumer after elimination of unrestricted
-- source directions is membership in the actual column image.
theorem unrestricted_image_iff {U V : Type*}
    [AddCommGroup U] [Module (ZMod 3) U]
    [AddCommGroup V] [Module (ZMod 3) V]
    (A : U →ₗ[ZMod 3] V) (b : V) :
    (∃ u, A u + b = 0) ↔ -b ∈ LinearMap.range A := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,?_⟩
    calc
      A u = (A u+b)-b := by abel
      _ = -b := by rw [h]; simp
  · rintro ⟨u,h⟩
    exact ⟨u,by rw [h]; simp⟩

-- No unweighted counting descent: the two-sign zero fibre has
-- two preimages and each nonzero fibre has one.
def pairMultiplicity (z : ZMod 3) : Nat :=
  ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter
    (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1+p.2=z)).card

theorem pair_multiplicities :
    pairMultiplicity 0 = 2 ∧ pairMultiplicity 1 = 1 ∧ pairMultiplicity 2 = 1 := by
  decide

#print axioms prefixed_scaled_section
#print axioms unrestricted_image_iff
#print axioms pair_multiplicities
end PNPProjectiveColumnWitness


/-! §106. The binary acceptance face becomes the Boolean zeta
face under the original antipodal row complement. Six distinct
projective columns cover a full rank-three ternary cube. -/
namespace PNPBinaryCubeSaturation

def accept (a b : Bool) : Bool := a || b
def subsetBit (a b : Bool) : Bool := !a || b

theorem rowComplement (a b : Bool) :
    accept (!a) b = subsetBit a b := rfl

def sign (a : Bool) : ZMod 3 := if a then 2 else 1

theorem six_sign_section (x y z : ZMod 3) :
    ∃ a b c d e f : Bool,
      sign a + sign d + sign e = x ∧
      sign b + sign d + sign f = y ∧
      sign c + sign e + sign f = z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

-- Transport the six-column synthesis through an arbitrary linear map.
-- No assertion about arbitrary sets of six directions.
theorem transported_section {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] (u v w : V) (x y z : ZMod 3) :
    ∃ a b c d e f : Bool,
      (sign a • u + sign b • v + sign c • w) +
        (sign d • (u+v) + sign e • (u+w) + sign f • (v+w)) =
        x • u + y • v + z • w := by
  obtain ⟨a,b,c,d,e,f,hx,hy,hz⟩ := six_sign_section x y z
  refine ⟨a,b,c,d,e,f,?_⟩
  rw [← hx, ← hy, ← hz]
  simp only [smul_add, add_smul]
  abel

#print axioms six_sign_section
#print axioms transported_section
end PNPBinaryCubeSaturation


/-! §107. Exact missing-set contraction in a fixed additive carrier. -/
namespace PNPKernelSpan

def reachableStep {V : Type*} [AddGroup V] (S : Set V) (v : V) : Set V :=
  {t | t-v ∈ S ∨ t+v ∈ S}

def missingStep {V : Type*} [AddGroup V] (D : Set V) (v : V) : Set V :=
  {t | t-v ∈ D ∧ t+v ∈ D}

theorem dual_step {V : Type*} [AddGroup V] (S : Set V) (v : V) :
    (reachableStep S v)ᶜ = missingStep Sᶜ v := by
  ext t
  change (¬ (t-v ∈ S ∨ t+v ∈ S)) ↔ (¬ t-v ∈ S) ∧ (¬ t+v ∈ S)
  exact not_or

-- A singleton missing origin is removed by adding a nonzero direction
-- in a carrier of characteristic three, with no larger ambient chart.
theorem fill_single_hole {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (v : V) (hv : v ≠ 0) :
    missingStep ({0} : Set V) v = ∅ := by
  ext t
  simp only [missingStep, Set.mem_setOf_eq, Set.mem_singleton_iff,
    Set.mem_empty_iff_false]
  constructor
  · rintro ⟨h₁,h₂⟩
    have ht : t = v := sub_eq_zero.mp h₁
    have h : v+v = 0 := ht ▸ h₂
    have hh : (2 : ZMod 3) • v = 0 := by
      rw [show (2 : ZMod 3) = 1+1 by decide, add_smul, one_smul]
      exact h
    have e : (2 : ZMod 3) * 2 = 1 := by decide
    apply hv
    calc
      v = (1 : ZMod 3) • v := (one_smul _ _).symm
      _ = (2 : ZMod 3) • ((2 : ZMod 3) • v) := by rw [smul_smul,e]
      _ = 0 := by rw [hh,smul_zero]
  · exact False.elim

theorem saturation_preserved {V : Type*} [AddGroup V] (v : V) :
    missingStep (∅ : Set V) v = ∅ := by
  ext t
  simp [missingStep]

#print axioms dual_step
#print axioms fill_single_hole
end PNPKernelSpan


/-! §108. Disjoint source witnesses compose by additive conservation.
Pairwise projections alone do not establish cyclic compatibility. -/
namespace PNPDyadicContribution

theorem conserved_iff_antipode {V : Type*} [AddCommGroup V] (a b : V) :
    a+b=0 ↔ a = -b := by
  constructor
  · intro h
    calc
      a = (a+b)-b := by abel
      _ = -b := by rw [h]; simp
  · intro h
    rw [h]
    simp

theorem disjoint_join {A B V : Type*} [AddCommGroup V]
    (f : A → V) (g : B → V) (t : V) :
    (∃ a b, f a + g b = t) ↔
      ∃ x y, (∃ a, f a=x) ∧ (∃ b, g b=y) ∧ x+y=t := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨f a,g b,⟨a,rfl⟩,⟨b,rfl⟩,h⟩
  · rintro ⟨x,y,⟨a,ha⟩,⟨b,hb⟩,h⟩
    exact ⟨a,b,by rw [ha,hb]; exact h⟩

def compose {A B C : Type*} (R : A → B → Prop) (S : B → C → Prop)
    (a : A) (c : C) : Prop := ∃ b, R a b ∧ S b c

theorem compose_assoc {A B C D : Type*}
    (R : A → B → Prop) (S : B → C → Prop) (T : C → D → Prop)
    (a : A) (d : D) :
    compose (compose R S) T a d ↔ compose R (compose S T) a d := by
  constructor
  · rintro ⟨c,⟨b,hR,hS⟩,hT⟩
    exact ⟨b,hR,⟨c,hS,hT⟩⟩
  · rintro ⟨b,hR,⟨c,hS,hT⟩⟩
    exact ⟨c,⟨b,hR,hS⟩,hT⟩

theorem cycle_cut {A B C : Type*}
    (R : A → B → Prop) (S : B → C → Prop) (T : C → A → Prop) :
    (∃ a b c, R a b ∧ S b c ∧ T c a) ↔
      ∃ a, compose (compose R S) T a a := by
  constructor
  · rintro ⟨a,b,c,hr,hs,ht⟩
    exact ⟨a,c,⟨b,hr,hs⟩,ht⟩
  · rintro ⟨a,c,⟨b,hr,hs⟩,ht⟩
    exact ⟨a,b,c,hr,hs,ht⟩

theorem component_split {A B : Type*} (p : A → Prop) (q : B → Prop) :
    (∃ a b, p a ∧ q b) ↔ (∃ a,p a) ∧ (∃ b,q b) := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a,b,ha,hb⟩

-- All unary projections are inhabited on both Boolean signs, yet
-- the three-cycle equality/equality/antipode has no section.
theorem frustrated_cycle :
    ¬ ∃ a b c : Bool, a=b ∧ b=c ∧ c=(!a) := by decide

#print axioms disjoint_join
#print axioms compose_assoc
#print axioms cycle_cut
#print axioms frustrated_cycle
end PNPDyadicContribution


/-! §109. Constructive arbitrary-depth triangular observation sections.
The unused free coordinates may be fixed before this chart is formed.
Original nonlinear membership is checked on the observed coordinates. -/
namespace PNPObservedAffine

def Word : Nat → Type
  | 0 => Unit
  | n+1 => ZMod 3 × Word n

inductive Chart : Nat → Type
  | end : Chart 0
  | pivot {n : Nat} : (Word n → ZMod 3) → Chart n → Chart (n+1)

def observe : {n : Nat} → Chart n → Word n → Word n
  | _, .end, _ => ()
  | _, .pivot f c, (x,xs) => (x+f xs,observe c xs)

def reopen : {n : Nat} → Chart n → Word n → Word n
  | _, .end, _ => ()
  | _, .pivot f c, (q,qs) =>
      let xs := reopen c qs
      (q-f xs,xs)

theorem observe_reopen {n : Nat} (c : Chart n) (q : Word n) :
    observe c (reopen c q) = q := by
  induction c with
  | end => cases q; rfl
  | pivot f c ih =>
    rcases q with ⟨a,qs⟩
    change (a - f (reopen c qs) + f (reopen c qs),
      observe c (reopen c qs)) = (a,qs)
    rw [sub_add_cancel,ih]

theorem reopen_observe {n : Nat} (c : Chart n) (x : Word n) :
    reopen c (observe c x) = x := by
  induction c with
  | end => cases x; rfl
  | pivot f c ih =>
    rcases x with ⟨a,xs⟩
    change (a + f xs - f (reopen c (observe c xs)),
      reopen c (observe c xs)) = (a,xs)
    rw [ih]
    simp

theorem exact_demand {n : Nat} (c : Chart n) (P : Word n → Prop) :
    (∃ x, P (observe c x)) ↔ ∃ q, P q := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨observe c x,h⟩
  · rintro ⟨q,h⟩
    exact ⟨reopen c q,by rw [observe_reopen]; exact h⟩

theorem affine_cycle_fixed (a b x : ZMod 3) :
    a*x+b=x ↔ (1-a)*x=b := by
  constructor
  · intro h
    calc
      (1-a)*x = x-a*x := by ring
      _ = (a*x+b)-a*x := congrArg (fun z : ZMod 3 => z-a*x) h.symm
      _ = b := by ring
  · intro h
    calc
      a*x+b = a*x+(1-a)*x := by rw [h]
      _ = x := by ring

theorem signed_difference (t v : ZMod 3) :
    (t-v)-(t+v)=v := by
  fin_cases t <;> fin_cases v <;> decide

theorem hull_does_not_preserve_domain :
    (∃ x : ZMod 3, x=0) ∧ ¬ (∃ x : ZMod 3, x=0 ∧ x≠0) := by
  constructor
  · exact ⟨0,rfl⟩
  · rintro ⟨x,h,hn⟩
    exact hn h

#print axioms observe_reopen
#print axioms reopen_observe
#print axioms exact_demand
end PNPObservedAffine


namespace PNPObservedAffine
theorem edge_signed_iff (x y : ZMod 3) :
    (∃ s : ZMod 3, s ≠ 0 ∧ x-y=s) ↔ x≠y := by
  constructor
  · rintro ⟨s,hs,h⟩ he
    apply hs
    rw [← h,he,sub_self]
  · intro h
    exact ⟨x-y,sub_ne_zero.mpr h,rfl⟩

theorem graph_colour_iff_signed {V : Type*} (E : V → V → Prop) :
    (∃ c : V → ZMod 3, ∀ u v, E u v → c u ≠ c v) ↔
    ∃ a b : V → ZMod 3,
      (∀ v, a v ≠ 0 ∧ b v ≠ 0) ∧
      (∀ u v, E u v → ∃ s : ZMod 3, s ≠ 0 ∧
        (a u+b u)-(a v+b v)=s) := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    have sections : ∀ v, ∃ a b : ZMod 3,
        a ≠ 0 ∧ b ≠ 0 ∧ a+b=c v :=
      fun v => PNPProjectiveColumnWitness.pair_section (c v)
    choose a b h using sections
    refine ⟨a,b,fun v => ⟨(h v).1,(h v).2.1⟩,?_⟩
    intro u v he
    apply (edge_signed_iff _ _).2
    rw [(h u).2.2,(h v).2.2]
    exact hc u v he
  · rintro ⟨a,b,_,h⟩
    exact ⟨fun v => a v+b v,fun u v he => (edge_signed_iff _ _).1 (h u v he)⟩
#print axioms graph_colour_iff_signed
end PNPObservedAffine


/-! §110. Exact two-terminal colour orbits and constructive relabelling. -/
namespace PNPColourBoundaryOrbit

abbrev C := ZMod 3

theorem affine_injective (a b : C) (ha : a ≠ 0) :
    Function.Injective (fun x : C => a*x+b) := by
  intro x y h
  have e : a*x=a*y := add_right_cancel h
  exact mul_left_cancel₀ ha e

theorem affine_preserves_edges {V : Type*} (E : V → V → Prop)
    (c : V → C) (h : ∀ u v, E u v → c u ≠ c v)
    (a b : C) (ha : a ≠ 0) :
    ∀ u v, E u v → a*c u+b ≠ a*c v+b := by
  intro u v he eq
  exact h u v he (affine_injective a b ha eq)

theorem classify (R : C → C → Prop)
    (inv : ∀ a b u v : C, a ≠ 0 →
      (R (a*u+b) (a*v+b) ↔ R u v))
    (x y : C) :
    R x y ↔ (x=y ∧ R 0 0) ∨ (x≠y ∧ R 0 1) := by
  by_cases h : x=y
  · subst y
    have e := inv 1 x 0 0 (by decide)
    simpa using e
  · have nz : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have e := inv (y-x) x 0 1 nz
    have hx : (y-x)*0+x=x := by ring
    have hy : (y-x)*1+x=y := by ring
    rw [hx,hy] at e
    simpa [h] using e

-- Independent interiors glue by conjunction on the actual shared
-- boundary, not by separate existence of local colourings.
theorem join {A B D : Type*} (R : D → A → Prop) (S : D → B → Prop) (d : D) :
    (∃ a b, R d a ∧ S d b) ↔ (∃ a, R d a) ∧ (∃ b, S d b) := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a,b,ha,hb⟩

-- The local diamond reduction uses the actual three-colour palette.
theorem diamond (u v a b : C)
    (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) : u=v := by
  fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;>
    simp_all

#print axioms classify
#print axioms diamond
end PNPColourBoundaryOrbit


/-! §111. Five simultaneous palette-permutation classes and exact
existential composition of the actual shared boundary. -/
namespace PNPPantsColourOrbit
abbrev C := ZMod 3

def patternOf (x y z : C) : C × C × C :=
  if x=y then (0,0,if y=z then 0 else 1)
  else (0,1,if x=z then 0 else if y=z then 1 else 2)

theorem normalize (x y z : C) :
    ∃ a b : C, a ≠ 0 ∧
      a*(patternOf x y z).1+b=x ∧
      a*(patternOf x y z).2.1+b=y ∧
      a*(patternOf x y z).2.2+b=z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem classify (R : C → C → C → Prop)
    (inv : ∀ a b u v w : C, a ≠ 0 →
      (R (a*u+b) (a*v+b) (a*w+b) ↔ R u v w))
    (x y z : C) :
    R x y z ↔ R (patternOf x y z).1
      (patternOf x y z).2.1 (patternOf x y z).2.2 := by
  obtain ⟨a,b,ha,hx,hy,hz⟩ := normalize x y z
  have e := inv a b (patternOf x y z).1
    (patternOf x y z).2.1 (patternOf x y z).2.2 ha
  rw [hx,hy,hz] at e
  exact e

theorem star_exact (a b c : C) :
    (∃ t : C, t ≠ a ∧ t ≠ b ∧ t ≠ c) ↔
      a=b ∨ a=c ∨ b=c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem star_pair_projection (a b : C) :
    ∃ c t : C, t ≠ a ∧ t ≠ b ∧ t ≠ c := by
  fin_cases a <;> fin_cases b <;> decide

theorem star_rainbow_missing :
    ¬ ∃ t : C, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 := by decide

theorem two_leg_join {A B U V : Type*}
    (R : A → U → V → Prop) (S : U → V → B → Prop)
    (a : A) (b : B) :
    (∃ u v, R a u v ∧ S u v b) ↔
      ∃ p : U × V, R a p.1 p.2 ∧ S p.1 p.2 b := by
  constructor
  · rintro ⟨u,v,h,k⟩
    exact ⟨(u,v),h,k⟩
  · rintro ⟨⟨u,v⟩,h,k⟩
    exact ⟨u,v,h,k⟩

#print axioms classify
#print axioms star_exact
#print axioms two_leg_join
end PNPPantsColourOrbit


/-! §112. Exact hard-language gadgets and safe palette anchoring.
No universal polynomial acquisition follows from palette invariance. -/
namespace PNPPaletteLanguage
abbrev C := ZMod 3

theorem first_pair_neq (R : C → C → C → Prop)
    (inv : ∀ a b u v w : C, a ≠ 0 →
      (R (a*u+b) (a*v+b) (a*w+b) ↔ R u v w))
    (hc : ¬ R 0 0 0) (hp : R 0 0 1) (x y : C) :
    R x x y ↔ x ≠ y := by
  have h := PNPPantsColourOrbit.classify R inv x x y
  by_cases e : x=y
  · subst y
    simp [PNPPantsColourOrbit.patternOf, hc] at h
    simp [h]
  · simpa [PNPPantsColourOrbit.patternOf, e, hp] using h

theorem outer_pair_neq (R : C → C → C → Prop)
    (inv : ∀ a b u v w : C, a ≠ 0 →
      (R (a*u+b) (a*v+b) (a*w+b) ↔ R u v w))
    (hc : ¬ R 0 0 0) (hp : R 0 1 0) (x y : C) :
    R x y x ↔ x ≠ y := by
  have h := PNPPantsColourOrbit.classify R inv x y x
  by_cases e : x=y
  · subst y
    simp [PNPPantsColourOrbit.patternOf, hc] at h
    simp [h]
  · simpa [PNPPantsColourOrbit.patternOf, e, hp] using h

theorem last_pair_neq (R : C → C → C → Prop)
    (inv : ∀ a b u v w : C, a ≠ 0 →
      (R (a*u+b) (a*v+b) (a*w+b) ↔ R u v w))
    (hc : ¬ R 0 0 0) (hp : R 0 1 1) (x y : C) :
    R x y y ↔ x ≠ y := by
  have h := PNPPantsColourOrbit.classify R inv x y y
  by_cases e : x=y
  · subst y
    simp [PNPPantsColourOrbit.patternOf, hc] at h
    simp [h]
  · simpa [PNPPantsColourOrbit.patternOf, e, hp] using h

theorem rainbow_projection (x y : C) :
    (∃ z : C, x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ x ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

-- Pin one colour ONLY when the entire component admits simultaneous
-- translation. This is a constructive normalization, not an assumption
-- that arbitrary additional pins are harmless.
theorem anchor_normalization {V : Type*} (P : (V → C) → Prop)
    (inv : ∀ f : V → C, ∀ t : C, P f → P (fun v => f v+t))
    (root : V) :
    (∃ f, P f) ↔ ∃ f, P f ∧ f root=0 := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun v => f v + -(f root), inv f (-(f root)) h, by simp⟩
  · rintro ⟨f,h,_⟩
    exact ⟨f,h⟩

-- The exactly-one source representation (not a relaxed fractional box).
def OneHot (a b c : Bool) : Prop :=
  (a=true ∨ b=true ∨ c=true) ∧
  ¬(a=true ∧ b=true) ∧ ¬(a=true ∧ c=true) ∧ ¬(b=true ∧ c=true)

def encode (x : C) : Bool × Bool × Bool :=
  (decide (x=0), decide (x=1), decide (x=2))

theorem onehot_exact (a b c : Bool) :
    OneHot a b c ↔ ∃ x : C, encode x=(a,b,c) := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms first_pair_neq
#print axioms anchor_normalization
#print axioms onehot_exact
end PNPPaletteLanguage


namespace PNPPaletteLanguage

-- Arbitrary coordinate arity: choose a witness of a nonconstant relation.
-- These are pointwise variable-identification maps, not projection relaxations.
def twoChart {I : Type*} (p : I → C) (x y : C) : I → C :=
  fun i => if p i=0 then x else y

def threeChart {I : Type*} (p : I → C) (x y z : C) : I → C :=
  fun i => if p i=0 then x else if p i=1 then y else z

theorem binary_identification {I : Type*} (R : (I → C) → Prop)
    (inv : ∀ f : I → C, ∀ a b : C, a≠0 → R f → R (fun i => a*f i+b))
    (nc : ∀ x : C, ¬ R (fun _ => x))
    (p : I → C) (hp : R p) (range : ∀ i, p i=0 ∨ p i=1)
    (x y : C) : R (twoChart p x y) ↔ x≠y := by
  constructor
  · intro h e
    subst y
    apply nc x
    simpa [twoChart] using h
  · intro h
    have nz : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have eq : (fun i => (y-x)*p i+x) = twoChart p x y := by
      funext i
      rcases range i with hi | hi
      · simp [twoChart,hi]
      · simp [twoChart,hi]
    rw [← eq]
    exact inv p (y-x) x nz hp

theorem third_colour (x y : C) : ∃ z : C, z≠x ∧ z≠y := by
  fin_cases x <;> fin_cases y <;> decide

theorem ternary_identification {I : Type*} (R : (I → C) → Prop)
    (inv : ∀ f : I → C, ∀ a b : C, a≠0 → R f → R (fun i => a*f i+b))
    (surj : ∀ f, R f → Function.Surjective f)
    (p : I → C) (hp : R p) (x y : C) :
    (∃ z, R (threeChart p x y z)) ↔ x≠y := by
  constructor
  · rintro ⟨z,h⟩ e
    subst y
    obtain ⟨t,htx,htz⟩ := third_colour x z
    obtain ⟨i,hi⟩ := surj _ h t
    by_cases h0 : p i=0
    · exact htx (by simpa [threeChart,h0] using hi.symm)
    · by_cases h1 : p i=1
      · exact htx (by simpa [threeChart,h0,h1] using hi.symm)
      · exact htz (by simpa [threeChart,h0,h1] using hi.symm)
  · intro h
    have nz : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    let z : C := (y-x)*2+x
    have eq : (fun i => (y-x)*p i+x) = threeChart p x y z := by
      funext i
      have hcases : p i=0 ∨ p i=1 ∨ p i=2 := by
        have all : ∀ t : C, t=0 ∨ t=1 ∨ t=2 := by decide
        exact all (p i)
      rcases hcases with h0 | h1 | h2
      · simp [threeChart,h0]
      · simp [threeChart,h1]
      · simp [threeChart,h2,z]
    exact ⟨z,by rw [← eq]; exact inv p (y-x) x nz hp⟩

theorem shift_missing (t m : C) (h : t≠m) :
    t+(2-m)=0 ∨ t+(2-m)=1 := by
  fin_cases t <;> fin_cases m <;> simp_all

-- Full fixed-language obstruction, for arbitrary arity and nonempty
-- relation, with no graph-specific assumption.
theorem hard_language {I : Type*} (R : (I → C) → Prop)
    (inv : ∀ f : I → C, ∀ a b : C, a≠0 → R f → R (fun i => a*f i+b))
    (nc : ∀ x : C, ¬ R (fun _ => x))
    (nonempty : ∃ p, R p) :
    (∃ p : I → C, ∀ x y, R (twoChart p x y) ↔ x≠y) ∨
    (∃ p : I → C, ∀ x y, (∃ z, R (threeChart p x y z)) ↔ x≠y) := by
  classical
  by_cases h : ∃ p, R p ∧ ¬ Function.Surjective p
  · obtain ⟨p,hp,hn⟩ := h
    obtain ⟨m,hm⟩ := not_forall.mp hn
    let q : I → C := fun i => p i+(2-m)
    have hq : R q := by
      have z := inv p 1 (2-m) (by decide) hp
      simpa [q] using z
    have qr : ∀ i, q i=0 ∨ q i=1 := by
      intro i
      exact shift_missing (p i) m (fun e => hm ⟨i,e⟩)
    exact Or.inl ⟨q,binary_identification R inv nc q hq qr⟩
  · obtain ⟨p,hp⟩ := nonempty
    have all : ∀ f, R f → Function.Surjective f := by
      intro f hf
      by_contra hn
      exact h ⟨f,hf,hn⟩
    exact Or.inr ⟨p,ternary_identification R inv all p hp⟩

#print axioms binary_identification
#print axioms ternary_identification
#print axioms hard_language
end PNPPaletteLanguage


/-! Simultaneous quadratic fibres on the native characteristic-three field.
A common isotropic fibre must be checked for every source equation.
No universal small-codimension assertion is used. -/
namespace PNPSimultaneousQuadratic
abbrev C := ZMod 3
variable {V : Type*} [AddCommGroup V] [Module C V]

def evalQ (B : V →ₗ[C] V →ₗ[C] C) (l : V →ₗ[C] C) (c : C) (x : V) : C :=
  B x x + l x + c

def fibreLinear (B : V →ₗ[C] V →ₗ[C] C) (l : V →ₗ[C] C) (x : V) (u : V) : C :=
  B x u + B u x + l u

theorem expand (B : V →ₗ[C] V →ₗ[C] C) (l : V →ₗ[C] C) (c : C) (x u : V) :
    evalQ B l c (x+u) = evalQ B l c x + fibreLinear B l x u + B u u := by
  simp only [evalQ, fibreLinear, map_add, LinearMap.add_apply]
  ring

theorem fibre_add (B : V →ₗ[C] V →ₗ[C] C) (l : V →ₗ[C] C) (x u v : V) :
    fibreLinear B l x (u+v) = fibreLinear B l x u + fibreLinear B l x v := by
  simp only [fibreLinear, map_add, LinearMap.add_apply]
  ring

theorem fibre_smul (B : V →ₗ[C] V →ₗ[C] C) (l : V →ₗ[C] C) (x u : V) (a : C) :
    fibreLinear B l x (a • u) = a * fibreLinear B l x u := by
  simp only [fibreLinear, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem simultaneous_fibre {I : Type*} (B : I → V →ₗ[C] V →ₗ[C] C)
    (l : I → V →ₗ[C] C) (c : I → C) (K : Submodule C V)
    (iso : ∀ i u, u ∈ K → B i u u = 0) (x : V) :
    (∃ u ∈ K, ∀ i, evalQ (B i) (l i) (c i) (x+u)=0) ↔
      ∃ u ∈ K, ∀ i, fibreLinear (B i) (l i) x u = -evalQ (B i) (l i) (c i) x := by
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,fun i => ?_⟩
    have e := h i
    rw [expand,iso i u hu,add_zero] at e
    calc
      fibreLinear (B i) (l i) x u =
        (evalQ (B i) (l i) (c i) x + fibreLinear (B i) (l i) x u) -
          evalQ (B i) (l i) (c i) x := by ring
      _ = -evalQ (B i) (l i) (c i) x := by rw [e,zero_sub]
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,fun i => ?_⟩
    rw [expand,iso i u hu,h i]
    simp

-- Square completion is the original signed-source exit, not a
-- replacement of the nonzero restriction by its linear span.
theorem complete_square (a b c x : C) (ha : a ≠ 0) :
    a*x^2+b*x+c = a*(x+2*a*b)^2+c-a*(2*a*b)^2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all <;> decide

theorem square_zero (x : C) : x^2=0 ↔ x=0 := by
  fin_cases x <;> decide

theorem square_active (x : C) : x^2=1 ↔ x≠0 := by
  fin_cases x <;> decide

theorem square_no_two (x : C) : x^2≠2 := by
  fin_cases x <;> decide

theorem sign_pair_anchor (x t : C) (ht : t≠0) :
    ∃ u v : C, u≠0 ∧ v≠0 ∧ t*(u+v)=x := by
  fin_cases t <;> fin_cases x <;> simp_all <;> decide

-- For graph incidence squares every common homogeneous zero direction
-- must be constant on each edge. Connectivity then transports equality.
theorem edge_common_zero (x y : C) : (x-y)^2=0 ↔ x=y := by
  rw [square_zero,sub_eq_zero]

theorem edge_original_active (x y : C) : (x-y)^2=1 ↔ x≠y := by
  rw [square_active,sub_ne_zero]

#print axioms simultaneous_fibre
#print axioms complete_square
#print axioms sign_pair_anchor
#print axioms edge_common_zero
end PNPSimultaneousQuadratic


/-! §114. Actual affine consequences of quadratic rows and mixed
signed restrictions. All equations are consumed at the same point. -/
namespace PNPMixedQuadratic
abbrev C := ZMod 3

theorem replace_row (f g a : C) :
    (f=0 ∧ g=0) ↔ (f=0 ∧ g-a*f=0) := by
  constructor
  · rintro ⟨hf,hg⟩
    simp [hf,hg]
  · rintro ⟨hf,hg⟩
    exact ⟨hf,by simpa [hf] using hg⟩

theorem row_combination_zero {I : Type*} (s : Finset I)
    (f coeff : I → C) (h : ∀ i ∈ s, f i=0) :
    ∑ i ∈ s, coeff i*f i = 0 := by
  exact Finset.sum_eq_zero (fun i hi => by simp [h i hi])

theorem hidden_affine (q l c : C) :
    (q+c=0 ∧ q+l+c=0) ↔ (q+c=0 ∧ l=0) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    calc
      l = (q+l+c)-(q+c) := by ring
      _ = 0 := by rw [h,k]; simp
  · rintro ⟨h,k⟩
    exact ⟨h,by simpa [k] using h⟩

theorem substituted_square (L : C → C) (h : C) (x : C) (d : C) :
    (L x+h)^2=d ↔
    (d=0 ∧ L x+h=0) ∨ (d=1 ∧ L x+h≠0) := by
  generalize L x+h = t
  fin_cases t <;> fin_cases d <;> decide

-- The exact restriction after an affine fibre is solved: the constant
-- part and each free-coordinate coefficient must be transported together.
variable {V W : Type*} [AddCommGroup V] [Module C V]
  [AddCommGroup W] [Module C W]

theorem square_pullback (L : V →ₗ[C] C) (N : W →ₗ[C] V)
    (x : V) (h d : C) (z : W) :
    (L (x+N z)+h)^2=d ↔ ((L.comp N) z+(L x+h))^2=d := by
  have e : L (x+N z)+h = (L.comp N) z+(L x+h) := by
    simp only [map_add,LinearMap.comp_apply]
    ring
  rw [e]

theorem independent_unary {I : Type*} (D : I → C → Prop)
    (h : ∀ i, ∃ x, D i x) : ∃ x : I → C, ∀ i, D i (x i) := by
  classical
  choose x hx using h
  exact ⟨x,hx⟩

#print axioms replace_row
#print axioms row_combination_zero
#print axioms hidden_affine
#print axioms square_pullback
end PNPMixedQuadratic


/-! §115. Relative sign Gram geometry over F3. This is a finite algebraic
analogue of relative phase transport, not a real/complex Hopf bundle theorem. -/
namespace PNPRelativeGram
open scoped BigOperators
abbrev C := ZMod 3

theorem triad (x y z : C) (hy : y^2=1) :
    (x*y)*(y*z)=x*z := by
  calc
    (x*y)*(y*z)=x*z*y^2 := by ring
    _=x*z := by rw [hy,mul_one]

theorem antipodal (x y : C) : (-x)*(-y)=x*y := by ring

theorem relative_reopen (x a : C) (ha : a^2=1) :
    a*(x*a)=x := by
  calc
    a*(x*a)=x*a^2 := by ring
    _=x := by rw [ha,mul_one]

theorem anchor_square (x a : C) (hx : x^2=1) (ha : a^2=1) :
    (x*a)^2=1 := by
  rw [mul_pow,hx,ha,mul_one]

variable {I J : Type*} [Fintype I]

def Signed (H : J → I → C) (x : I → C) : Prop :=
  (∀ i, x i ^ 2 = 1) ∧ (∀ r, ∑ i, H r i * x i = 0)

def DiagonalLift (H : J → I → C) (G : I → I → C) : Prop :=
  (∀ i, G i i = 1) ∧
  (∀ i j, G i j = G j i) ∧
  (∀ r j, ∑ i, H r i * G i j = 0)

theorem lift_original (H : J → I → C) (x : I → C)
    (hx : Signed H x) : DiagonalLift H (fun i j => x i*x j) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa [pow_two] using hx.1 i
  · intro i j
    exact mul_comm _ _
  · intro r j
    calc
      ∑ i, H r i * (x i*x j) = ∑ i, (H r i*x i)*x j := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i, H r i*x i)*x j := by rw [Finset.sum_mul]
      _ = 0 := by rw [hx.2 r,zero_mul]

-- Any actual full column suffices. No rank-one hypothesis on the whole lift.
theorem full_column (H : J → I → C) (G : I → I → C)
    (hG : DiagonalLift H G) (a : I) (active : ∀ i, G i a ≠ 0) :
    Signed H (fun i => G i a) := by
  exact ⟨fun i => (PNPSimultaneousQuadratic.square_active _).mpr (active i),
    fun r => hG.2.2 r a⟩

theorem anchored_rank_one (H : J → I → C) (G : I → I → C)
    (hG : DiagonalLift H G) (a : I)
    (h : ∀ i j, G i j = G i a * G j a) :
    Signed H (fun i => G i a) := by
  refine ⟨?_,fun r => hG.2.2 r a⟩
  intro i
  rw [pow_two,← h i i,hG.1 i]

-- Exact existential endpoint. Every original witness produces a matrix
-- satisfying the anchor identities; every such matrix reopens a witness.
theorem exact_relative (H : J → I → C) (a : I) :
    (∃ x, Signed H x) ↔
    ∃ G, DiagonalLift H G ∧ (∀ i j, G i j = G i a*G j a) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun i j => x i*x j,lift_original H x hx,?_⟩
    intro i j
    calc
      x i*x j = x i*x j * (x a)^2 := by rw [hx.1 a,mul_one]
      _ = (x i*x a)*(x j*x a) := by ring
  · rintro ⟨G,hG,h⟩
    exact ⟨fun i => G i a,anchored_rank_one H G hG a h⟩

-- In a kernel chart the actual form is b_i^T Y b_i. A completed
-- rank-one Y=z z^T gives exactly the original squared evaluation.
theorem kernel_square {K : Type*} [Fintype K] (b z : K → C) :
    (∑ i, ∑ j, b i * (z i*z j) * b j) = (∑ i, b i*z i)^2 := by
  calc
    (∑ i, ∑ j, b i * (z i*z j) * b j) =
        ∑ i, ∑ j, (b i*z i)*(b j*z j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i, (b i*z i)*(∑ j, b j*z j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = (∑ i, b i*z i)^2 := by rw [pow_two,Finset.sum_mul]

#print axioms exact_relative
#print axioms full_column
#print axioms kernel_square
end PNPRelativeGram
