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
