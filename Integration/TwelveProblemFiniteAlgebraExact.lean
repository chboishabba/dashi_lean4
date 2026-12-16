import Mathlib

/-!
# Twelve SOTA problem weld: actual finite algebra consumers

Agda golden PR chboishabba/dashi_agda#1568; native rational finite
contraction and original noisy observation/core fibre consumers.
Original prior-art references:
* Strassen, Gaussian elimination is not optimal (1969),
  doi:10.1007/BF02165411.
* Classical LP weak duality and Farkas' lemma, not a general algorithm.
* Classical linear code parity-check identity; Regev (STOC 2005),
  doi:10.1145/1060590.1060603, for the separate LWE relation.
* DASHI prior NS exact affine Farkas ansatz and native
  SSP369CylinderFactorContractionExact candidate owner (#1559).
  These finite proofs do not establish equivalence to either source's
  entire physical or resource model.

This file pays the signed-row extension left open in the first Agda
cut and a literal seven-product 2x2 matrix block, plus a binary linear
code instantiation. No new upstream headline theorem is assumed.
Source-written for the repository's Lean 4.28.0; replay pending.
-/

namespace TwelveProblemFiniteAlgebra
open scoped BigOperators

section Matrix
variable {R : Type*} [CommRing R]

@[ext] structure Square2 (R : Type*) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

def classical2 (a b : Square2 R) : Square2 R :=
  ⟨a.a11*b.a11 + a.a12*b.a21,
   a.a11*b.a12 + a.a12*b.a22,
   a.a21*b.a11 + a.a22*b.a21,
   a.a21*b.a12 + a.a22*b.a22⟩

/-- The seven explicitly named products are the original Strassen
    arithmetic construction. Additions, scheduling, recursive sizes,
    coefficient and bit costs are separate resource coordinates. -/
def strassen2 (a b : Square2 R) : Square2 R :=
  let p1 := (a.a11+a.a22)*(b.a11+b.a22)
  let p2 := (a.a21+a.a22)*b.a11
  let p3 := a.a11*(b.a12-b.a22)
  let p4 := a.a22*(b.a21-b.a11)
  let p5 := (a.a11+a.a12)*b.a22
  let p6 := (a.a21-a.a11)*(b.a11+b.a12)
  let p7 := (a.a12-a.a22)*(b.a21+b.a22)
  ⟨p1+p4-p5+p7, p3+p5, p2+p4, p1-p2+p3+p6⟩

theorem strassen2_exact (a b : Square2 R) :
    strassen2 a b = classical2 a b := by
  ext <;> simp only [strassen2, classical2] <;> ring

end Matrix

section LP

def dot {n : Nat} (a b : Fin n → ℚ) : ℚ :=
  ∑ i, a i * b i

def mv {m n : Nat} (A : Fin m → Fin n → ℚ) (x : Fin n → ℚ) :
    Fin m → ℚ :=
  fun i => dot (A i) x

def mtv {m n : Nat} (A : Fin m → Fin n → ℚ) (y : Fin m → ℚ) :
    Fin n → ℚ :=
  fun j => dot (fun i => A i j) y

/-- Finite pairing identity for the actual matrix and transpose.
    No sign assumption on entries or on primal variables. -/
theorem dual_pair {m n : Nat} (A : Fin m → Fin n → ℚ)
    (x : Fin n → ℚ) (y : Fin m → ℚ) :
    dot y (mv A x) = dot (mtv A y) x := by
  simp only [dot, mv, mtv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Maximize c*x with Ax<=b and free signed primal variables.
    Feasible dual: y>=0 and A^T y=c. The exact finite certificate works
    even if Ax and b have negative components. -/
theorem lp_weak_duality {m n : Nat} (A : Fin m → Fin n → ℚ)
    (b : Fin m → ℚ) (c x : Fin n → ℚ) (y : Fin m → ℚ)
    (hy : ∀ i, 0 ≤ y i) (hp : ∀ i, mv A x i ≤ b i)
    (hd : mtv A y = c) :
    dot c x ≤ dot y b := by
  rw [← hd, ← dual_pair A x y]
  unfold dot
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp i) (hy i))

/-- A tight primal/dual witness is an exact optimum certificate. -/
theorem lp_optimal_of_tight_dual {m n : Nat} (A : Fin m → Fin n → ℚ)
    (b : Fin m → ℚ) (c x : Fin n → ℚ) (y : Fin m → ℚ)
    (hy : ∀ i, 0 ≤ y i) (hp : ∀ i, mv A x i ≤ b i)
    (hd : mtv A y = c) (htight : dot c x = dot y b) :
    (∀ i, mv A x i ≤ b i) ∧
    ∀ z : Fin n → ℚ, (∀ i, mv A z i ≤ b i) → dot c z ≤ dot c x := by
  refine ⟨hp, ?_⟩
  intro z hz
  rw [htight]
  exact lp_weak_duality A b c z y hy hz hd

/-- A checked Farkas-shaped certificate refutes feasibility.
    No claim here that the certificate is always produced affordably. -/
theorem lp_infeasible_of_certificate {m n : Nat}
    (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (y : Fin m → ℚ)
    (hy : ∀ i, 0 ≤ y i) (hd : mtv A y = fun _ => 0)
    (hb : dot y b < 0) :
    ¬ ∃ x : Fin n → ℚ, ∀ i, mv A x i ≤ b i := by
  rintro ⟨x, hx⟩
  have h := lp_weak_duality A b (fun _ => 0) x y hy hx hd
  have hzero : dot (fun _ => 0) x = 0 := by simp [dot]
  rw [hzero] at h
  exact (not_lt_of_ge h) hb

/-- An actual unbounded ray certificate for the free-variable LP.
    Strict gain plus feasibility on every nonnegative ray parameter
    suffices; unlike a mere low/high value comparison this is quantified.
    The construction of such a ray remains a separate producer. -/
theorem lp_unbounded_of_ray {n : Nat}
    (feasible : (Fin n → ℚ) → Prop) (c x d : Fin n → ℚ)
    (hfeas : ∀ t : ℚ, 0 ≤ t → feasible (fun i => x i + t*d i))
    (hgain : 0 < dot c d) :
    ∀ B : ℚ, ∃ z, feasible z ∧ B < dot c z := by
  intro B
  let t : ℚ := max 0 ((B - dot c x + 1) / dot c d)
  have ht : 0 ≤ t := le_max_left _ _
  have hquot : (B - dot c x + 1) / dot c d ≤ t := le_max_right _ _
  have hmul : B - dot c x + 1 ≤ t * dot c d :=
    (div_le_iff₀ hgain).mp hquot
  have hp : dot c (fun i => x i + t*d i) =
      dot c x + t * dot c d := by
    simp only [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨_, hfeas t ht, ?_⟩
  rw [hp]
  linarith

end LP

section LinearCode

/-- Literal binary linear parity-check map on finite words. -/
def binarySyndrome {m n : Nat}
    (H : Fin m → Fin n → ZMod 2) (word : Fin n → ZMod 2) :
    Fin m → ZMod 2 :=
  fun i => ∑ j, H i j * word j

theorem binary_error_syndrome {m n : Nat}
    (H : Fin m → Fin n → ZMod 2) (codeword error : Fin n → ZMod 2)
    (valid : ∀ i, binarySyndrome H codeword i = 0) :
    binarySyndrome H (fun j => codeword j + error j) = binarySyndrome H error := by
  funext i
  have hi := valid i
  simp only [binarySyndrome] at hi ⊢
  simp only [mul_add, Finset.sum_add_distrib, hi, zero_add]

/-- The existing signal/error distinction in literal finite module
    arithmetic: this identity establishes neither recovery nor hardness. -/
theorem binary_observation_add {m n : Nat}
    (H : Fin m → Fin n → ZMod 2) (u v : Fin n → ZMod 2) :
    binarySyndrome H (fun j => u j + v j) =
      fun i => binarySyndrome H u i + binarySyndrome H v i := by
  funext i
  simp only [binarySyndrome, mul_add, Finset.sum_add_distrib]

end LinearCode
end TwelveProblemFiniteAlgebra
