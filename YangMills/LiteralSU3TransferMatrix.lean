import Mathlib

/-!
# Finite adjacent-slab Markov transfer algebra

This file proves the finite Markov part of the adjacent-slab route.
The kernel is abstractly typed so the theorem cannot silently replace the
literal SU(3) Wilson measure by a surrogate.  The remaining physical
instantiation is the normalized conditional kernel obtained by disintegrating
the finite literal Wilson Gibbs measure between adjacent time slices.
-/

namespace RequestProject.YangMills

variable {Slice : Type*} [Fintype Slice] [DecidableEq Slice]

structure FiniteAdjacentSlabMarkovKernel where
  kernel : Slice → Slice → ℝ
  marginal : Slice → ℝ
  kernel_nonnegative : ∀ x y, 0 ≤ kernel x y
  marginal_nonnegative : ∀ x, 0 ≤ marginal x
  marginal_normalized : ∑ x, marginal x = 1
  row_normalized : ∀ x, ∑ y, kernel x y = 1
  stationary :
    ∀ y, ∑ x, marginal x * kernel x y = marginal y
  jensen :
    ∀ (f : Slice → ℝ) (x : Slice),
      (∑ y, kernel x y * f y) ^ 2
        ≤ ∑ y, kernel x y * (f y) ^ 2

namespace FiniteAdjacentSlabMarkovKernel

variable (K : FiniteAdjacentSlabMarkovKernel (Slice := Slice))

def transfer (f : Slice → ℝ) : Slice → ℝ :=
  fun x => ∑ y, K.kernel x y * f y

def l2Squared (f : Slice → ℝ) : ℝ :=
  ∑ x, K.marginal x * (f x) ^ 2

theorem transfer_nonnegative
    {f : Slice → ℝ}
    (hf : ∀ y, 0 ≤ f y) :
    ∀ x, 0 ≤ K.transfer f x := by
  intro x
  apply Finset.sum_nonneg
  intro y hy
  exact mul_nonneg (K.kernel_nonnegative x y) (hf y)

theorem transfer_one :
    K.transfer (fun _ => 1) = fun _ => 1 := by
  funext x
  simp [transfer, K.row_normalized x]

theorem transfer_l2Squared_le (f : Slice → ℝ) :
    K.l2Squared (K.transfer f) ≤ K.l2Squared f := by
  calc
    K.l2Squared (K.transfer f)
        ≤ ∑ x, K.marginal x *
            (∑ y, K.kernel x y * (f y) ^ 2) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left
            (K.jensen f x)
            (K.marginal_nonnegative x)
    _ = ∑ y, (f y) ^ 2 *
          (∑ x, K.marginal x * K.kernel x y) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y hy
          apply Finset.sum_congr rfl
          intro x hx
          ring
    _ = K.l2Squared f := by
          simp_rw [K.stationary]
          apply Finset.sum_congr rfl
          intro y hy
          ring

theorem transfer_l2_norm_le (f : Slice → ℝ)
    (hsource : 0 ≤ K.l2Squared f) :
    Real.sqrt (K.l2Squared (K.transfer f))
      ≤ Real.sqrt (K.l2Squared f) := by
  exact Real.sqrt_le_sqrt (K.transfer_l2Squared_le f)

theorem transfer_preserves_zero
    {f : Slice → ℝ}
    (hf : K.l2Squared f = 0) :
    K.l2Squared (K.transfer f) = 0 := by
  exact le_antisymm
    (by simpa [hf] using K.transfer_l2Squared_le f)
    (Finset.sum_nonneg fun x hx =>
      mul_nonneg (K.marginal_nonnegative x) (sq_nonneg _))

end FiniteAdjacentSlabMarkovKernel

end RequestProject.YangMills
