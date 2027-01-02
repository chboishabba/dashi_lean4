import Mathlib
import YangMills.LiteralSU3TransferMatrix

namespace RequestProject.YangMills

open FiniteAdjacentSlabMarkovKernel

def twoStateKernel : FiniteAdjacentSlabMarkovKernel (Slice := Fin 2) where
  kernel := fun x y => if x = y then 1 else 0
  marginal := fun _ => 1 / 2
  kernel_nonnegative := by
    intro x y
    split_ifs <;> norm_num
  marginal_nonnegative := by
    intro x
    norm_num
  marginal_normalized := by
    norm_num [Fin.sum_univ_succ]
  row_normalized := by
    intro x
    fin_cases x <;> norm_num [Fin.sum_univ_succ]
  stationary := by
    intro y
    fin_cases y <;> norm_num [Fin.sum_univ_succ]
  jensen := by
    intro f x
    fin_cases x <;> simp [Fin.sum_univ_succ]

example (f : Fin 2 → ℝ) :
    twoStateKernel.l2Squared (twoStateKernel.transfer f)
      ≤ twoStateKernel.l2Squared f :=
  twoStateKernel.transfer_l2Squared_le f

example (f : Fin 2 → ℝ)
    (h : twoStateKernel.l2Squared f = 0) :
    twoStateKernel.l2Squared (twoStateKernel.transfer f) = 0 :=
  twoStateKernel.transfer_preserves_zero h

#print axioms twoStateKernel.transfer_l2Squared_le
#print axioms twoStateKernel.transfer_preserves_zero

end RequestProject.YangMills
