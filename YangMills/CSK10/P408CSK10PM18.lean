import Mathlib

/-! P.408 PM18 compensated regularized crossing.

Source calibration: Wilson, *Confinement of Quarks*, Phys. Rev. D 10
(1974), DOI 10.1103/PhysRevD.10.2445.  The identities below are a DASHI
formal reconstruction of the scalar part of the PM18/PM14 calculation; they
do not assert the missing cutoff-uniform signed physical estimate.

The point of this surface is to keep the moving regularizer epsilon in the
same quotient as the two marked energies.  With

  E' = -cE/(4s) + h E,   M' = -cM/(4s) + h M,
  epsilon' = h epsilon,

the h-contact cancels exactly and the remaining numerator is the signed
combination cE - R cM, where R=(E+epsilon)/(M+epsilon).
-/
namespace DASHI.YM.P408

theorem regularizedLogRatioDerivative
    (E M epsilon EDot MDot : ℝ)
    (hE : E + epsilon ≠ 0)
    (hM : M + epsilon ≠ 0) :
    (EDot * (M + epsilon) - (E + epsilon) * MDot)
        / ((E + epsilon) * (M + epsilon))
      = EDot / (E + epsilon) - MDot / (M + epsilon) := by
  field_simp [hE, hM]
  ring

theorem compensatedRegularizedLogRatio
    (s h E M epsilon cE cM : ℝ)
    (hs : s ≠ 0)
    (hE : E + epsilon ≠ 0)
    (hM : M + epsilon ≠ 0) :
    ((-cE / (4 * s) + h * E) + h * epsilon) / (E + epsilon)
      - ((-cM / (4 * s) + h * M) + h * epsilon) / (M + epsilon)
      = -(cE - ((E + epsilon) / (M + epsilon)) * cM)
          / (4 * s * (E + epsilon)) := by
  field_simp [hs, hE, hM]
  ring

theorem compensatedContactCancellation
    (s h E M epsilon cE cM : ℝ)
    (hs : s ≠ 0)
    (hE : E + epsilon ≠ 0)
    (hM : M + epsilon ≠ 0) :
    ((-cE / (4 * s) + h * E) + h * epsilon) / (E + epsilon)
      - ((-cM / (4 * s) + h * M) + h * epsilon) / (M + epsilon)
      + (cE - ((E + epsilon) / (M + epsilon)) * cM)
          / (4 * s * (E + epsilon)) = 0 := by
  rw [compensatedRegularizedLogRatio s h E M epsilon cE cM hs hE hM]
  ring

end DASHI.YM.P408
