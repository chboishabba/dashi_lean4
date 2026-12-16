import Mathlib

/-! P.408 / CSK10: exact signed centering surface.

This file formalizes the algebra that is actually paid by CSK8--CSK10:
the centered seam score q is separated from the seam-independent mean, and
the signed Gram is expanded without taking absolute values.  It deliberately
does not assert the missing Wilson-uniform estimate relative to M + ε.

External calibration: Wilson, Phys. Rev. D 10 (1974), DOI
10.1103/PhysRevD.10.2445; Lüscher, Commun. Math. Phys. 85 (1982), DOI
10.1007/BF01614090.  The theorem below is a DASHI algebraic extension, not a
claim that either source proves the CSK10 physical bound.
-/
namespace DASHI.YM.P408

def pointwise (f g : ι → ℚ) : ι → ℚ := fun i => f i * g i

theorem signedGramCentering {ι : Type*}
    (E : (ι → ℚ) →ₗ[ℚ] ℚ)
    (m q F G : ι → ℚ) (mbar : ℚ)
    (hm : ∀ i, m i = mbar + q i)
    (hF : E F = 0)
    (hq : E q = 0) :
    E (fun i => 8 * m i * G i + 4 * m i * m i * F i) =
      8 * mbar * E G
      + 8 * E (fun i => q i * (G i - E G))
      + 8 * mbar * E (fun i => q i * F i)
      + 4 * E (fun i => (q i * q i - E (fun j => q j * q j)) * F i) := by
  have hmfun : m = fun i => mbar + q i := funext hm
  subst m
  have hpoint :
      (fun i => 8 * (mbar + q i) * G i +
          4 * (mbar + q i) * (mbar + q i) * F i) =
        (fun i => 8 * mbar * G i + 8 * q i * G i +
          4 * mbar * mbar * F i + 8 * mbar * q i * F i +
          4 * q i * q i * F i) := by
    funext i
    ring
  rw [hpoint]
  have hAdd (f g : ι → ℚ) :
      E (fun i => f i + g i) = E f + E g := by
    have hfun : (fun i => f i + g i) = f + g := by
      funext i
      rfl
    rw [hfun]
    exact E.map_add f g
  have hSmul (c : ℚ) (f : ι → ℚ) :
      E (fun i => c * f i) = c * E f := by
    have hfun : (fun i => c * f i) = c • f := by
      funext i
      rfl
    rw [hfun]
    simpa using E.map_smul c f
  rw [hAdd, hAdd, hAdd, hAdd]
  simp only [hSmul]
  have hqG : E (fun i => q i * (G i - E G)) =
      E (fun i => q i * G i) := by
    have hfun :
        (fun i => q i * (G i - E G)) =
          (fun i => q i * G i) - (E G) • q := by
      funext i
      simp [sub_eq_add_neg, mul_add, mul_comm, mul_left_comm, mul_assoc]
    rw [hfun, E.map_sub, E.map_smul, hq]
    simp
  have hq2F : E (fun i => (q i * q i - E (fun j => q j * q j)) * F i) =
      E (fun i => q i * q i * F i) := by
    have hfun :
        (fun i => (q i * q i - E (fun j => q j * q j)) * F i) =
          (fun i => q i * q i * F i) -
            (E (fun j => q j * q j)) • F := by
      funext i
      simp [sub_eq_add_neg, mul_add, mul_comm, mul_left_comm, mul_assoc]
    rw [hfun, E.map_sub, E.map_smul, hF]
    simp
  have h8QG : E (fun i => 8 * q i * G i) =
      8 * E (fun i => q i * G i) := by
    have hfun : (fun i => 8 * q i * G i) =
        (8 : ℚ) • (fun i => q i * G i) := by
      funext i
      simp [mul_assoc]
    rw [hfun]
    simpa using E.map_smul (8 : ℚ) (fun i => q i * G i)
  have h8MQF : E (fun i => 8 * mbar * q i * F i) =
      8 * mbar * E (fun i => q i * F i) := by
    have hfun : (fun i => 8 * mbar * q i * F i) =
        (8 * mbar : ℚ) • (fun i => q i * F i) := by
      funext i
      simp [mul_assoc]
    rw [hfun]
    simpa using E.map_smul (8 * mbar : ℚ) (fun i => q i * F i)
  have h4Q2F : E (fun i => 4 * q i * q i * F i) =
      4 * E (fun i => q i * q i * F i) := by
    have hfun : (fun i => 4 * q i * q i * F i) =
        (4 : ℚ) • (fun i => q i * q i * F i) := by
      funext i
      simp [mul_assoc]
    rw [hfun]
    simpa using E.map_smul (4 : ℚ) (fun i => q i * q i * F i)
  rw [h8QG, h8MQF, h4Q2F, hqG, hq2F]
  simp [hF]

/- The physical bridge remains a separate obligation.  It is explicit about
   the same object consumed by the bidi layer: the insertion kernel must be
   the original Wilson transfer, `D` is the literal marked normalization, the
   two moving/normalization residuals are paid on that `D`, and the signed
   forward floor is relative to the same `E`.  This is a DASHI contract, not
   an imported physical estimate. -/
structure CSK10PhysicalBridge (ι : Type*) where
  seamScore : ι → ℚ
  insertionScore : ι → ℚ
  scoreIsPhysicalInsertion : ∀ i, seamScore i = insertionScore i
  D : ι → ℚ
  E : ι → ℚ
  delta : ι → ℚ
  effectiveCost : ι → ℚ
  gNormSq : ι → ℚ
  markedNormalization : ι → ℚ
  movingMarkResidual : ι → ℚ
  normalizationResidual : ι → ℚ
  DIsLiteralMarkedNormalization : ∀ i, D i = markedNormalization i
  residualsNonnegative : ∀ i,
    0 ≤ movingMarkResidual i ∧ 0 ≤ normalizationResidual i
  residualBudget : ∀ i,
    movingMarkResidual i + normalizationResidual i ≤ delta i / 8
  relativeCostBound : ∀ i, delta i * D i ≤ effectiveCost i
  costToDual : ∀ i, effectiveCost i ≤ gNormSq i
  dualToPhysical : ∀ i, gNormSq i ≤ E i

theorem CSK10PhysicalBridge.relativeSignedBound
    (w : CSK10PhysicalBridge ι) (i : ι) :
    w.delta i * w.D i ≤ w.E i := by
  exact le_trans (w.relativeCostBound i)
    (le_trans (w.costToDual i) (w.dualToPhysical i))

end DASHI.YM.P408
