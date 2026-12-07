import Synthesis.MillenniumBSDJacobiOriginalAnalyticExact
import Synthesis.MillenniumBSDEtaToActualLTransfer
import Synthesis.MillenniumBSDCMLevel32ActualEtaInfiniteNonzeroExact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-!
# Actual infinite level-32 eta Mellin central nonvanishing

Use the existing literal q-product, Fricke inversion and strong FE pair.
Realness of the infinite q-product is a theorem via the closed real
embedding and map_tprod (not a premise on each eta factor). Strict
positivity follows from the genuine eta nonvanishing theorem and two
real squares; no positive lower bound for a finite truncation is used.
The original Mellin integral at s=1 is strictly positive.

Attribution: classical Dedekind eta / Mellin transform, Mathlib's
DedekindEta and AbstractFuncEq; DASHI same-object selected source weld.
The remaining genuine elliptic-curve identification is exactly
EtaEllipticAllCoefficientAgreement (existing Jacobi/Sturm routes).
This does not supply that theorem, analytic rank equality for arbitrary
elliptic curves, Rubin's Sha theorem or a native kernel receipt.
-/

namespace Synthesis.Millennium.BSD

open Complex Set MeasureTheory Filter

noncomputable def cmEta32RealQProduct (q : ℝ) : ℝ :=
  q * (∏' n : ℕ, (1 - q ^ (4 * (n + 1)))) ^ 2 *
    (∏' n : ℕ, (1 - q ^ (8 * (n + 1)))) ^ 2

theorem cmEta32RealEulerProduct_cast (q : ℝ) (m : ℕ) :
    ((∏' n : ℕ, (1 - q ^ (m * (n + 1))) : ℝ) : ℂ) =
      ∏' n : ℕ, (1 - (q : ℂ) ^ (m * (n + 1))) := by
  have h := Function.LeftInverse.map_tprod
    (fun n : ℕ => (1 - q ^ (m * (n + 1)) : ℝ))
    (g := Complex.ofRealHom) Complex.continuous_ofReal
    Complex.continuous_re (fun x => Complex.ofReal_re x)
  change ((∏' n : ℕ, (1 - q ^ (m * (n + 1))) : ℝ) : ℂ) =
    ∏' n : ℕ, ((1 - q ^ (m * (n + 1)) : ℝ) : ℂ) at h
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using h

theorem cmEta32RealQProduct_cast (q : ℝ) :
    (cmEta32RealQProduct q : ℂ) = cmEta32QProduct (q : ℂ) := by
  simp only [cmEta32RealQProduct, cmEta32QProduct,
    Complex.ofReal_mul, Complex.ofReal_pow, cmEta32RealEulerProduct_cast]

theorem cmEta32Kernel_eq_realProduct (t : ℝ) :
    cmEta32Kernel t =
      (cmEta32RealQProduct (Real.exp (-cmEta32DecayRate * t)) : ℂ) := by
  unfold cmEta32Kernel
  rw [cmEta32_eq_qProduct, qParam_eta32Kernel, cmEta32RealQProduct_cast]

theorem cmEta32Kernel_ne_zero_of_pos {t : ℝ} (ht : 0 < t) :
    cmEta32Kernel t ≠ 0 := by
  exact cmLevel32EtaAnalyticExpression_ne_zero
    (cmEta32Kernel_arg_mem_upperHalfPlane ht)

theorem cmEta32Kernel_real_pos {t : ℝ} (ht : 0 < t) :
    0 < (cmEta32Kernel t).re := by
  let q := Real.exp (-cmEta32DecayRate * t)
  have hq : 0 < q := Real.exp_pos _
  have hn : cmEta32RealQProduct q ≠ 0 := by
    intro hz
    apply cmEta32Kernel_ne_zero_of_pos ht
    rw [cmEta32Kernel_eq_realProduct]
    change ((cmEta32RealQProduct q : ℝ) : ℂ) = 0
    rw [hz, Complex.ofReal_zero]
  have hp : 0 ≤ cmEta32RealQProduct q := by
    unfold cmEta32RealQProduct
    exact mul_nonneg (mul_nonneg hq.le (sq_nonneg _)) (sq_nonneg _)
  rw [cmEta32Kernel_eq_realProduct, Complex.ofReal_re]
  exact lt_of_le_of_ne hp hn.symm

theorem cmEta32Kernel_im_zero (t : ℝ) : (cmEta32Kernel t).im = 0 := by
  rw [cmEta32Kernel_eq_realProduct, Complex.ofReal_im]

/-- The actual central Mellin integral converges, from the existing
strong FE pair, not an independent supplied integrability premise. -/
theorem cmEta32Kernel_integrableOn_pos :
    IntegrableOn cmEta32Kernel (Ioi (0 : ℝ)) := by
  have h := (cmEta32FEPair_isStrong.hasMellin (1 : ℂ)).1
  simpa [MellinConvergent, cmEta32FEPair_isStrong, cmEta32FEPair]
    using h

theorem cmCompletedEllipticLContinuation_central_re_pos :
    0 < (cmCompletedEllipticLContinuation 1).re := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hInt : Integrable cmEta32Kernel μ := cmEta32Kernel_integrableOn_pos
  have hRe : Integrable (fun t : ℝ => (cmEta32Kernel t).re) μ :=
    Complex.reCLM.integrable_comp hInt
  have hNonneg : 0 ≤ᵐ[μ] (fun t : ℝ => (cmEta32Kernel t).re) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (cmEta32Kernel_real_pos ht).le
  have hSubset : Ioi (0 : ℝ) ⊆
      Function.support (fun t : ℝ => (cmEta32Kernel t).re) := by
    intro t ht
    exact (cmEta32Kernel_real_pos ht).ne'
  have hVol : 0 < μ (Ioi (0 : ℝ)) := by
    simp [μ, Measure.restrict_apply, measurableSet_Ioi]
  have hPos := (integral_pos_iff_support_of_nonneg_ae hNonneg hRe).2
    (lt_of_lt_of_le hVol (measure_mono hSubset))
  unfold cmCompletedEllipticLContinuation
  rw [cmEta32CompletedMellin_eq_mellin, mellin]
  simp only [sub_self, Complex.cpow_zero, one_smul]
  have hComm := Complex.reCLM.integral_comp_comm hInt
  change (∫ t, (cmEta32Kernel t).re ∂μ) =
    (∫ t, cmEta32Kernel t ∂μ).re at hComm
  rw [← hComm]
  exact hPos

theorem cmCompletedEllipticLContinuation_central_ne_zero :
    cmCompletedEllipticLContinuation 1 ≠ 0 := by
  intro hz
  have h := cmCompletedEllipticLContinuation_central_re_pos
  rw [hz, Complex.zero_re] at h
  exact (lt_irrefl (0 : ℝ)) h

/-- This packages the same-function test, entire extension and actual
central nonvanishing; only coefficient identity remains an explicit
argument. No synthetic value at s=1. -/
theorem cmActualCompletedL_nonvanishingContinuation
    (hcoeff : EtaEllipticAllCoefficientAgreement) :
    (∀ s : ℂ, (5 : ℝ) / 2 < s.re →
      cmCompletedEllipticLContinuation s = cmCompletedEllipticLInitial s) ∧
    Differentiable ℂ cmCompletedEllipticLContinuation ∧
    cmCompletedEllipticLContinuation 1 ≠ 0 := by
  exact ⟨fun s hs =>
    cmCompletedEllipticLContinuation_agrees_initial_of_coefficientAgreement hcoeff hs,
    cmCompletedEllipticLContinuation_entire,
    cmCompletedEllipticLContinuation_central_ne_zero⟩

#print axioms cmEta32RealEulerProduct_cast
#print axioms cmEta32Kernel_real_pos
#print axioms cmEta32Kernel_integrableOn_pos
#print axioms cmCompletedEllipticLContinuation_central_re_pos
#print axioms cmActualCompletedL_nonvanishingContinuation

/-- All coefficients of the original selected curve, including zero. -/
theorem etaEllipticAllAgreement_pinnedJacobi :
    EtaEllipticAllCoefficientAgreement :=
  etaElliptic_allCoefficientAgreement_of_jacobi
    cmJacobiOddProductIdentity_paid cmJacobiEvenProductIdentity_paid
    jacobiRepresentationMatchesElliptic_paid

/-- Same original completed elliptic L-expression, on its actual initial
half-plane, with no extra coefficient-identity argument. -/
theorem cmActualCompletedL_agreesInitial_pinnedJacobi
    (s : ℂ) (hs : (5 : ℝ) / 2 < s.re) :
    cmCompletedEllipticLContinuation s = cmCompletedEllipticLInitial s :=
  cmCompletedEllipticLContinuation_agrees_initial_of_coefficientAgreement
    etaEllipticAllAgreement_pinnedJacobi hs

/-- Entire, FE-compatible continuation of the selected actual elliptic
L-expression, with nonzero central value. This is selected-curve only;
no universal rank equality or Sha claim. -/
theorem cmActualCompletedL_pinnedJacobi_nonvanishingContinuation :
    (∀ s : ℂ, (5 : ℝ) / 2 < s.re →
      cmCompletedEllipticLContinuation s = cmCompletedEllipticLInitial s) ∧
    Differentiable ℂ cmCompletedEllipticLContinuation ∧
    (∀ s : ℂ, cmCompletedEllipticLContinuation (2-s) =
      cmCompletedEllipticLContinuation s) ∧
    cmCompletedEllipticLContinuation 1 ≠ 0 :=
  ⟨cmActualCompletedL_agreesInitial_pinnedJacobi,
    cmCompletedEllipticLContinuation_entire,
    cmCompletedEllipticLContinuation_functional_equation,
    cmCompletedEllipticLContinuation_central_ne_zero⟩

#print axioms etaEllipticAllAgreement_pinnedJacobi
#print axioms cmActualCompletedL_pinnedJacobi_nonvanishingContinuation

end Synthesis.Millennium.BSD
