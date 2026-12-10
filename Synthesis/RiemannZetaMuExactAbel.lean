import Synthesis.RiemannZetaFiniteAtomicCumulativeAbel
import Synthesis.RiemannRvMMuIntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact literal N-mu Abel identity

The atomic zero pairing and the theorem-bearing RvM density now have matching
integration-by-parts formulas.  Subtracting them before any absolute value gives
the exact centered discrepancy consumer.

Let

  D_A(x) = Ncount A x - integral_A^x mu.

Then for every C1 test phi on [A,B],

  [sum_{A<gamma<=B} m_rho phi(gamma)] - integral_A^B phi(x) mu(x) dx
    =
  phi(B) D_A(B) - integral_A^B phi'(x) D_A(x) dx.

This is the prize-facing order of operations: N-mu first, estimate second.
No smooth-main decomposition, missing-tail split, or quadrature occurs.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval Real

namespace Synthesis

open Zeta23

def zetaMuCumulativeDiscrepancy (A x : ℝ) : ℝ :=
  (Ncount A x : ℝ) - zetaMuPrimitive A x

def zetaWindowMinusMuPair
    (A B : ℝ) (phi : ℝ -> ℝ) : ℝ :=
  zetaWindowWeightedPair A B phi
    - ∫ x in A..B, phi x * Zeta23.mu x

theorem zetaMuCumulativeDiscrepancy_endpoint
    (A B : ℝ) :
    zetaMuCumulativeDiscrepancy A B
      =
    zetaMuWindowDiscrepancy A B := by
  unfold zetaMuCumulativeDiscrepancy
    zetaMuPrimitive zetaMuWindowDiscrepancy
  rfl

/--
Exact same-object Abel identity for the literal zero count centered by the
actual theorem-bearing RvM density mu.
-/


theorem zetaWindowMinusMuPair_eq_discrepancyAbel
    {A B : ℝ}
    {phi phi' : ℝ -> ℝ}
    (hAB : A <= B)
    (hderiv : ∀ x ∈ Set.Icc A B, HasDerivAt phi (phi' x) x)
    (hphiInt : IntervalIntegrable phi' volume A B) :
    zetaWindowMinusMuPair A B phi
      =
    phi B * zetaMuCumulativeDiscrepancy A B
      -
    ∫ x in A..B,
      phi' x * zetaMuCumulativeDiscrepancy A x := by
  have hzero :=
    zetaWindowWeightedPair_eq_endpoint_sub_tail
      (A := A) (B := B) hderiv hphiInt
  have htail :=
    zetaWindowWeightedTailIntegral_eq_cumulativeCountIntegral
      (A := A) (B := B) hAB hphiInt
  have hmu :=
    zetaMu_integrationByParts
      (A := A) (B := B) hderiv hphiInt
  have hNint :
      IntervalIntegrable
        (fun x => phi' x * (Ncount A x : ℝ))
        volume A B :=
    phi_mul_Ncount_intervalIntegrable hAB hphiInt
  have hMint :
      IntervalIntegrable
        (fun x => phi' x * zetaMuPrimitive A x)
        volume A B :=
    phi_mul_zetaMuPrimitive_intervalIntegrable hphiInt
  unfold zetaWindowMinusMuPair
  rw [hzero, htail, hmu]
  unfold zetaMuCumulativeDiscrepancy
  rw [← intervalIntegral.integral_sub hNint hMint]
  ring



-- Exact partition and test linearity on the original half-open atom
-- window. These support piecewise polynomial caps without any new
-- measure or a general Fubini assumption.
theorem zetaWindowWeightedPair_split
    {A B C : ℝ} (hAB : A≤B) (hBC : B≤C) (phi : ℝ→ℝ) :
    zetaWindowWeightedPair A C phi =
      zetaWindowWeightedPair A B phi+zetaWindowWeightedPair B C phi := by
  classical
  let F := (zetaZeroConfig.finite_window A B).toFinset
  let G := (zetaZeroConfig.finite_window B C).toFinset
  let H := (zetaZeroConfig.finite_window A C).toFinset
  have he : H=F∪G := by
    ext rho
    simp only [F,G,H,Finset.mem_union,Set.Finite.mem_toFinset]
    constructor
    · intro h
      by_cases hb : rho.im≤B
      · exact Or.inl ⟨h.1,h.2.1,hb⟩
      · exact Or.inr ⟨h.1,lt_of_not_ge hb,h.2.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.1,h.2.2.trans hBC⟩
      · exact ⟨h.1,hAB.trans_lt h.2.1,h.2.2⟩
  have hd : Disjoint F G := by
    apply Finset.disjoint_left.mpr
    intro rho hf hg
    have hf' : rho∈zetaZeroConfig.window A B := by simpa [F] using hf
    have hg' : rho∈zetaZeroConfig.window B C := by simpa [G] using hg
    exact (not_lt_of_ge hf'.2.2) hg'.2.1
  unfold zetaWindowWeightedPair
  rw [finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window A C),
      finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window A B),
      finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window B C)]
  change (∑ rho∈H, (zetaZeroConfig.mult rho:ℝ)*phi rho.im)=_
  rw [he,Finset.sum_union hd]

theorem zetaWindowMinusMuPair_split
    {A B C : ℝ} (hAB : A≤B) (hBC : B≤C)
    {phi : ℝ→ℝ} (hp : Continuous phi) :
    zetaWindowMinusMuPair A C phi=
      zetaWindowMinusMuPair A B phi+zetaWindowMinusMuPair B C phi := by
  unfold zetaWindowMinusMuPair
  rw [zetaWindowWeightedPair_split hAB hBC,
    intervalIntegral.integral_add_adjacent_intervals
      ((hp.mul Zeta23.gammaFacts.smooth.continuous).intervalIntegrable A B)
      ((hp.mul Zeta23.gammaFacts.smooth.continuous).intervalIntegrable B C)]
  ring

theorem zetaWindowMinusMuPair_congr_Icc
    {A B : ℝ} (hAB : A≤B) {phi psi : ℝ→ℝ}
    (he : ∀ x∈Set.Icc A B,phi x=psi x) :
    zetaWindowMinusMuPair A B phi=zetaWindowMinusMuPair A B psi := by
  classical
  unfold zetaWindowMinusMuPair zetaWindowWeightedPair
  rw [finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window A B),
      finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window A B)]
  congr 1
  · apply Finset.sum_congr rfl
    intro rho hr
    have h : rho∈zetaZeroConfig.window A B := by simpa using hr
    rw [he rho.im ⟨h.2.1.le,h.2.2⟩]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [he x (Set.uIcc_of_le hAB ▸ hx)]

theorem zetaWindowMinusMuPair_const
    {A B : ℝ} (hAB : A≤B) (c : ℝ) :
    zetaWindowMinusMuPair A B (fun _=>c)=
      c*zetaMuCumulativeDiscrepancy A B := by
  rw [zetaWindowMinusMuPair_eq_discrepancyAbel hAB
    (phi':=fun _=>0) (fun x _=>hasDerivAt_const x c)
    (by simp)]
  simp

theorem zetaWindowMinusMuPair_sub
    (A B : ℝ) {phi psi : ℝ→ℝ} (hp : Continuous phi) (hs : Continuous psi) :
    zetaWindowMinusMuPair A B (fun x=>phi x-psi x)=
      zetaWindowMinusMuPair A B phi-zetaWindowMinusMuPair A B psi := by
  classical
  unfold zetaWindowMinusMuPair zetaWindowWeightedPair
  simp only [finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window A B),
    mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [intervalIntegral.integral_sub
    ((hp.mul Zeta23.gammaFacts.smooth.continuous).intervalIntegrable A B)
    ((hs.mul Zeta23.gammaFacts.smooth.continuous).intervalIntegrable A B)]
  ring

theorem zetaWindowMinusMuPair_smul
    (A B c : ℝ) {phi : ℝ→ℝ} (hp : Continuous phi) :
    zetaWindowMinusMuPair A B (fun x=>c*phi x)=
      c*zetaWindowMinusMuPair A B phi := by
  classical
  unfold zetaWindowMinusMuPair zetaWindowWeightedPair
  simp only [finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window A B)]
  simp_rw [show ∀ m x : ℝ,m*(c*x)=c*(m*x) by intros; ring]
  rw [← Finset.mul_sum]
  have he : (fun x=>c*phi x*Zeta23.mu x)=fun x=>c*(phi x*Zeta23.mu x) := by
    funext x; ring
  rw [he,intervalIntegral.integral_const_mul]
  ring

#print axioms zetaWindowWeightedPair_split
#print axioms zetaWindowMinusMuPair_split
#print axioms zetaWindowMinusMuPair_congr_Icc
#print axioms zetaWindowMinusMuPair_const
#print axioms zetaWindowMinusMuPair_sub
#print axioms zetaWindowMinusMuPair_smul



theorem zetaWindowMinusMuPair_add
    (A B : ℝ) {phi psi : ℝ→ℝ} (hp : Continuous phi) (hs : Continuous psi) :
    zetaWindowMinusMuPair A B (fun x=>phi x+psi x)=
      zetaWindowMinusMuPair A B phi+zetaWindowMinusMuPair A B psi := by
  classical
  unfold zetaWindowMinusMuPair zetaWindowWeightedPair
  simp only [finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window A B),
    mul_add,add_mul,Finset.sum_add_distrib]
  rw [intervalIntegral.integral_add
    ((hp.mul Zeta23.gammaFacts.smooth.continuous).intervalIntegrable A B)
    ((hs.mul Zeta23.gammaFacts.smooth.continuous).intervalIntegrable A B)]
  ring

-- Common-window evaluation: the original half-open atom on a former
-- endpoint is harmless ONLY when the test vanishes there.
theorem zetaWindowMinusMuPair_zero_extend
    {A L R B : ℝ} (hAL : A≤L) (hLR : L≤R) (hRB : R≤B)
    {phi : ℝ→ℝ} (hp : Continuous phi)
    (hl : ∀ x∈Set.Icc A L,phi x=0)
    (hr : ∀ x∈Set.Icc R B,phi x=0) :
    zetaWindowMinusMuPair A B phi=zetaWindowMinusMuPair L R phi := by
  rw [zetaWindowMinusMuPair_split hAL (hLR.trans hRB) hp,
    zetaWindowMinusMuPair_split hLR hRB hp,
    zetaWindowMinusMuPair_congr_Icc hAL hl,
    zetaWindowMinusMuPair_congr_Icc hRB hr,
    zetaWindowMinusMuPair_const hAL 0,
    zetaWindowMinusMuPair_const hRB 0]
  ring

#print axioms zetaWindowMinusMuPair_add
#print axioms zetaWindowMinusMuPair_zero_extend



-- Fixed physical window: commute the literal signed pairing with a
-- continuous parameter integral. Finite atoms and the smooth density
-- are handled separately, then subtracted on the SAME window.
theorem zetaWindowMinusMuPair_intervalIntegral_swap
    {a Q A B : ℝ} (haQ : a≤Q) (hAB : A≤B)
    (F : ℝ→ℝ→ℝ) (hF : Continuous (Function.uncurry F)) :
    (∫ q in a..Q,zetaWindowMinusMuPair A B (F q))=
      zetaWindowMinusMuPair A B (fun y=>∫ q in a..Q,F q y) := by
  classical
  let Z := (zetaZeroConfig.finite_window A B).toFinset
  let m (rho : ℂ) : ℝ := zetaZeroConfig.mult rho
  let G : ℝ→ℝ→ℝ := fun q y=>F q y*Zeta23.mu y
  have hG : Continuous (Function.uncurry G) :=
    hF.mul (Zeta23.gammaFacts.smooth.continuous.comp continuous_snd)
  have hslice (rho : ℂ) : Continuous (fun q=>m rho*F q rho.im) :=
    continuous_const.mul (hF.comp (continuous_id.prodMk continuous_const))
  have hsum : IntervalIntegrable
      (fun q=>∑ rho∈Z,m rho*F q rho.im) volume a Q :=
    (continuous_finsetSum Z (fun rho _=>hslice rho)).intervalIntegrable a Q
  have hrect : IntegrableOn (Function.uncurry G)
      (Set.uIoc a Q ×ˢ Set.uIoc A B) volume := by
    have hk : IsCompact (Set.Icc a Q ×ˢ Set.Icc A B) :=
      isCompact_Icc.prod isCompact_Icc
    apply (hG.continuousOn.integrableOn_compact hk).mono_set
    rw [Set.uIoc_of_le haQ,Set.uIoc_of_le hAB]
    intro z hz
    exact ⟨⟨hz.1.1.le,hz.1.2⟩,⟨hz.2.1.le,hz.2.2⟩⟩
  have hrectProd : Integrable (Function.uncurry G)
      ((volume.restrict (Set.uIoc a Q)).prod (volume.restrict (Set.uIoc A B))) := by
    rw [Measure.restrict_prod_restrict]
    exact hrect
  have hinner : IntervalIntegrable (fun q=>∫ y in A..B,G q y) volume a Q := by
    rw [intervalIntegrable_iff]
    simpa only [intervalIntegral.integral_of_le hAB,Set.uIoc_of_le hAB] using
      hrectProd.integral_prod_right
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hrect
  unfold zetaWindowMinusMuPair zetaWindowWeightedPair
  simp only [finsum_mem_eq_finite_toFinset_sum _ (zetaZeroConfig.finite_window A B)]
  change (∫ q in a..Q,(∑ rho∈Z,m rho*F q rho.im)-(∫ y in A..B,G q y))=
    (∑ rho∈Z,m rho*(∫ q in a..Q,F q rho.im))-
      ∫ y in A..B,(∫ q in a..Q,F q y)*Zeta23.mu y
  rw [intervalIntegral.integral_sub hsum hinner,
    intervalIntegral.integral_finsetSum (fun rho _=>(hslice rho).intervalIntegrable a Q),
    hswap]
  simp only [intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp [G]
  rw [intervalIntegral.integral_mul_const]

#print axioms zetaWindowMinusMuPair_intervalIntegral_swap

end Synthesis
