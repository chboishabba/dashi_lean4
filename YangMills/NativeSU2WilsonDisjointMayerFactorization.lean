import YangMills.NativeSU2WilsonMayerWeakCoupling

/-!
# Disjoint-support factorization for native Wilson Mayer products

Wilson/Haar calibration follows K. Wilson, *Confinement of quarks*, Phys. Rev.
D 10 (1974), DOI: 10.1103/PhysRevD.10.2445.  The statements below are new
DASHI reconstruction on the literal finite `NativeLinks` carrier.  They prove
only a reference-Haar factorization; they do not factor the interacting Gibbs
law and do not assert a cluster-decay estimate.
-/

namespace RequestProject.YangMills

open MeasureTheory
open ProbabilityTheory
noncomputable section
open Classical

abbrev NativeLinkCoordinate (L : ℕ) := NativeTorusSite L × Fin 4

noncomputable def nativeLinkRestriction
    {L : ℕ} (A : Finset (NativeLinkCoordinate L)) :
    NativeLinks L → (A → NativeSU2) :=
  fun links z => links z.1.1 z.1.2

noncomputable def nativeLinkExtension
    {L : ℕ} [NeZero L] (A : Finset (NativeLinkCoordinate L))
    (u : A → NativeSU2) : NativeLinks L :=
  fun x μ => if h : (x, μ) ∈ A then u ⟨(x, μ), h⟩ else nativeDefaultLinks L x μ

theorem nativeLinkRestriction_measurable
    {L : ℕ} (A : Finset (NativeLinkCoordinate L)) :
    Measurable (nativeLinkRestriction A) := by
  apply measurable_pi_iff.mpr
  intro z
  exact (measurable_pi_apply z.1.2).comp (measurable_pi_apply z.1.1)

theorem nativeLinkExtension_measurable
    {L : ℕ} [NeZero L] (A : Finset (NativeLinkCoordinate L)) :
    Measurable (nativeLinkExtension A) := by
  unfold nativeLinkExtension
  apply measurable_pi_lambda
  intro x
  apply measurable_pi_lambda
  intro μ
  by_cases h : (x, μ) ∈ A
  · simp only [dif_pos h]
    exact measurable_pi_apply _
  · simp [h]

theorem nativeLinkExtension_restriction
    {L : ℕ} [NeZero L] (A : Finset (NativeLinkCoordinate L))
    (u : A → NativeSU2) :
    nativeLinkRestriction A (nativeLinkExtension A u) = u := by
  funext z
  simp [nativeLinkRestriction, nativeLinkExtension, z.2]

theorem native_disjoint_support_integral_mul_of_agree
    {L : ℕ} [NeZero L]
    (A B : Finset (NativeLinkCoordinate L))
    (hAB : Disjoint A B)
    (f g : NativeLinks L → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfa : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) → f u = f v)
    (hgb : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) → g u = g v)
    (hfi : Integrable f ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L)))
    (hgi : Integrable g ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))) :
    (∫ links : NativeLinks L, f links * g links ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) =
      (∫ links : NativeLinks L, f links ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ links : NativeLinks L, g links ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let X : NativeLinks L → (A → NativeSU2) := nativeLinkRestriction A
  let Y : NativeLinks L → (B → NativeSU2) := nativeLinkRestriction B
  have hIndepRaw : IndepFun X Y μ := by
    apply (nativeProductLinkHaar_coordinate_iIndep L).indepFun_finset A B hAB
    intro z
    fun_prop
  let F : (A → NativeSU2) → ℝ := fun u => f (nativeLinkExtension A u)
  let G : (B → NativeSU2) → ℝ := fun u => g (nativeLinkExtension B u)
  have hF : Measurable F := hf.comp (nativeLinkExtension_measurable A)
  have hG : Measurable G := hg.comp (nativeLinkExtension_measurable B)
  have hIndep : IndepFun (F ∘ X) (G ∘ Y) μ :=
    hIndepRaw.comp hF hG
  have hFX : F ∘ X = f := by
    funext links
    apply hfa
    intro z hz
    simp [X, nativeLinkExtension, nativeLinkRestriction, hz]
  have hGY : G ∘ Y = g := by
    funext links
    apply hgb
    intro z hz
    simp [Y, nativeLinkExtension, nativeLinkRestriction, hz]
  have hFXi : Integrable (F ∘ X) μ := by rw [hFX]; exact hfi
  have hGYi : Integrable (G ∘ Y) μ := by rw [hGY]; exact hgi
  have hFactor := hIndep.integral_fun_mul_eq_mul_integral
    hFXi.aestronglyMeasurable hGYi.aestronglyMeasurable
  rw [hFX, hGY] at hFactor
  simpa [μ] using hFactor

theorem native_replica_pair_local_outside_integral_factorizes
    {L : ℕ} [NeZero L]
    (A B : Finset (NativeLinkCoordinate L))
    (hAB : Disjoint A B)
    (f₁ g₁ f₂ g₂ : NativeLinks L → ℝ)
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁)
    (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (hfa₁ : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) → f₁ u = f₁ v)
    (hgb₁ : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) → g₁ u = g₁ v)
    (hfa₂ : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) → f₂ u = f₂ v)
    (hgb₂ : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) → g₂ u = g₂ v)
    (hfi₁ : Integrable f₁ ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L)))
    (hgi₁ : Integrable g₁ ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L)))
    (hfi₂ : Integrable f₂ ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L)))
    (hgi₂ : Integrable g₂ ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))) :
    (∫ uv : NativeLinks L × NativeLinks L,
      (f₁ uv.1 * f₂ uv.2) * (g₁ uv.1 * g₂ uv.2) ∂
        (((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)).prod
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L)))) =
      (∫ x : NativeLinks L, f₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x : NativeLinks L, g₁ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x : NativeLinks L, f₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) *
      (∫ x : NativeLinks L, g₂ x ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  have hsplit₁ := native_disjoint_support_integral_mul_of_agree
    A B hAB f₁ g₁ hf₁ hg₁ hfa₁ hgb₁ hfi₁ hgi₁
  have hsplit₂ := native_disjoint_support_integral_mul_of_agree
    A B hAB f₂ g₂ hf₂ hg₂ hfa₂ hgb₂ hfi₂ hgi₂
  calc
    (∫ uv : NativeLinks L × NativeLinks L,
        (f₁ uv.1 * f₂ uv.2) * (g₁ uv.1 * g₂ uv.2) ∂μ.prod μ) =
        ∫ uv : NativeLinks L × NativeLinks L,
          (f₁ uv.1 * g₁ uv.1) * (f₂ uv.2 * g₂ uv.2) ∂μ.prod μ := by
      congr 1
      funext uv
      ring
    _ = (∫ x : NativeLinks L, f₁ x * g₁ x ∂μ) *
        (∫ x : NativeLinks L, f₂ x * g₂ x ∂μ) := by
      exact integral_prod_mul (fun x => f₁ x * g₁ x)
        (fun x => f₂ x * g₂ x)
    _ = (∫ x : NativeLinks L, f₁ x ∂μ) *
        (∫ x : NativeLinks L, g₁ x ∂μ) *
        (∫ x : NativeLinks L, f₂ x ∂μ) *
        (∫ x : NativeLinks L, g₂ x ∂μ) := by
      rw [hsplit₁, hsplit₂]
      ring

theorem nativeMayerProduct_support_factor_apply
    {L : ℕ} [NeZero L] (β : ℝ)
    (S : Finset (NativePlaquetteIndex L))
    (A : Finset (NativeLinkCoordinate L))
    (hA : S.biUnion nativePlaquetteSupport ⊆ A)
    (links : NativeLinks L) :
    (fun u : A → NativeSU2 =>
      ∏ p ∈ S, nativeWilsonMayerActivity L β p (nativeLinkExtension A u))
        (nativeLinkRestriction A links) =
      ∏ p ∈ S, nativeWilsonMayerActivity L β p links := by
  apply Finset.prod_congr rfl
  intro p hp
  unfold nativeWilsonMayerActivity
  rw [native_wilson_plaquette_activity_congr_of_agree_on_support β p]
  intro x μ hxp
  simp only [nativeLinkExtension]
  have hm : (x, μ) ∈ A := hA (Finset.mem_biUnion.mpr ⟨p, hp, hxp⟩)
  simp [hm, nativeLinkRestriction]

theorem nativeMayerProduct_factor_measurable
    {L : ℕ} [NeZero L] (β : ℝ)
    (S : Finset (NativePlaquetteIndex L))
    (A : Finset (NativeLinkCoordinate L)) :
    Measurable (fun u : A → NativeSU2 =>
      ∏ p ∈ S, nativeWilsonMayerActivity L β p (nativeLinkExtension A u)) := by
  apply Finset.measurable_fun_prod
  intro p hp
  unfold nativeWilsonMayerActivity nativeWilsonPlaquetteActivity
  have hobs : Measurable (fun u : A → NativeSU2 =>
      nativeWilsonPlaquetteObservable p (nativeLinkExtension A u)) :=
    (native_wilson_plaquette_observable_continuous p).measurable.comp
      (nativeLinkExtension_measurable A)
  exact (Real.continuous_exp.measurable.comp
    (measurable_neg.comp (measurable_const.mul hobs))).sub measurable_const

theorem native_mayer_product_integral_factorizes_of_disjoint_support
    {L : ℕ} [NeZero L] (β : ℝ)
    (S T : Finset (NativePlaquetteIndex L))
    (hST : Disjoint (S.biUnion nativePlaquetteSupport)
      (T.biUnion nativePlaquetteSupport)) :
    (∫ links : NativeLinks L,
      (∏ p ∈ S, nativeWilsonMayerActivity L β p links) *
        (∏ p ∈ T, nativeWilsonMayerActivity L β p links) ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))) =
      (∫ links : NativeLinks L,
        ∏ p ∈ S, nativeWilsonMayerActivity L β p links ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))) *
      (∫ links : NativeLinks L,
        ∏ p ∈ T, nativeWilsonMayerActivity L β p links ∂
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L))) := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let A : Finset (NativeLinkCoordinate L) := S.biUnion nativePlaquetteSupport
  let B : Finset (NativeLinkCoordinate L) := T.biUnion nativePlaquetteSupport
  have hAB : Disjoint A B := by simpa [A, B] using hST
  let X : NativeLinks L → (A → NativeSU2) := nativeLinkRestriction A
  let Y : NativeLinks L → (B → NativeSU2) := nativeLinkRestriction B
  have hIndepRaw : IndepFun X Y μ := by
    apply (nativeProductLinkHaar_coordinate_iIndep L).indepFun_finset A B hAB
    intro z
    fun_prop
  let f : (A → NativeSU2) → ℝ := fun u =>
    ∏ p ∈ S, nativeWilsonMayerActivity L β p (nativeLinkExtension A u)
  let g : (B → NativeSU2) → ℝ := fun u =>
    ∏ p ∈ T, nativeWilsonMayerActivity L β p (nativeLinkExtension B u)
  have hf : Measurable f := by
    exact nativeMayerProduct_factor_measurable β S A
  have hg : Measurable g := by
    exact nativeMayerProduct_factor_measurable β T B
  have hIndep : IndepFun (f ∘ X) (g ∘ Y) μ :=
    hIndepRaw.comp hf hg
  have hInt : Integrable (f ∘ X) μ := by
    refine Integrable.of_bound (hf.comp (nativeLinkRestriction_measurable A)).aestronglyMeasurable
      ((Real.exp (|β| * 2) - 1) ^ S.card) ?_
    filter_upwards with links
    rw [Function.comp_apply]
    have hbound := native_wilson_mayer_product_abs_le L β S
      (nativeLinkExtension A (X links))
    rw [Finset.abs_prod] at hbound
    simpa [f, A] using hbound
  have hInt' : Integrable (g ∘ Y) μ := by
    refine Integrable.of_bound (hg.comp (nativeLinkRestriction_measurable B)).aestronglyMeasurable
      ((Real.exp (|β| * 2) - 1) ^ T.card) ?_
    filter_upwards with links
    rw [Function.comp_apply]
    have hbound := native_wilson_mayer_product_abs_le L β T
      (nativeLinkExtension B (Y links))
    rw [Finset.abs_prod] at hbound
    simpa [g, B] using hbound
  have hEqS : f ∘ X = fun links =>
      ∏ p ∈ S, nativeWilsonMayerActivity L β p links := by
    funext links
    exact nativeMayerProduct_support_factor_apply β S A (by exact fun r hr => hr) links
  have hEqT : g ∘ Y = fun links =>
      ∏ p ∈ T, nativeWilsonMayerActivity L β p links := by
    funext links
    exact nativeMayerProduct_support_factor_apply β T B (by exact fun r hr => hr) links
  have hFactor := hIndep.integral_fun_mul_eq_mul_integral
    hInt.aestronglyMeasurable hInt'.aestronglyMeasurable
  rw [hEqS, hEqT] at hFactor
  simpa [μ] using hFactor

end
end RequestProject.YangMills
