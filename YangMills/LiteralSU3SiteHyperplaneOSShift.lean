import YangMills.LiteralSU3SiteHyperplaneOSGram
import YangMills.OSGramQuotientTranslation

/-!
# Literal SU(3) Site-Hyperplane Interior-Margin Time Shift

## Source Attribution
- **External sources (physics / constructive QFT):**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (finite-lattice site-hyperplane reflection positivity and Euclidean time shift).
  - K. Osterwalder and R. Schrader, "Axioms for Euclidean Green's Functions",
    *Communications in Mathematical Physics* 31 (1973), 83–112,
    DOI `10.1007/BF01645738`
    (OS positive-time shift and quotient contraction descent).
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (Wilson lattice plaquette action).
- **DASHI prior art reused:**
  - `YangMills.LiteralSU3SiteHyperplaneOSRP`, `YangMills.LiteralSU3SiteHyperplaneOSGram`,
    and `YangMills.OSGramQuotientTranslation`.
- **Scope boundary:**
  - On a finite torus `ZMod (2 * M)`, the full positive-half observable space
    `SU3PosHalfObservable M` is **not** closed under one-step time translation
    (shifting a link supported at `t = M` wraps into the negative half `t = M + 1`).
  - This file defines the explicit interior-margin observable family
    `SU3MarginObservable M K` (with time-margin `K : ℕ`), proves that the
    pullback time shift `su3MarginTimeShift M K` maps
    `SU3MarginObservable M (K + 1) →ₗ[ℝ] SU3MarginObservable M K` without
    wraparound, proves exact finite-torus Gibbs time-translation invariance for
    `su3FiniteWilsonProbability (2 * M) β hβ`, and exposes a typed conditional
    adapter to `osGramQuotientTranslation` without claiming unproved finite-torus
    Gram contraction, infinite-volume limits, transfer-matrix positivity,
    clustering, spectral gap, or Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

section TimeShiftMap

/-- One-step forward Euclidean time shift on 4D `SU(3)` link fields:
`(su3TimeShiftLinks L links) x μ = links (fourDimensionalShift x 0) μ`.
Pulling back an observable `F` along `su3TimeShiftLinks` shifts its support
forward by `+1` in Euclidean time. -/
def su3TimeShiftLinks (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L) :
    FourDimensionalGroupLinks SU3Matrix L :=
  fun x μ => links (fourDimensionalShift x 0) μ

theorem su3TimeShiftLinks_measurable (L : ℕ) :
    Measurable (su3TimeShiftLinks L) := by
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  exact (measurable_pi_apply μ).comp (measurable_pi_apply (fourDimensionalShift x 0))

private def su3TimeShiftSiteEquiv (L : ℕ) :
    FourDimensionalTorusSite L ≃ FourDimensionalTorusSite L where
  toFun x := fourDimensionalShift x 0
  invFun x := Function.update x 0 (x 0 - 1)
  left_inv x := by
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [fourDimensionalShift]
    · simp [fourDimensionalShift, hρ]
  right_inv x := by
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [fourDimensionalShift]
    · simp [fourDimensionalShift, hρ]

private def su3TimeShiftCoordEquiv (L : ℕ) :
    (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4) :=
  Equiv.prodCongr (su3TimeShiftSiteEquiv L) (Equiv.refl (Fin 4))

private def su3TimeShiftPlaquetteEquiv (L : ℕ) :
    (FourDimensionalTorusSite L × Fin 4 × Fin 4) ≃
      (FourDimensionalTorusSite L × Fin 4 × Fin 4) :=
  Equiv.prodCongr (su3TimeShiftSiteEquiv L) (Equiv.refl (Fin 4 × Fin 4))

theorem su3_plaquette_timeShift
    (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette (su3TimeShiftLinks L links) x μ ν =
      fourDimensionalPlaquette links (fourDimensionalShift x 0) μ ν := by
  unfold fourDimensionalPlaquette su3TimeShiftLinks
  have hcomm (ρ : Fin 4) :
      fourDimensionalShift (fourDimensionalShift x ρ) 0 =
        fourDimensionalShift (fourDimensionalShift x 0) ρ := by
    ext α
    by_cases hα0 : α = 0
    · subst hα0
      by_cases hρ0 : ρ = 0
      · subst hρ0; simp [fourDimensionalShift]
      · simp [fourDimensionalShift, hρ0, Ne.symm hρ0]
    · by_cases hαρ : α = ρ
      · subst hαρ; simp [fourDimensionalShift, hα0]
      · simp [fourDimensionalShift, hα0, hαρ]
  rw [hcomm μ, hcomm ν]

theorem su3_wilson_action_timeShift_invariant
    (L : ℕ) [NeZero L] (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    fourDimensionalClassAction L su3ClassCost (su3TimeShiftLinks L links) β =
      fourDimensionalClassAction L su3ClassCost links β := by
  unfold fourDimensionalClassAction
  congr 1
  refine Finset.sum_equiv (su3TimeShiftPlaquetteEquiv L) ?_ ?_
  · intro p
    simp [fourDimensionalPlaquetteSet, su3TimeShiftPlaquetteEquiv]
  · intro p _
    exact congrArg su3ClassCost (su3_plaquette_timeShift L links p.1 p.2.1 p.2.2)

theorem su3_native_haar_timeShift_measurePreserving (L : ℕ) [NeZero L] :
    MeasurePreserving (su3TimeShiftLinks L)
      ((fourDimensionalNativeLinkHaar SU3Matrix L :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))
      ((fourDimensionalNativeLinkHaar SU3Matrix L :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
  rw [four_dimensional_native_haar_eq_product_haar_closed SU3Matrix L]
  let Coord := FourDimensionalTorusSite L × Fin 4
  let h : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  haveI : IsProbabilityMeasure h := inferInstance
  let eFlat : FourDimensionalGroupLinks SU3Matrix L ≃ᵐ (Coord → SU3Matrix) :=
    (MeasurableEquiv.curry (FourDimensionalTorusSite L) (Fin 4) SU3Matrix).symm
  have heFlat : MeasurePreserving eFlat
      ((fourDimensionalProductLinkHaar SU3Matrix L :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))
      (Measure.pi (fun _ : Coord => h)) := by
    refine ⟨eFlat.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hprod_coe :
        ((fourDimensionalProductLinkHaar SU3Matrix L :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) =
        Measure.pi (fun _ : FourDimensionalTorusSite L => Measure.pi (fun _ : Fin 4 => h)) := by
      ext t ht
      simp [fourDimensionalProductLinkHaar, ProbabilityMeasure.pi, h]
    rw [hprod_coe, Measure.map_apply eFlat.measurable (MeasurableSet.univ_pi hs)]
    have hpre :
        eFlat ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun x : FourDimensionalTorusSite L =>
            Set.univ.pi (fun μ : Fin 4 => s (x, μ))) := by
      ext links
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h x μ => h (x, μ), fun h ⟨x, μ⟩ => h x μ⟩
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ x : FourDimensionalTorusSite L,
        (Measure.pi (fun _ : Fin 4 => h)) (Set.univ.pi (fun μ : Fin 4 => s (x, μ))) =
          ∏ μ : Fin 4, h (s (x, μ)) := fun x => Measure.pi_pi _ _
    simp_rw [hinner]
    exact (Fintype.prod_prod_type' (fun x μ => h (s (x, μ)))).symm
  let ePerm : (Coord → SU3Matrix) ≃ᵐ (Coord → SU3Matrix) :=
    { toFun := fun f q => f (su3TimeShiftCoordEquiv L q)
      invFun := fun f q => f ((su3TimeShiftCoordEquiv L).symm q)
      left_inv := fun f => by funext q; simp
      right_inv := fun f => by funext q; simp
      measurable_toFun := measurable_pi_lambda _ fun q => measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun q => measurable_pi_apply _ }
  have hePerm : MeasurePreserving ePerm
      (Measure.pi (fun _ : Coord => h)) (Measure.pi (fun _ : Coord => h)) := by
    have hfun : (⇑ePerm : (Coord → SU3Matrix) → (Coord → SU3Matrix)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Coord => SU3Matrix) (su3TimeShiftCoordEquiv L).symm) := by
      funext f q
      simp only [ePerm, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
        Equiv.piCongrLeft_apply, Equiv.symm_symm, eq_rec_constant]
      rfl
    exact hfun ▸ measurePreserving_piCongrLeft (fun _ => h) (su3TimeShiftCoordEquiv L).symm
  have hcomp : su3TimeShiftLinks L = eFlat.symm ∘ ePerm ∘ eFlat := by
    funext links x μ
    simp only [Function.comp_apply, eFlat, MeasurableEquiv.symm_symm]
    rw [MeasurableEquiv.curry_apply]
    rfl
  rw [hcomp]
  exact heFlat.symm.comp (hePerm.comp heFlat)

/-- Exact finite-torus Gibbs time-translation invariance for bounded measurable observables
under `su3FiniteWilsonProbability L β hβ`. -/
theorem su3_wilson_gibbs_timeShift_expectation_invariant
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f : FourDimensionalGroupLinks SU3Matrix L → ℝ) :
    (∫ links, f (su3TimeShiftLinks L links)
      ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))) =
    ∫ links, f links
      ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
  let haar : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    ((fourDimensionalNativeLinkHaar SU3Matrix L :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
  have htilted (g : FourDimensionalGroupLinks SU3Matrix L → ℝ) :
      (∫ links, g links
        ∂((su3FiniteWilsonProbability L β hβ :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L))) =
      (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * g links ∂haar) /
        (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) ∂haar) := by
    change (∫ links, g links
      ∂(haar.tilted (fun links => -(fourDimensionalClassAction L su3ClassCost links β)))) = _
    rw [MeasureTheory.integral_tilted]
    simp only [smul_eq_mul]
    simp_rw [div_mul_eq_mul_div]
    rw [MeasureTheory.integral_div]
  rw [htilted (fun links => f (su3TimeShiftLinks L links)), htilted f]
  congr 1
  let eShift : FourDimensionalGroupLinks SU3Matrix L ≃ᵐ
      FourDimensionalGroupLinks SU3Matrix L :=
    { toFun := su3TimeShiftLinks L
      invFun := fun links x μ => links (Function.update x 0 (x 0 - 1)) μ
      left_inv := fun links => by
        funext x μ
        dsimp only [su3TimeShiftLinks]
        have hsite : fourDimensionalShift (Function.update x 0 (x 0 - 1)) 0 = x := by
          ext ρ
          by_cases hρ : ρ = 0
          · subst hρ; simp [fourDimensionalShift]
          · simp [fourDimensionalShift, hρ]
        rw [hsite]
      right_inv := fun links => by
        funext x μ
        dsimp only [su3TimeShiftLinks]
        have hsite : Function.update (fourDimensionalShift x 0) 0
            (fourDimensionalShift x 0 0 - 1) = x := by
          ext ρ
          by_cases hρ : ρ = 0
          · subst hρ; simp [fourDimensionalShift]
          · simp [fourDimensionalShift, hρ]
        rw [hsite]
      measurable_toFun := su3TimeShiftLinks_measurable L
      measurable_invFun := by
        refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
        exact (measurable_pi_apply μ).comp (measurable_pi_apply (Function.update x 0 (x 0 - 1))) }
  have hMP : MeasurePreserving eShift haar haar :=
    su3_native_haar_timeShift_measurePreserving L
  have hcomp :
      (fun links =>
        Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) *
          f (su3TimeShiftLinks L links)) =
      (fun links =>
        (fun y => Real.exp (-(fourDimensionalClassAction L su3ClassCost y β)) * f y)
          (eShift links)) := by
    funext links
    dsimp only [eShift, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [su3_wilson_action_timeShift_invariant L β links]
  rw [hcomp]
  exact hMP.integral_comp'
    (fun y => Real.exp (-(fourDimensionalClassAction L su3ClassCost y β)) * f y)

end TimeShiftMap

section InteriorMarginObservables

variable (M : ℕ) [NeZero M]

/-- Interior-margin link-coordinate predicate on `2 * M`:
- temporal links (`p.2 = 0`) have `(p.1 0).val + K < M`
- spatial links (`p.2 ≠ 0`) have `(p.1 0).val + K ≤ M`
This ensures `K` forward time steps stay strictly inside `isSU3PosOrBdryCoord M`
without wrapping `t = M` into the negative half. -/
def isSU3MarginCoord (K : ℕ) (p : FourDimensionalTorusSite (2 * M) × Fin 4) : Prop :=
  (p.2 = 0 ∧ (p.1 0).val + K < M) ∨
  (p.2 ≠ 0 ∧ (p.1 0).val + K ≤ M)

theorem isSU3MarginCoord_subset_posOrBdry (K : ℕ)
    {p : FourDimensionalTorusSite (2 * M) × Fin 4} (hp : isSU3MarginCoord M K p) :
    isSU3PosOrBdryCoord M p := by
  rcases hp with ⟨hμ, ht⟩ | ⟨hμ, ht⟩
  · exact Or.inl (Or.inl ⟨hμ, by omega⟩)
  · by_cases h0 : (p.1 0).val = 0
    · refine Or.inr ⟨hμ, Or.inl ?_⟩
      exact ZMod.val_injective (2 * M) (h0.trans ZMod.val_zero.symm)
    · by_cases hM : (p.1 0).val = M
      · refine Or.inr ⟨hμ, Or.inr ?_⟩
        have hlt : M < 2 * M := by
          have : 0 < M := Nat.pos_of_ne_zero (by omega)
          omega
        exact ZMod.val_injective (2 * M) (hM.trans (ZMod.val_natCast_of_lt hlt).symm)
      · exact Or.inl (Or.inr ⟨hμ, by omega, by omega⟩)

theorem isSU3MarginCoord_shift_step (K : ℕ)
    {p : FourDimensionalTorusSite (2 * M) × Fin 4} (hp : isSU3MarginCoord M (K + 1) p) :
    isSU3MarginCoord M K (fourDimensionalShift p.1 0, p.2) := by
  have hval_lt : (p.1 0).val < M := by
    rcases hp with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
  have hshift_val : (fourDimensionalShift p.1 0 0).val = (p.1 0).val + 1 := by
    have hM : M < 2 * M := by have := NeZero.pos M; omega
    have hlt2 : (p.1 0).val + 1 < 2 * M := by omega
    have hcast : (((p.1 0).val + 1 : ℕ) : ZMod (2 * M)) = p.1 0 + 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    simp only [fourDimensionalShift, Function.update_self]
    rw [← hcast, ZMod.val_natCast_of_lt hlt2]
  rcases hp with ⟨hμ, ht⟩ | ⟨hμ, ht⟩
  · refine Or.inl ⟨hμ, ?_⟩
    dsimp only
    rw [hshift_val]
    omega
  · refine Or.inr ⟨hμ, ?_⟩
    dsimp only
    rw [hshift_val]
    omega

/-- Bounded measurable observables on `FourDimensionalGroupLinks SU3Matrix (2 * M)`
supported on the interior-margin set `isSU3MarginCoord M K`. -/
structure SU3MarginObservable (K : ℕ) where
  toFun : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ
  measurable : Measurable toFun
  bounded : ∃ C : ℝ, ∀ links, |toFun links| ≤ C
  supported : ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
    (∀ q, isSU3MarginCoord M K q → l₁ q.1 q.2 = l₂ q.1 q.2) → toFun l₁ = toFun l₂

namespace SU3MarginObservable

variable {M}

omit [NeZero M] in
@[ext]
theorem ext {K : ℕ} {F G : SU3MarginObservable M K} (h : F.toFun = G.toFun) : F = G := by
  cases F
  cases G
  simp only [mk.injEq]
  exact h

instance (K : ℕ) : Zero (SU3MarginObservable M K) where
  zero :=
    { toFun := 0
      measurable := measurable_const
      bounded := ⟨0, fun _ => by simp⟩
      supported := fun _ _ _ => rfl }

instance (K : ℕ) : Add (SU3MarginObservable M K) where
  add F G :=
    { toFun := F.toFun + G.toFun
      measurable := F.measurable.add G.measurable
      bounded := by
        rcases F.bounded with ⟨C₁, hC₁⟩
        rcases G.bounded with ⟨C₂, hC₂⟩
        refine ⟨C₁ + C₂, fun links => ?_⟩
        exact (abs_add_le (F.toFun links) (G.toFun links)).trans (add_le_add (hC₁ links) (hC₂ links))
      supported := fun l₁ l₂ hEq => by
        simp [F.supported l₁ l₂ hEq, G.supported l₁ l₂ hEq] }

instance (K : ℕ) : Neg (SU3MarginObservable M K) where
  neg F :=
    { toFun := -F.toFun
      measurable := F.measurable.neg
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        refine ⟨C, fun links => ?_⟩
        simpa [abs_neg] using hC links
      supported := fun l₁ l₂ hEq => by
        simp [F.supported l₁ l₂ hEq] }

instance (K : ℕ) : Sub (SU3MarginObservable M K) where
  sub F G :=
    { toFun := F.toFun - G.toFun
      measurable := F.measurable.sub G.measurable
      bounded := by
        rcases F.bounded with ⟨C₁, hC₁⟩
        rcases G.bounded with ⟨C₂, hC₂⟩
        refine ⟨C₁ + C₂, fun links => ?_⟩
        exact (abs_sub_le (F.toFun links) 0 (G.toFun links)).trans (by
          simpa using add_le_add (hC₁ links) (hC₂ links))
      supported := fun l₁ l₂ hEq => by
        simp [F.supported l₁ l₂ hEq, G.supported l₁ l₂ hEq] }

instance (K : ℕ) : SMul ℕ (SU3MarginObservable M K) where
  smul n F :=
    { toFun := fun links => (n : ℝ) * F.toFun links
      measurable := measurable_const.mul F.measurable
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        refine ⟨(n : ℝ) * C, fun links => ?_⟩
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left (hC links) (Nat.cast_nonneg n)
      supported := fun l₁ l₂ hEq => by
        simp [F.supported l₁ l₂ hEq] }

instance (K : ℕ) : SMul ℤ (SU3MarginObservable M K) where
  smul n F :=
    { toFun := fun links => (n : ℝ) * F.toFun links
      measurable := measurable_const.mul F.measurable
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        refine ⟨|(n : ℝ)| * C, fun links => ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC links) (abs_nonneg _)
      supported := fun l₁ l₂ hEq => by
        simp [F.supported l₁ l₂ hEq] }

instance (K : ℕ) : SMul ℝ (SU3MarginObservable M K) where
  smul r F :=
    { toFun := fun links => r * F.toFun links
      measurable := measurable_const.mul F.measurable
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        refine ⟨|r| * C, fun links => ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC links) (abs_nonneg r)
      supported := fun l₁ l₂ hEq => by
        simp [F.supported l₁ l₂ hEq] }

instance (K : ℕ) : AddCommGroup (SU3MarginObservable M K) where
  add_assoc a b c := by
    ext links
    change (a.toFun links + b.toFun links) + c.toFun links =
      a.toFun links + (b.toFun links + c.toFun links)
    ring
  zero_add a := by ext links; change 0 + a.toFun links = a.toFun links; simp
  add_zero a := by ext links; change a.toFun links + 0 = a.toFun links; simp
  nsmul n a := n • a
  nsmul_zero a := by ext links; change (0 : ℕ) * a.toFun links = 0; simp
  nsmul_succ n a := by
    ext links
    change ((n + 1 : ℕ) : ℝ) * a.toFun links = (n : ℝ) * a.toFun links + a.toFun links
    push_cast
    ring
  zsmul n a := n • a
  zsmul_zero' a := by ext links; change ((0 : ℤ) : ℝ) * a.toFun links = 0; simp
  zsmul_succ' n a := by
    ext links
    change (((n.succ : ℕ) : ℤ) : ℝ) * a.toFun links =
      ((n : ℤ) : ℝ) * a.toFun links + a.toFun links
    push_cast
    ring
  zsmul_neg' n a := by
    ext links
    change ((Int.negSucc n : ℤ) : ℝ) * a.toFun links = -(((n + 1 : ℕ) : ℝ) * a.toFun links)
    rw [Int.cast_negSucc]
    push_cast
    ring
  neg_add_cancel a := by ext links; change -a.toFun links + a.toFun links = 0; simp
  add_comm a b := by
    ext links
    change a.toFun links + b.toFun links = b.toFun links + a.toFun links
    ring
  sub_eq_add_neg a b := by
    ext links
    change a.toFun links - b.toFun links = a.toFun links + -b.toFun links
    ring

instance (K : ℕ) : Module ℝ (SU3MarginObservable M K) where
  one_smul a := by ext links; change (1 : ℝ) * a.toFun links = a.toFun links; ring
  mul_smul r s a := by ext links; change (r * s) * a.toFun links = r * (s * a.toFun links); ring
  smul_zero r := by ext links; change r * 0 = 0; simp
  smul_add r a b := by
    ext links
    change r * (a.toFun links + b.toFun links) = r * a.toFun links + r * b.toFun links
    ring
  add_smul r s a := by
    ext links
    change (r + s) * a.toFun links = r * a.toFun links + s * a.toFun links
    ring
  zero_smul a := by ext links; change (0 : ℝ) * a.toFun links = 0; simp

/-- Canonical linear embedding of margin-`K` observables into `SU3PosHalfObservable M`. -/
def toPosHalf (K : ℕ) : SU3MarginObservable M K →ₗ[ℝ] SU3PosHalfObservable M where
  toFun F :=
    { toFun := F.toFun
      measurable := F.measurable
      bounded := F.bounded
      supported := fun l₁ l₂ hEq =>
        F.supported l₁ l₂ fun q hq => hEq q (isSU3MarginCoord_subset_posOrBdry M K hq) }
  map_add' F G := by ext links; rfl
  map_smul' r F := by ext links; rfl

end SU3MarginObservable

/-- One-step forward time translation on interior-margin observables:
maps `SU3MarginObservable M (K + 1) →ₗ[ℝ] SU3MarginObservable M K` via pullback
along `su3TimeShiftLinks (2 * M)`, without wrapping `t = M` into the negative half. -/
def su3MarginTimeShift (K : ℕ) :
    SU3MarginObservable M (K + 1) →ₗ[ℝ] SU3MarginObservable M K where
  toFun F :=
    { toFun := fun links => F.toFun (su3TimeShiftLinks (2 * M) links)
      measurable := F.measurable.comp (su3TimeShiftLinks_measurable (2 * M))
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        exact ⟨C, fun links => hC (su3TimeShiftLinks (2 * M) links)⟩
      supported := fun l₁ l₂ hEq => by
        refine F.supported (su3TimeShiftLinks (2 * M) l₁) (su3TimeShiftLinks (2 * M) l₂) ?_
        intro q hq
        exact hEq (fourDimensionalShift q.1 0, q.2) (isSU3MarginCoord_shift_step M K hq) }
  map_add' F G := by ext links; rfl
  map_smul' r F := by ext links; rfl

/-- Conditional quotient-translation descent adapter for `su3SiteHyperplaneOSGramData`:
on a finite torus `2 * M`, Gram contraction `B (T v) (T v) ≤ B v v` is an explicit
hypothesis (not claimed unconditionally because finite-torus iteration wraps at `t = M`). -/
noncomputable def su3SiteHyperplaneQuotientTranslation
    (β : ℝ) (hβ : 0 ≤ β)
    (T : SU3PosHalfObservable M →ₗ[ℝ] SU3PosHalfObservable M)
    (hContract : ∀ F : SU3PosHalfObservable M,
      (su3SiteHyperplaneOSGramData M β hβ).gram (T F) (T F) ≤
        (su3SiteHyperplaneOSGramData M β hβ).gram F F) :
    su3SiteHyperplaneOSPreHilbert M β hβ →ₗ[ℝ] su3SiteHyperplaneOSPreHilbert M β hβ :=
  let data := su3SiteHyperplaneOSGramData M β hβ
  osGramQuotientTranslation data.gram data.positive data.symmetric T hContract

end InteriorMarginObservables

end RequestProject.YangMills
