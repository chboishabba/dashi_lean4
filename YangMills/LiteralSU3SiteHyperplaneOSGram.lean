import YangMills.LiteralSU3SiteHyperplaneOSRP
import YangMills.OSGramHilbertCompletion
import YangMills.OSGramQuotientInnerProduct

/-!
# Literal SU(3) Site-Hyperplane OS-Gram Adapter

## Source Attribution
- **External sources (physics / constructive QFT):**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (finite-lattice site-hyperplane reflection positivity for Wilson gauge theory).
  - K. Osterwalder and R. Schrader, "Axioms for Euclidean Green's Functions",
    *Communications in Mathematical Physics* 31 (1973), 83–112,
    DOI `10.1007/BF01645738`
    (OS positive-semidefinite Gram form, null-space quotient, and Hilbert-space reconstruction).
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (Wilson lattice plaquette action).
- **DASHI prior art reused:**
  - `YangMills.LiteralSU3SiteHyperplaneOSRP` (literal `SU(3)` site-hyperplane
    reflection, action factorization, and finite Gibbs OS reflection positivity).
  - `YangMills.OSGramNullSpace`, `YangMills.OSGramQuotientInnerProduct`, and
    `YangMills.OSGramHilbertCompletion` (`OSGramData`, `PreHilbert`, `Hilbert`).
- **Scope boundary:**
  - This file constructs an honest finite-torus (`2 * M`, `β ≥ 0`) `OSGramData`
    instance on the real vector space `SU3PosHalfObservable M` of bounded
    measurable `isSU3PosOrBdryCoord M`-supported observables over
    `FourDimensionalGroupLinks SU3Matrix (2 * M)`, together with its induced
    `PreHilbert` quotient and `Hilbert` completion.
  - It does NOT claim time-translation invariance, transfer-matrix positivity,
    spectral gap, clustering, continuum limits, or Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

section ObservableSpace

/-- Bounded measurable real-valued observables on 4D `SU(3)` link fields
supported on the positive half plus reflection-hyperplane boundary links
(`isSU3PosOrBdryCoord M`). -/
structure SU3PosHalfObservable (M : ℕ) where
  toFun : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ
  measurable : Measurable toFun
  bounded : ∃ C : ℝ, ∀ links, |toFun links| ≤ C
  supported : ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
    (∀ q, isSU3PosOrBdryCoord M q → l₁ q.1 q.2 = l₂ q.1 q.2) → toFun l₁ = toFun l₂

namespace SU3PosHalfObservable

variable {M : ℕ}

@[ext]
theorem ext {F G : SU3PosHalfObservable M} (h : F.toFun = G.toFun) : F = G := by
  cases F
  cases G
  simp only [mk.injEq]
  exact h

instance : Zero (SU3PosHalfObservable M) where
  zero :=
    { toFun := 0
      measurable := measurable_const
      bounded := ⟨0, fun _ => by simp⟩
      supported := fun _ _ _ => rfl }

instance : Add (SU3PosHalfObservable M) where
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

instance : Neg (SU3PosHalfObservable M) where
  neg F :=
    { toFun := -F.toFun
      measurable := F.measurable.neg
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        refine ⟨C, fun links => ?_⟩
        simpa [abs_neg] using hC links
      supported := fun l₁ l₂ hEq => by
        simp [F.supported l₁ l₂ hEq] }

instance : Sub (SU3PosHalfObservable M) where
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

instance : SMul ℕ (SU3PosHalfObservable M) where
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

instance : SMul ℤ (SU3PosHalfObservable M) where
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

instance : SMul ℝ (SU3PosHalfObservable M) where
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

instance : AddCommGroup (SU3PosHalfObservable M) where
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
  add_comm a b := by ext links; change a.toFun links + b.toFun links = b.toFun links + a.toFun links; ring
  sub_eq_add_neg a b := by ext links; change a.toFun links - b.toFun links = a.toFun links + -b.toFun links; ring

instance : Module ℝ (SU3PosHalfObservable M) where
  one_smul a := by ext links; change (1 : ℝ) * a.toFun links = a.toFun links; ring
  mul_smul r s a := by ext links; change (r * s) * a.toFun links = r * (s * a.toFun links); ring
  smul_zero r := by ext links; change r * 0 = 0; simp
  smul_add r a b := by ext links; change r * (a.toFun links + b.toFun links) = r * a.toFun links + r * b.toFun links; ring
  add_smul r s a := by ext links; change (r + s) * a.toFun links = r * a.toFun links + s * a.toFun links; ring
  zero_smul a := by ext links; change (0 : ℝ) * a.toFun links = 0; simp

@[simp]
lemma zero_apply (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    (0 : SU3PosHalfObservable M).toFun links = 0 := rfl

@[simp]
lemma add_apply (F G : SU3PosHalfObservable M)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    (F + G).toFun links = F.toFun links + G.toFun links := rfl

@[simp]
lemma neg_apply (F : SU3PosHalfObservable M)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    (-F).toFun links = -F.toFun links := rfl

@[simp]
lemma smul_apply (r : ℝ) (F : SU3PosHalfObservable M)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    (r • F).toFun links = r * F.toFun links := rfl

end SU3PosHalfObservable

end ObservableSpace

section ReflectionInvariance

theorem su3SiteTimeReflectLinks_measurable (L : ℕ) :
    Measurable (su3SiteTimeReflectLinks L) := by
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  by_cases hμ : μ = 0
  · have hfun : (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        su3SiteTimeReflectLinks L links x μ) =
        fun links => (links (Function.update x 0 (-x 0 - 1)) 0)⁻¹ := by
      funext links
      simp [su3SiteTimeReflectLinks, hμ]
    rw [hfun]
    exact continuous_inv.measurable.comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply (Function.update x 0 (-x 0 - 1))))
  · have hfun : (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        su3SiteTimeReflectLinks L links x μ) =
        fun links => links (su3SiteTimeReflectSite L x) μ := by
      funext links
      simp [su3SiteTimeReflectLinks, hμ]
    rw [hfun]
    exact (measurable_pi_apply μ).comp (measurable_pi_apply (su3SiteTimeReflectSite L x))

theorem su3_wilson_weight_timeReflect_invariant
    (M : ℕ) [NeZero M] (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost
        (su3SiteTimeReflectLinks (2 * M) links) β)) =
      Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) := by
  rw [su3_wilson_weight_site_timeReflect_factorization M β (su3SiteTimeReflectLinks (2 * M) links)]
  rw [su3_wilson_weight_site_timeReflect_factorization M β links]
  rw [su3SiteTimeReflectLinks_involutive (2 * M) links]
  have hBdry : su3SiteWeightBdry M β (su3SiteTimeReflectLinks (2 * M) links) =
      su3SiteWeightBdry M β links :=
    su3SiteWeightBdry_depends_on_bdry M β fun q hq => su3_bdryCoord_fixed M links hq
  rw [hBdry]
  ring

private theorem su3_haar_isInvInvariant_aux :
    Measure.IsInvInvariant (Measure.haar : Measure SU3Matrix) := by
  let μ : Measure SU3Matrix := Measure.haar
  have hRight : ∀ g : SU3Matrix, μ.map (· * g) = μ := by
    intro g
    haveI hLeft : (μ.map (· * g)).IsMulLeftInvariant := by
      constructor
      intro a
      rw [Measure.map_map (continuous_mul_left a).measurable (continuous_mul_right g).measurable]
      have hcomp : (fun x : SU3Matrix => a * x) ∘ (fun x : SU3Matrix => x * g) =
          (fun x : SU3Matrix => x * g) ∘ (fun x : SU3Matrix => a * x) := by
        funext x
        exact (mul_assoc a x g).symm
      rw [hcomp, ← Measure.map_map (continuous_mul_right g).measurable (continuous_mul_left a).measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self a]
    haveI hOpenPos : (μ.map (· * g)).IsOpenPosMeasure := by
      constructor
      intro U hUo hUne
      rw [Measure.map_apply (continuous_mul_right g).measurable hUo.measurableSet]
      refine (hUo.preimage (continuous_mul_right g)).measure_ne_zero μ ?_
      rcases hUne with ⟨y, hy⟩
      refine ⟨y * g⁻¹, ?_⟩
      change (y * g⁻¹) * g ∈ U
      rw [inv_mul_cancel_right]
      exact hy
    haveI hFin : IsFiniteMeasure (μ.map (· * g)) := Measure.isFiniteMeasure_map _ _
    haveI hHaar : (μ.map (· * g)).IsHaarMeasure := ⟨⟩
    let C : NNReal := Measure.haarScalarFactor (μ.map (· * g)) μ
    have hC : μ.map (· * g) = C • μ :=
      Measure.isMulLeftInvariant_eq_smul_of_regular (μ.map (· * g)) μ
    have hC1 : C = 1 := by
      have huniv : (C : ENNReal) * μ Set.univ = 1 * μ Set.univ := by
        rw [one_mul, ← Measure.coe_nnreal_smul_apply C μ Set.univ, ← hC,
          Measure.map_apply (continuous_mul_right g).measurable MeasurableSet.univ,
          Set.preimage_univ]
      have hpos : μ Set.univ ≠ 0 :=
        (IsOpen.measure_pos μ isOpen_univ Set.univ_nonempty).ne'
      have hne : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
      exact ENNReal.coe_injective ((ENNReal.mul_left_inj hpos hne).1 huniv)
    rw [hC, hC1, one_smul]
  constructor
  haveI hInvLeft : μ.inv.IsMulLeftInvariant := by
    constructor
    intro a
    rw [Measure.inv_def, Measure.map_map (continuous_mul_left a).measurable continuous_inv.measurable]
    have hcomp : (fun x : SU3Matrix => a * x) ∘ Inv.inv =
        Inv.inv ∘ (fun x : SU3Matrix => x * a⁻¹) := by
      funext x
      change a * x⁻¹ = (x * a⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_right a⁻¹).measurable,
      hRight a⁻¹]
  haveI hInvOpenPos : μ.inv.IsOpenPosMeasure := by
    constructor
    intro U hUo hUne
    rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable hUo.measurableSet]
    refine (hUo.preimage continuous_inv).measure_ne_zero μ ?_
    rcases hUne with ⟨y, hy⟩
    refine ⟨y⁻¹, ?_⟩
    change (y⁻¹)⁻¹ ∈ U
    rw [inv_inv]
    exact hy
  haveI hInvFin : IsFiniteMeasure μ.inv := by
    rw [Measure.inv_def]
    exact Measure.isFiniteMeasure_map _ _
  haveI hInvHaar : μ.inv.IsHaarMeasure := ⟨⟩
  let C : NNReal := Measure.haarScalarFactor μ.inv μ
  have hC : μ.inv = C • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have hC1 : C = 1 := by
    have huniv : (C : ENNReal) * μ Set.univ = 1 * μ Set.univ := by
      rw [one_mul, ← Measure.coe_nnreal_smul_apply C μ Set.univ, ← hC, Measure.inv_def,
        Measure.map_apply continuous_inv.measurable MeasurableSet.univ, Set.preimage_univ]
    have hpos : μ Set.univ ≠ 0 :=
      (IsOpen.measure_pos μ isOpen_univ Set.univ_nonempty).ne'
    have hne : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    exact ENNReal.coe_injective ((ENNReal.mul_left_inj hpos hne).1 huniv)
  rw [hC, hC1, one_smul]

private theorem su3OneLinkHaar_inv_mp :
    MeasurePreserving (Inv.inv : SU3Matrix → SU3Matrix)
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix)
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix) := by
  haveI : (Measure.haar : Measure SU3Matrix).IsInvInvariant := su3_haar_isInvInvariant_aux
  have hInvHaar : MeasurePreserving (Inv.inv : SU3Matrix → SU3Matrix)
      (Measure.haar : Measure SU3Matrix) (Measure.haar : Measure SU3Matrix) :=
    Measure.measurePreserving_inv (μ := (Measure.haar : Measure SU3Matrix))
  let fm : FiniteMeasure SU3Matrix := ⟨Measure.haar, by infer_instance⟩
  have hmass : fm.mass ≠ 0 := by
    intro hz
    have hpos : 0 < (Measure.haar : Measure SU3Matrix) Set.univ :=
      IsOpen.measure_pos _ isOpen_univ Set.univ_nonempty
    have h0 : (Measure.haar : Measure SU3Matrix) Set.univ = 0 := by
      dsimp [fm, FiniteMeasure.mass] at hz
      rcases (ENNReal.toNNReal_eq_zero_iff
          (x := (Measure.haar : Measure SU3Matrix) Set.univ)).mp hz with hzero | htop
      · exact hzero
      · exact absurd htop (measure_ne_top (Measure.haar : Measure SU3Matrix) Set.univ)
    exact hpos.ne' h0
  have hEq :
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix) =
      (fm.mass)⁻¹ • (Measure.haar : Measure SU3Matrix) := by
    dsimp [compactGroupNativeHaar, FiniteMeasure.normalize]
    rw [dif_neg hmass]
    rfl
  rw [hEq]
  exact hInvHaar.smul_measure _

private def su3ReflectCoordEquiv (L : ℕ) :
    (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4) where
  toFun p :=
    if p.2 = 0 then (Function.update p.1 0 (-p.1 0 - 1), 0)
    else (su3SiteTimeReflectSite L p.1, p.2)
  invFun p :=
    if p.2 = 0 then (Function.update p.1 0 (-p.1 0 - 1), 0)
    else (su3SiteTimeReflectSite L p.1, p.2)
  left_inv p := by
    by_cases hμ : p.2 = 0
    · simp only [hμ, ↓reduceIte]
      refine Prod.ext ?_ hμ.symm
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ; simp
      · simp [hρ]
    · simp [hμ, su3SiteTimeReflectSite_involutive L p.1]
  right_inv p := by
    by_cases hμ : p.2 = 0
    · simp only [hμ, ↓reduceIte]
      refine Prod.ext ?_ hμ.symm
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ; simp
      · simp [hρ]
    · simp [hμ, su3SiteTimeReflectSite_involutive L p.1]

theorem su3_native_haar_timeReflect_measurePreserving (M : ℕ) [NeZero M] :
    MeasurePreserving (su3SiteTimeReflectLinks (2 * M))
      ((fourDimensionalNativeLinkHaar SU3Matrix (2 * M) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
      ((fourDimensionalNativeLinkHaar SU3Matrix (2 * M) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) := by
  rw [four_dimensional_native_haar_eq_product_haar_closed SU3Matrix (2 * M)]
  let Coord := FourDimensionalTorusSite (2 * M) × Fin 4
  let h : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  haveI : IsProbabilityMeasure h := inferInstance
  let eFlat : FourDimensionalGroupLinks SU3Matrix (2 * M) ≃ᵐ (Coord → SU3Matrix) :=
    (MeasurableEquiv.curry (FourDimensionalTorusSite (2 * M)) (Fin 4) SU3Matrix).symm
  have heFlat : MeasurePreserving eFlat
      ((fourDimensionalProductLinkHaar SU3Matrix (2 * M) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
      (Measure.pi (fun _ : Coord => h)) := by
    refine ⟨eFlat.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hprod_coe :
        ((fourDimensionalProductLinkHaar SU3Matrix (2 * M) :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
          Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) =
        Measure.pi (fun _ : FourDimensionalTorusSite (2 * M) => Measure.pi (fun _ : Fin 4 => h)) := by
      ext t ht
      simp [fourDimensionalProductLinkHaar, ProbabilityMeasure.pi, h]
    rw [hprod_coe, Measure.map_apply eFlat.measurable (MeasurableSet.univ_pi hs)]
    have hpre :
        eFlat ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun x : FourDimensionalTorusSite (2 * M) =>
            Set.univ.pi (fun μ : Fin 4 => s (x, μ))) := by
      ext links
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h x μ => h (x, μ), fun h ⟨x, μ⟩ => h x μ⟩
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ x : FourDimensionalTorusSite (2 * M),
        (Measure.pi (fun _ : Fin 4 => h)) (Set.univ.pi (fun μ : Fin 4 => s (x, μ))) =
          ∏ μ : Fin 4, h (s (x, μ)) := fun x => Measure.pi_pi _ _
    simp_rw [hinner]
    exact (Fintype.prod_prod_type' (fun x μ => h (s (x, μ)))).symm
  let ePerm : (Coord → SU3Matrix) ≃ᵐ (Coord → SU3Matrix) :=
    { toFun := fun f q => f ((su3ReflectCoordEquiv (2 * M)).symm q)
      invFun := fun f q => f (su3ReflectCoordEquiv (2 * M) q)
      left_inv := fun f => by funext q; simp
      right_inv := fun f => by funext q; simp
      measurable_toFun := measurable_pi_lambda _ fun q => measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun q => measurable_pi_apply _ }
  have hePerm : MeasurePreserving ePerm
      (Measure.pi (fun _ : Coord => h)) (Measure.pi (fun _ : Coord => h)) := by
    have hfun : (⇑ePerm : (Coord → SU3Matrix) → (Coord → SU3Matrix)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Coord => SU3Matrix) (su3ReflectCoordEquiv (2 * M))) := by
      funext f q
      simp only [ePerm, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
        Equiv.piCongrLeft_apply, eq_rec_constant]
      rfl
    exact hfun ▸ measurePreserving_piCongrLeft (fun _ => h) (su3ReflectCoordEquiv (2 * M))
  let invCoordFun : Coord → SU3Matrix → SU3Matrix := fun q u => if q.2 = 0 then u⁻¹ else u
  have hInvCoord : MeasurePreserving (fun f (q : Coord) => invCoordFun q (f q))
      (Measure.pi (fun _ : Coord => h)) (Measure.pi (fun _ : Coord => h)) := by
    refine measurePreserving_pi (fun _ => h) (fun _ => h) fun q => ?_
    by_cases hq : q.2 = 0
    · simp only [invCoordFun, hq, ↓reduceIte]; exact su3OneLinkHaar_inv_mp
    · simp only [invCoordFun, hq, ↓reduceIte]; exact MeasurePreserving.id h
  have hcomp :
      (su3SiteTimeReflectLinks (2 * M)) =
        eFlat.symm ∘ (fun f q => invCoordFun q (f q)) ∘ ePerm ∘ eFlat := by
    funext links x μ
    simp only [Function.comp_apply, eFlat, invCoordFun, MeasurableEquiv.symm_symm]
    rw [MeasurableEquiv.curry_apply]
    by_cases hμ : μ = 0
    · subst hμ
      simp only [su3SiteTimeReflectLinks, ↓reduceIte]
      rfl
    · simp only [su3SiteTimeReflectLinks, hμ, ↓reduceIte]
      dsimp [ePerm, su3ReflectCoordEquiv, MeasurableEquiv.curry]
      simp only [hμ, ↓reduceIte]
      rfl
  rw [hcomp]
  exact heFlat.symm.comp (hInvCoord.comp (hePerm.comp heFlat))

end ReflectionInvariance

section OSGramAdapter

variable (M : ℕ) [NeZero M]

private theorem su3_obs_pair_integrable
    (β : ℝ) (hβ : 0 ≤ β)
    (F G : SU3PosHalfObservable M) :
    Integrable (fun links => F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links))
      ((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) := by
  rcases F.bounded with ⟨C₁, hC₁⟩
  rcases G.bounded with ⟨C₂, hC₂⟩
  have hmeas : Measurable (fun links =>
      F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)) :=
    F.measurable.mul (G.measurable.comp (su3SiteTimeReflectLinks_measurable (2 * M)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max C₁ 0 * max C₂ 0) ?_
  filter_upwards with links
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (le_trans (hC₁ links) (le_max_left C₁ 0))
    (le_trans (hC₂ _) (le_max_left C₂ 0)) (abs_nonneg _) (le_max_right C₁ 0)

/-- Finite-lattice Osterwalder–Seiler reflected Gram bilinear form on
`SU3PosHalfObservable M` under the literal `SU(3)` Wilson probability measure
`su3FiniteWilsonProbability (2 * M) β hβ`. -/
noncomputable def su3SiteHyperplaneOSGramBilin
    (β : ℝ) (hβ : 0 ≤ β) :
    LinearMap.BilinForm ℝ (SU3PosHalfObservable M) :=
  LinearMap.mk₂ ℝ
    (fun F G =>
      ∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
        ∂((su3FiniteWilsonProbability (2 * M) β hβ :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
          Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))))
    (fun F₁ F₂ G => by
      dsimp only
      have h1 := su3_obs_pair_integrable M β hβ F₁ G
      have h2 := su3_obs_pair_integrable M β hβ F₂ G
      have heq : (fun links => (F₁ + F₂).toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)) =
          (fun links => F₁.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links) +
                        F₂.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)) := by
        funext links; simp [add_mul]
      rw [heq, integral_add h1 h2])
    (fun r F G => by
      dsimp only
      have heq : (fun links => (r • F).toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)) =
          (fun links => r * (F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links))) := by
        funext links; simp [mul_assoc]
      rw [heq, integral_const_mul]; rfl)
    (fun F G₁ G₂ => by
      dsimp only
      have h1 := su3_obs_pair_integrable M β hβ F G₁
      have h2 := su3_obs_pair_integrable M β hβ F G₂
      have heq : (fun links => F.toFun links * (G₁ + G₂).toFun (su3SiteTimeReflectLinks (2 * M) links)) =
          (fun links => F.toFun links * G₁.toFun (su3SiteTimeReflectLinks (2 * M) links) +
                        F.toFun links * G₂.toFun (su3SiteTimeReflectLinks (2 * M) links)) := by
        funext links; simp [mul_add]
      rw [heq, integral_add h1 h2])
    (fun r F G => by
      dsimp only
      have heq : (fun links => F.toFun links * (r • G).toFun (su3SiteTimeReflectLinks (2 * M) links)) =
          (fun links => r * (F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links))) := by
        funext links; simp; ring
      rw [heq, integral_const_mul]; rfl)

theorem su3SiteHyperplaneOSGramBilin_symm
    (β : ℝ) (hβ : 0 ≤ β) :
    (su3SiteHyperplaneOSGramBilin M β hβ).IsSymm := by
  refine ⟨fun F G => ?_⟩
  dsimp [su3SiteHyperplaneOSGramBilin]
  let haar : Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)) :=
    ((fourDimensionalNativeLinkHaar SU3Matrix (2 * M) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
  have htilted (A B : SU3PosHalfObservable M) :
      (∫ links, A.toFun links * B.toFun (su3SiteTimeReflectLinks (2 * M) links)
        ∂((su3FiniteWilsonProbability (2 * M) β hβ :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
          Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))) =
      (∫ links, A.toFun links * B.toFun (su3SiteTimeReflectLinks (2 * M) links) *
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
        ∂haar) /
        (∫ links, Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) ∂haar) := by
    change (∫ links, A.toFun links * B.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂(haar.tilted (fun links => -(fourDimensionalClassAction (2 * M) su3ClassCost links β)))) = _
    rw [MeasureTheory.integral_tilted]
    simp only [smul_eq_mul]
    simp_rw [div_mul_eq_mul_div]
    rw [MeasureTheory.integral_div]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun links => ?_)
    ring
  rw [htilted F G, htilted G F]
  congr 1
  have hMP := su3_native_haar_timeReflect_measurePreserving M
  have hcomp :
      (fun links => G.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links) *
        Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))) =
      (fun links =>
        (fun y => F.toFun y * G.toFun (su3SiteTimeReflectLinks (2 * M) y) *
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost y β)))
          (su3SiteTimeReflectLinks (2 * M) links)) := by
    funext links
    dsimp only
    rw [su3SiteTimeReflectLinks_involutive (2 * M) links,
      su3_wilson_weight_timeReflect_invariant M β links]
    ring
  let eΘ : FourDimensionalGroupLinks SU3Matrix (2 * M) ≃ᵐ
      FourDimensionalGroupLinks SU3Matrix (2 * M) :=
    { toFun := su3SiteTimeReflectLinks (2 * M)
      invFun := su3SiteTimeReflectLinks (2 * M)
      left_inv := su3SiteTimeReflectLinks_involutive (2 * M)
      right_inv := su3SiteTimeReflectLinks_involutive (2 * M)
      measurable_toFun := su3SiteTimeReflectLinks_measurable (2 * M)
      measurable_invFun := su3SiteTimeReflectLinks_measurable (2 * M) }
  have hMPe : MeasurePreserving eΘ haar haar := hMP
  rw [hcomp]
  exact (hMPe.integral_comp' (fun y =>
    F.toFun y * G.toFun (su3SiteTimeReflectLinks (2 * M) y) *
      Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost y β)))).symm

/-- Concrete finite-lattice `OSGramData` instance for literal `SU(3)` Wilson
lattice gauge theory on `SU3PosHalfObservable M`. -/
noncomputable def su3SiteHyperplaneOSGramData
    (β : ℝ) (hβ : 0 ≤ β) :
    OSGramData (SU3PosHalfObservable M) where
  gram := su3SiteHyperplaneOSGramBilin M β hβ
  positive := fun F =>
    su3_wilson_site_hyperplane_reflection_positivity M β hβ
      F.toFun F.measurable F.bounded F.supported
  symmetric := su3SiteHyperplaneOSGramBilin_symm M β hβ

/-- Null-quotiented pre-Hilbert space for the finite-torus literal `SU(3)`
Wilson Gibbs measure `su3FiniteWilsonProbability (2 * M) β hβ`. -/
abbrev su3SiteHyperplaneOSPreHilbert (β : ℝ) (hβ : 0 ≤ β) :=
  (su3SiteHyperplaneOSGramData M β hβ).PreHilbert

/-- Canonical Hilbert completion of the finite-torus literal `SU(3)`
site-hyperplane OS quotient. -/
abbrev su3SiteHyperplaneOSHilbert (β : ℝ) (hβ : 0 ≤ β) :=
  (su3SiteHyperplaneOSGramData M β hβ).Hilbert

/-- Finite-lattice OS Cauchy–Schwarz inequality on `su3SiteHyperplaneOSPreHilbert M β hβ`:
`|⟨[F], [G]⟩_OS| ≤ ‖[F]‖_OS * ‖[G]‖_OS`. -/
theorem su3_site_hyperplane_os_gram_cauchy_schwarz
    (β : ℝ) (hβ : 0 ≤ β)
    (F G : SU3PosHalfObservable M) :
    let data := su3SiteHyperplaneOSGramData M β hβ
    letI : InnerProductSpace ℝ data.PreHilbert := data.preHilbertInnerProductSpace
    |@inner ℝ data.PreHilbert _ (Submodule.Quotient.mk F) (Submodule.Quotient.mk G)| ≤
      ‖(Submodule.Quotient.mk F : data.PreHilbert)‖ *
        ‖(Submodule.Quotient.mk G : data.PreHilbert)‖ := by
  let data := su3SiteHyperplaneOSGramData M β hβ
  letI : InnerProductSpace ℝ data.PreHilbert := data.preHilbertInnerProductSpace
  exact abs_real_inner_le_norm (Submodule.Quotient.mk F) (Submodule.Quotient.mk G)

end OSGramAdapter

end RequestProject.YangMills
