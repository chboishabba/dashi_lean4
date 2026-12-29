import Mathlib
import Mathlib.MeasureTheory.Measure.Tilted
import YangMills.FourDimensionalCompactGroupLinks
import YangMills.FourDimensionalCompactGroupHaar
import YangMills.FourDimensionalNativeHaarProductWeld
import YangMills.NativeSU2WilsonNormalizedConnectedReplica

/-!
# Generic Compact-Group Wilson Mayer Core, Disjoint Factorization, and Two-Replica Expansion

This module abstracts the Wilson plaquette observable, Mayer expansion,
coordinate-wise Haar product independence, replica-swap cancellation, and
connected two-replica cluster identity over any compact Hausdorff second-countable
Borel topological group `G` equipped with a continuous real class cost
`cost : G → ℝ` satisfying `0 ≤ cost g ∧ cost g ≤ 2`, reusing the pure
`Finset (NativePlaquetteIndex L)` combinatorics already verified in
`NativeSU2WilsonClusterDecay` and `NativeSU2WilsonNormalizedConnectedReplica`.

## Source attribution

- Wilson lattice gauge action and plaquette observable:
  K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974), 2445–2459,
  DOI: `10.1103/PhysRevD.10.2445`.
- Lattice Gibbs measure and cluster/polymer expansion framework:
  K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys.
  110 (1978), 440–471, DOI: `10.1016/0003-4916(78)90039-8`.
- The `CompactGroupWilsonModel` abstraction, product-Haar coordinate independence,
  and two-replica cancellation proofs are DASHI formalizations preserving the
  exact `FourDimensionalGroupLinks` / `fourDimensionalProductLinkHaar` carrier.
-/

namespace RequestProject.YangMills

open MeasureTheory
open ProbabilityTheory
open Classical

noncomputable section

/-- Bundled compact-group 4D lattice Wilson gauge model with bounded continuous cost in `[0, 2]`. -/
structure CompactGroupWilsonModel where
  G : Type
  [group : Group G]
  [topologicalSpace : TopologicalSpace G]
  [isTopologicalGroup : IsTopologicalGroup G]
  [compactSpace : CompactSpace G]
  [t2Space : T2Space G]
  [measurableSpace : MeasurableSpace G]
  [borelSpace : BorelSpace G]
  [secondCountable : SecondCountableTopology G]
  cost : G → ℝ
  cost_continuous : Continuous cost
  cost_bounds : ∀ g : G, 0 ≤ cost g ∧ cost g ≤ 2

attribute [instance]
  CompactGroupWilsonModel.group
  CompactGroupWilsonModel.topologicalSpace
  CompactGroupWilsonModel.isTopologicalGroup
  CompactGroupWilsonModel.compactSpace
  CompactGroupWilsonModel.t2Space
  CompactGroupWilsonModel.measurableSpace
  CompactGroupWilsonModel.borelSpace
  CompactGroupWilsonModel.secondCountable

namespace CompactGroupWilsonModel

variable (M : CompactGroupWilsonModel)

abbrev Links (L : ℕ) := FourDimensionalGroupLinks M.G L

def defaultLinks (L : ℕ) : M.Links L := fun _ _ => (1 : M.G)

/-- Single-link normalized Haar probability measure. -/
def oneLinkHaar : ProbabilityMeasure M.G :=
  compactGroupNativeHaar M.G

/-- Nested product Haar probability measure on `M.Links L`. -/
def productLinkHaar (L : ℕ) [NeZero L] : ProbabilityMeasure (M.Links L) :=
  fourDimensionalProductLinkHaar M.G L

/-- Whole-link Haar probability measure equal to `productLinkHaar` by uniqueness. -/
theorem nativeLinkHaar_eq_productLinkHaar (L : ℕ) [NeZero L] :
    ((fourDimensionalNativeLinkHaar M.G L : ProbabilityMeasure (M.Links L)) :
        Measure (M.Links L)) =
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)) :=
  four_dimensional_native_haar_eq_product_haar_closed M.G L

theorem productLinkHaar_coordinate_iIndep (L : ℕ) [NeZero L] :
    iIndepFun
      (fun z : NativeTorusSite L × Fin 4 =>
        fun links : M.Links L => links z.1 z.2)
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)) := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  let h : Measure M.G := ((M.oneLinkHaar : ProbabilityMeasure M.G) : Measure M.G)
  let f : (NativeTorusSite L × Fin 4) → M.Links L → M.G :=
    fun z links => links z.1 z.2
  apply (iIndepFun_iff_map_fun_eq_pi_map (μ := μ) (f := f)
    (fun z => by
      have h1 : Measurable (fun links : M.Links L => links z.1) := measurable_pi_apply z.1
      have h2 : Measurable (fun v : Fin 4 → M.G => v z.2) := measurable_pi_apply z.2
      exact (h2.comp h1).aemeasurable)).2
  have hMarg : ∀ z : NativeTorusSite L × Fin 4, μ.map (f z) = h := by
    intro z
    change Measure.map (fun links => links z.1 z.2)
      (Measure.pi (fun _ : NativeTorusSite L => Measure.pi (fun _ : Fin 4 => h))) = h
    change Measure.map
      ((fun x : Fin 4 → M.G => x z.2) ∘ (fun links : M.Links L => links z.1)) _ = h
    rw [← Measure.map_map (measurable_pi_apply z.2) (measurable_pi_apply z.1)]
    rw [(measurePreserving_eval
      (fun _ : NativeTorusSite L => Measure.pi (fun _ : Fin 4 => h)) z.1).map_eq]
    rw [(measurePreserving_eval (fun _ : Fin 4 => h) z.2).map_eq]
  have hMargFun : (fun z => μ.map (f z)) = fun _ => h := funext hMarg
  rw [hMargFun]
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply_of_aemeasurable]
  · have hpre :
        (fun ω i => f i ω) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun x => Set.univ.pi (fun ν => s (x, ν))) := by
      ext links
      simp [f]
    rw [hpre]
    change (Measure.pi (fun _ : NativeTorusSite L => Measure.pi (fun _ : Fin 4 => h)))
      (Set.univ.pi (fun x => Set.univ.pi (fun ν => s (x, ν)))) = _
    rw [Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  · exact aemeasurable_pi_lambda _ (fun z => by
      have h1 : Measurable (fun links : M.Links L => links z.1) := measurable_pi_apply z.1
      have h2 : Measurable (fun v : Fin 4 → M.G => v z.2) := measurable_pi_apply z.2
      exact (h2.comp h1).aemeasurable)
  · exact .univ_pi hs

/-- Single-plaquette Wilson cost observable on `M.Links L`. -/
def plaquetteObservable {L : ℕ} (p : NativePlaquetteIndex L) : M.Links L → ℝ :=
  fun links => M.cost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)

@[fun_prop]
theorem plaquetteObservable_continuous {L : ℕ} (p : NativePlaquetteIndex L) :
    Continuous (M.plaquetteObservable p) := by
  unfold plaquetteObservable fourDimensionalPlaquette fourDimensionalShift
  refine M.cost_continuous.comp ?_
  have hlink : ∀ x μ, Continuous (fun links : M.Links L => links x μ) :=
    fun x μ => (continuous_apply μ).comp (continuous_apply x)
  exact (((hlink p.1 p.2.1).mul (hlink (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2)).mul
    (hlink (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1).inv).mul
      (hlink p.1 p.2.2).inv

theorem plaquetteObservable_bounds {L : ℕ} (p : NativePlaquetteIndex L) (links : M.Links L) :
    0 ≤ M.plaquetteObservable p links ∧ M.plaquetteObservable p links ≤ 2 :=
  M.cost_bounds _

/-- Plaquette observable packaged as a `BoundedContinuousFunction`. -/
def plaquetteObservableBCF {L : ℕ} (p : NativePlaquetteIndex L) :
    BoundedContinuousFunction (M.Links L) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨M.plaquetteObservable p, M.plaquetteObservable_continuous p⟩

theorem plaquetteObservable_congr_of_agree_on_support {L : ℕ}
    (p : NativePlaquetteIndex L) (links₁ links₂ : M.Links L)
    (h : ∀ x μ, (x, μ) ∈ nativePlaquetteSupport p → links₁ x μ = links₂ x μ) :
    M.plaquetteObservable p links₁ = M.plaquetteObservable p links₂ := by
  unfold plaquetteObservable fourDimensionalPlaquette fourDimensionalShift
  have h1 : links₁ p.1 p.2.1 = links₂ p.1 p.2.1 :=
    h _ _ (by simp [nativePlaquetteSupport])
  have h2 : links₁ (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2 =
      links₂ (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2 :=
    h _ _ (by simp [nativePlaquetteSupport])
  have h3 : links₁ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1 =
      links₂ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1 :=
    h _ _ (by simp [nativePlaquetteSupport])
  have h4 : links₁ p.1 p.2.2 = links₂ p.1 p.2.2 :=
    h _ _ (by simp [nativePlaquetteSupport])
  rw [h1, h2, h3, h4]

def plaquetteActivity (L : ℕ) (β : ℝ) (p : NativePlaquetteIndex L)
    (links : M.Links L) : ℝ :=
  Real.exp (-(β * M.plaquetteObservable p links))

def mayerActivity (L : ℕ) (β : ℝ) (p : NativePlaquetteIndex L)
    (links : M.Links L) : ℝ :=
  M.plaquetteActivity L β p links - 1

theorem plaquetteActivity_congr_of_agree_on_support {L : ℕ} (β : ℝ)
    (p : NativePlaquetteIndex L) (links₁ links₂ : M.Links L)
    (h : ∀ x μ, (x, μ) ∈ nativePlaquetteSupport p → links₁ x μ = links₂ x μ) :
    M.plaquetteActivity L β p links₁ = M.plaquetteActivity L β p links₂ := by
  unfold plaquetteActivity
  rw [M.plaquetteObservable_congr_of_agree_on_support p links₁ links₂ h]

theorem mayer_product_congr_of_agree_on_support {L : ℕ} (β : ℝ)
    (S : Finset (NativePlaquetteIndex L)) (links₁ links₂ : M.Links L)
    (h : ∀ x μ, (x, μ) ∈ S.biUnion nativePlaquetteSupport → links₁ x μ = links₂ x μ) :
    (∏ p ∈ S, M.mayerActivity L β p links₁) =
      ∏ p ∈ S, M.mayerActivity L β p links₂ := by
  apply Finset.prod_congr rfl
  intro p hp
  unfold mayerActivity
  rw [M.plaquetteActivity_congr_of_agree_on_support β p links₁ links₂
    (fun x μ hxp => h x μ (Finset.mem_biUnion.mpr ⟨p, hp, hxp⟩))]

private lemma abs_exp_sub_one_le_exp_abs (t : ℝ) :
    |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.one_le_exp ht])]
  · rw [abs_of_neg ht, abs_of_nonpos (by linarith [Real.exp_lt_one_iff.mpr ht])]
    have h1 := Real.add_one_le_exp t
    have h2 := Real.add_one_le_exp (-t)
    linarith

theorem mayer_activity_abs_le (L : ℕ) (β : ℝ)
    (p : NativePlaquetteIndex L) (links : M.Links L) :
    |M.mayerActivity L β p links| ≤ Real.exp (|β| * 2) - 1 := by
  unfold mayerActivity plaquetteActivity
  refine le_trans (abs_exp_sub_one_le_exp_abs _) ?_
  have hc := M.plaquetteObservable_bounds p links
  have harg : |-(β * M.plaquetteObservable p links)| ≤ |β| * 2 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_left hc.2 (abs_nonneg β)
  have he := Real.exp_le_exp.mpr harg
  linarith

theorem mayer_product_abs_le (L : ℕ) (β : ℝ)
    (S : Finset (NativePlaquetteIndex L)) (links : M.Links L) :
    |∏ p ∈ S, M.mayerActivity L β p links| ≤ (Real.exp (|β| * 2) - 1) ^ S.card := by
  rw [Finset.abs_prod]
  calc
    ∏ p ∈ S, |M.mayerActivity L β p links| ≤
        ∏ _p ∈ S, (Real.exp (|β| * 2) - 1) := by
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        (fun p _ => M.mayer_activity_abs_le L β p links)
    _ = (Real.exp (|β| * 2) - 1) ^ S.card := by rw [Finset.prod_const]

/-- Unnormalized Wilson Boltzmann weight `exp(-S_L(links, β))`. -/
def weight (L : ℕ) [NeZero L] (β : ℝ) (links : M.Links L) : ℝ :=
  Real.exp (-(fourDimensionalClassAction L M.cost links β))

theorem weight_pos (L : ℕ) [NeZero L] (β : ℝ) (links : M.Links L) :
    0 < M.weight L β links :=
  Real.exp_pos _

theorem weight_bounded (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) (links : M.Links L) :
    0 < M.weight L β links ∧ M.weight L β links ≤ 1 := by
  refine ⟨M.weight_pos L β links, ?_⟩
  rw [weight, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr
    (four_dimensional_class_action_bounds L M.cost M.cost_bounds links β hβ).1)

@[fun_prop]
theorem weight_measurable (L : ℕ) [NeZero L] (β : ℝ) :
    Measurable (M.weight L β) := by
  unfold weight fourDimensionalClassAction
  refine Real.continuous_exp.measurable.comp (Measurable.neg (measurable_const.mul ?_))
  refine Finset.measurable_sum (fourDimensionalPlaquetteSet L) fun p _ => ?_
  exact (M.plaquetteObservable_continuous p).measurable

theorem weight_integrable (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (M.weight L β)
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)) := by
  refine Integrable.of_bound (M.weight_measurable L β).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun links => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (M.weight_pos L β links)]
  exact (M.weight_bounded L β hβ links).2

theorem weight_eq_plaquette_activity_product (L : ℕ) [NeZero L] (β : ℝ)
    (links : M.Links L) :
    M.weight L β links =
      ∏ p ∈ nativePlaquetteSet L, M.plaquetteActivity L β p links := by
  unfold weight fourDimensionalClassAction plaquetteActivity plaquetteObservable
  rw [← Real.exp_sum]
  congr 1
  change -(β * ∑ p ∈ nativePlaquetteSet L,
    M.cost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) = _
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

theorem weight_eq_mayer_subset_sum (L : ℕ) [NeZero L] (β : ℝ)
    (links : M.Links L) :
    M.weight L β links =
      ∑ S ∈ (nativePlaquetteSet L).powerset,
        ∏ p ∈ S, M.mayerActivity L β p links := by
  rw [M.weight_eq_plaquette_activity_product]
  have hfac : ∀ p ∈ nativePlaquetteSet L,
      M.plaquetteActivity L β p links = M.mayerActivity L β p links + 1 := fun p _ => by
    unfold mayerActivity
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_const_one, mul_one]

/-- Wilson partition function `Z_L(β)`. -/
def partition (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∫ links : M.Links L, M.weight L β links ∂
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))

theorem partition_pos (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    0 < M.partition L β := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hSupport : Function.support (M.weight L β) = Set.univ := by
    ext links
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (M.weight_pos L β links).ne'
  unfold partition
  rw [integral_pos_iff_support_of_nonneg (fun links => (M.weight_pos L β links).le)
    (M.weight_integrable L β hβ), hSupport]
  simp

def normalizedExpectation (L : ℕ) [NeZero L] (β : ℝ) (observable : M.Links L → ℝ) : ℝ :=
  (∫ links : M.Links L, M.weight L β links * observable links ∂
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) /
    M.partition L β

/-- Normalized finite-volume Wilson Gibbs probability measure on `M.Links L`. -/
def gibbsProbability (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    ProbabilityMeasure (M.Links L) :=
  ⟨((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).tilted
      (fun links => -(fourDimensionalClassAction L M.cost links β)),
    by
      haveI : NeZero ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) :
          Measure (M.Links L)) := inferInstance
      exact MeasureTheory.isProbabilityMeasure_tilted (M.weight_integrable L β hβ)⟩

theorem gibbsProbability_eq_nativeTilted (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    (M.gibbsProbability L β hβ : Measure (M.Links L)) =
      ((fourDimensionalNativeLinkHaar M.G L : ProbabilityMeasure (M.Links L)) :
        Measure (M.Links L)).tilted
        (fun links => -(fourDimensionalClassAction L M.cost links β)) := by
  change ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).tilted
      (fun links => -(fourDimensionalClassAction L M.cost links β)) = _
  rw [M.nativeLinkHaar_eq_productLinkHaar L]

theorem gibbs_expectation_eq_ratio (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (observable : M.Links L → ℝ) :
    (∫ links : M.Links L, observable links
      ∂((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) =
      M.normalizedExpectation L β observable := by
  change (∫ links : M.Links L, observable links
    ∂(((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).tilted
        (fun links => -(fourDimensionalClassAction L M.cost links β)))) = _
  rw [MeasureTheory.integral_tilted]
  simp only [smul_eq_mul]
  simp_rw [div_mul_eq_mul_div]
  rw [MeasureTheory.integral_div]
  rfl

def probabilityCovariance (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (M.Links L) ℝ) : ℝ :=
  (∫ links : M.Links L, (f * g) links
    ∂((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) -
    (∫ links : M.Links L, f links
      ∂((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) *
    (∫ links : M.Links L, g links
      ∂((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))

theorem probability_covariance_eq_normalized (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (M.Links L) ℝ) :
    M.probabilityCovariance L β hβ f g =
      M.normalizedExpectation L β (fun links => f links * g links) -
        M.normalizedExpectation L β f * M.normalizedExpectation L β g := by
  unfold probabilityCovariance
  rw [M.gibbs_expectation_eq_ratio L β hβ (fun links => (f * g) links),
    M.gibbs_expectation_eq_ratio L β hβ f,
    M.gibbs_expectation_eq_ratio L β hβ g]
  rfl

/-! ### Disjoint-support Haar factorization -/

def linkRestriction {L : ℕ} (A : Finset (NativeTorusSite L × Fin 4)) :
    M.Links L → (A → M.G) :=
  fun links z => links z.1.1 z.1.2

def linkExtension {L : ℕ} (A : Finset (NativeTorusSite L × Fin 4))
    (u : A → M.G) : M.Links L :=
  fun x μ => if h : (x, μ) ∈ A then u ⟨(x, μ), h⟩ else M.defaultLinks L x μ

theorem linkRestriction_measurable {L : ℕ} (A : Finset (NativeTorusSite L × Fin 4)) :
    Measurable (M.linkRestriction A) := by
  apply measurable_pi_iff.mpr
  intro z
  exact (measurable_pi_apply z.1.2).comp (measurable_pi_apply z.1.1)

theorem linkExtension_measurable {L : ℕ} (A : Finset (NativeTorusSite L × Fin 4)) :
    Measurable (M.linkExtension A) := by
  unfold linkExtension
  apply measurable_pi_lambda
  intro x
  apply measurable_pi_lambda
  intro μ
  by_cases h : (x, μ) ∈ A
  · simp only [dif_pos h]
    exact measurable_pi_apply _
  · simp [h]

theorem disjoint_support_integral_mul_of_agree {L : ℕ} [NeZero L]
    (A B : Finset (NativeTorusSite L × Fin 4)) (hAB : Disjoint A B)
    (f g : M.Links L → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfa : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) → f u = f v)
    (hgb : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) → g u = g v)
    (hfi : Integrable f
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))
    (hgi : Integrable g
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) :
    (∫ links : M.Links L, f links * g links ∂
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) =
      (∫ links : M.Links L, f links ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) *
      (∫ links : M.Links L, g links ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  let X : M.Links L → (A → M.G) := M.linkRestriction A
  let Y : M.Links L → (B → M.G) := M.linkRestriction B
  have hIndepRaw : IndepFun X Y μ := by
    apply (M.productLinkHaar_coordinate_iIndep L).indepFun_finset A B hAB
    intro z
    fun_prop
  let F : (A → M.G) → ℝ := fun u => f (M.linkExtension A u)
  let G : (B → M.G) → ℝ := fun u => g (M.linkExtension B u)
  have hF : Measurable F := hf.comp (M.linkExtension_measurable A)
  have hG : Measurable G := hg.comp (M.linkExtension_measurable B)
  have hIndep : IndepFun (F ∘ X) (G ∘ Y) μ := hIndepRaw.comp hF hG
  have hFX : F ∘ X = f := by
    funext links
    apply hfa
    intro z hz
    simp [X, linkExtension, linkRestriction, hz]
  have hGY : G ∘ Y = g := by
    funext links
    apply hgb
    intro z hz
    simp [Y, linkExtension, linkRestriction, hz]
  have hFXi : Integrable (F ∘ X) μ := by rw [hFX]; exact hfi
  have hGYi : Integrable (G ∘ Y) μ := by rw [hGY]; exact hgi
  have hFactor := hIndep.integral_fun_mul_eq_mul_integral
    hFXi.aestronglyMeasurable hGYi.aestronglyMeasurable
  rw [hFX, hGY] at hFactor
  simpa [μ] using hFactor

theorem replica_pair_local_outside_integral_factorizes {L : ℕ} [NeZero L]
    (A B : Finset (NativeTorusSite L × Fin 4)) (hAB : Disjoint A B)
    (f₁ g₁ f₂ g₂ : M.Links L → ℝ)
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁)
    (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (hfa₁ : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) → f₁ u = f₁ v)
    (hgb₁ : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) → g₁ u = g₁ v)
    (hfa₂ : ∀ u v, (∀ z ∈ A, u z.1 z.2 = v z.1 z.2) → f₂ u = f₂ v)
    (hgb₂ : ∀ u v, (∀ z ∈ B, u z.1 z.2 = v z.1 z.2) → g₂ u = g₂ v)
    (hfi₁ : Integrable f₁
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))
    (hgi₁ : Integrable g₁
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))
    (hfi₂ : Integrable f₂
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))
    (hgi₂ : Integrable g₂
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) :
    (∫ uv : M.Links L × M.Links L, (f₁ uv.1 * f₂ uv.2) * (g₁ uv.1 * g₂ uv.2) ∂
      (((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).prod
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))) =
      (∫ x : M.Links L, f₁ x ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) *
      (∫ x : M.Links L, g₁ x ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) *
      (∫ x : M.Links L, f₂ x ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) *
      (∫ x : M.Links L, g₂ x ∂
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hsplit₁ := M.disjoint_support_integral_mul_of_agree A B hAB f₁ g₁ hf₁ hg₁ hfa₁ hgb₁ hfi₁ hgi₁
  have hsplit₂ := M.disjoint_support_integral_mul_of_agree A B hAB f₂ g₂ hf₂ hg₂ hfa₂ hgb₂ hfi₂ hgi₂
  calc
    (∫ uv : M.Links L × M.Links L, (f₁ uv.1 * f₂ uv.2) * (g₁ uv.1 * g₂ uv.2) ∂μ.prod μ) =
        ∫ uv : M.Links L × M.Links L, (f₁ uv.1 * g₁ uv.1) * (f₂ uv.2 * g₂ uv.2) ∂μ.prod μ := by
      congr 1; funext uv; ring
    _ = (∫ x : M.Links L, f₁ x * g₁ x ∂μ) * (∫ x : M.Links L, f₂ x * g₂ x ∂μ) :=
      integral_prod_mul (fun x => f₁ x * g₁ x) (fun x => f₂ x * g₂ x)
    _ = (∫ x : M.Links L, f₁ x ∂μ) * (∫ x : M.Links L, g₁ x ∂μ) *
        (∫ x : M.Links L, f₂ x ∂μ) * (∫ x : M.Links L, g₂ x ∂μ) := by
      rw [hsplit₁, hsplit₂]; ring

/-! ### Replica swap and connected two-replica Mayer expansion -/

def linksSwap {L : ℕ} (S_set : Finset (NativeTorusSite L × Fin 4)) :
    M.Links L × M.Links L → M.Links L × M.Links L :=
  fun uv =>
    (fun x μ => if (x, μ) ∈ S_set then uv.2 x μ else uv.1 x μ,
     fun x μ => if (x, μ) ∈ S_set then uv.1 x μ else uv.2 x μ)

theorem linksSwap_involutive {L : ℕ} (S_set : Finset (NativeTorusSite L × Fin 4)) :
    Function.Involutive (M.linksSwap S_set) := by
  intro ⟨u, v⟩
  ext x μ <;> simp [linksSwap] <;> split_ifs <;> rfl

@[fun_prop]
theorem linksSwap_measurable {L : ℕ} (S_set : Finset (NativeTorusSite L × Fin 4)) :
    Measurable (M.linksSwap S_set) := by
  unfold linksSwap
  apply Measurable.prodMk <;>
    · refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
      by_cases h : (x, μ) ∈ S_set
      · simp only [h, ↓reduceIte]; fun_prop
      · simp only [h, ↓reduceIte]; fun_prop

private def uncurryEquiv (L : ℕ) : M.Links L ≃ᵐ (NativeTorusSite L × Fin 4 → M.G) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl
  measurable_toFun := by
    refine measurable_pi_lambda _ fun ⟨x, μ⟩ => ?_
    exact (measurable_pi_apply μ).comp (measurable_pi_apply x)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact measurable_pi_apply (x, μ)

private theorem uncurryEquiv_measurePreserving (L : ℕ) [NeZero L] :
    MeasurePreserving (M.uncurryEquiv L)
      ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
      (Measure.pi fun _ : NativeTorusSite L × Fin 4 =>
        ((M.oneLinkHaar : ProbabilityMeasure M.G) : Measure M.G)) := by
  let h : Measure M.G := (M.oneLinkHaar : ProbabilityMeasure M.G)
  refine ⟨(M.uncurryEquiv L).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [(M.uncurryEquiv L).map_apply]
  have hpre :
      (M.uncurryEquiv L) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun x => Set.univ.pi (fun ν => s (x, ν))) := by
    ext links
    simp [uncurryEquiv]
  rw [hpre]
  change (Measure.pi (fun _ : NativeTorusSite L => Measure.pi (fun _ : Fin 4 => h)))
      (Set.univ.pi (fun x => Set.univ.pi (fun ν => s (x, ν)))) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : NativeTorusSite L × Fin 4 => h (s p))).symm

private theorem measurePreserving_swap_mid
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ1 : Measure α) (μ2 : Measure β) [SigmaFinite μ1] [SigmaFinite μ2] :
    MeasurePreserving
      (fun x : (α × β) × (α × β) => ((x.2.1, x.1.2), (x.1.1, x.2.2)))
      ((μ1.prod μ2).prod (μ1.prod μ2))
      ((μ1.prod μ2).prod (μ1.prod μ2)) := by
  have h1 := measurePreserving_prodAssoc μ1 μ2 (μ1.prod μ2)
  have h2 := (MeasurePreserving.id μ1).prod (Measure.measurePreserving_swap (μ := μ2) (ν := μ1.prod μ2))
  have h3 := (MeasurePreserving.id μ1).prod (measurePreserving_prodAssoc μ1 μ2 μ2)
  have h4 := (measurePreserving_prodAssoc μ1 μ1 (μ2.prod μ2)).symm
  have h5 := (Measure.measurePreserving_swap (μ := μ1) (ν := μ1)).prod (MeasurePreserving.id (μ2.prod μ2))
  have h6 := measurePreserving_prodAssoc μ1 μ1 (μ2.prod μ2)
  have h7 := (MeasurePreserving.id μ1).prod (measurePreserving_prodAssoc μ1 μ2 μ2).symm
  have h8 := (MeasurePreserving.id μ1).prod (Measure.measurePreserving_swap (μ := μ1.prod μ2) (ν := μ2))
  have h9 := (measurePreserving_prodAssoc μ1 μ2 (μ1.prod μ2)).symm
  exact h9.comp (h8.comp (h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))))))

theorem linksSwap_measurePreserving {L : ℕ} [NeZero L]
    (S_set : Finset (NativeTorusSite L × Fin 4)) :
    MeasurePreserving (M.linksSwap S_set)
      (((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).prod
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))
      (((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).prod
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) := by
  let h : Measure M.G := (M.oneLinkHaar : ProbabilityMeasure M.G)
  let unc := M.uncurryEquiv L
  have hUnc : MeasurePreserving (unc.prodCongr unc)
      (((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).prod
        ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))
      ((Measure.pi fun _ : NativeTorusSite L × Fin 4 =>
        ((M.oneLinkHaar : ProbabilityMeasure M.G) : Measure M.G)).prod
        (Measure.pi fun _ : NativeTorusSite L × Fin 4 =>
          ((M.oneLinkHaar : ProbabilityMeasure M.G) : Measure M.G))) :=
    (M.uncurryEquiv_measurePreserving L).prod (M.uncurryEquiv_measurePreserving L)
  have hUncSymm :=
    (M.uncurryEquiv_measurePreserving L).symm.prod (M.uncurryEquiv_measurePreserving L).symm
  let p : NativeTorusSite L × Fin 4 → Prop := fun e => (e ∈ S_set)
  have hSplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : NativeTorusSite L × Fin 4 => h) p
  have hEqvProd := hSplit.prod hSplit
  have hEqvProdSymm := hSplit.symm.prod hSplit.symm
  have hMid := measurePreserving_swap_mid
    (@Measure.pi (Subtype p) (fun _ => M.G) (Subtype.fintype p) _ (fun _ => h))
    (Measure.pi fun _ : {i // ¬ p i} => h)
  exact hUncSymm.comp (hEqvProdSymm.comp (hMid.comp (hEqvProd.comp hUnc)))

def replicaMayerIntegrand {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (uv : M.Links L × M.Links L) : ℝ :=
  ((M.plaquetteObservableBCF p) uv.1 - (M.plaquetteObservableBCF p) uv.2) *
    ((M.plaquetteObservableBCF q) uv.1 - (M.plaquetteObservableBCF q) uv.2) *
    (∏ r ∈ Su, M.mayerActivity L β r uv.1) *
    (∏ r ∈ Sv, M.mayerActivity L β r uv.2)

def replicaHaarPairMeasure {L : ℕ} [NeZero L] : Measure (M.Links L × M.Links L) :=
  (((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).prod
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)))

theorem replica_observable_swap {L : ℕ} [NeZero L]
    (p q : NativePlaquetteIndex L) (C : Finset (NativePlaquetteIndex L))
    (hpC : p ∈ C)
    (hqd : Disjoint (nativePlaquetteSupport q) (nativeReplicaLinkSupport C))
    (uv : M.Links L × M.Links L) :
    ((M.plaquetteObservableBCF p) (M.linksSwap (nativeReplicaLinkSupport C) uv).1 -
      (M.plaquetteObservableBCF p) (M.linksSwap (nativeReplicaLinkSupport C) uv).2) =
      -((M.plaquetteObservableBCF p) uv.1 - (M.plaquetteObservableBCF p) uv.2) ∧
    ((M.plaquetteObservableBCF q) (M.linksSwap (nativeReplicaLinkSupport C) uv).1 -
      (M.plaquetteObservableBCF q) (M.linksSwap (nativeReplicaLinkSupport C) uv).2) =
      ((M.plaquetteObservableBCF q) uv.1 - (M.plaquetteObservableBCF q) uv.2) := by
  have hp1 : (M.plaquetteObservableBCF p)
      (M.linksSwap (nativeReplicaLinkSupport C) uv).1 =
      (M.plaquetteObservableBCF p) uv.2 := by
    apply M.plaquetteObservable_congr_of_agree_on_support p
    intro x μ hxp
    have hm : (x, μ) ∈ nativeReplicaLinkSupport C := Finset.mem_biUnion.mpr ⟨p, hpC, hxp⟩
    simp [linksSwap, hm]
  have hp2 : (M.plaquetteObservableBCF p)
      (M.linksSwap (nativeReplicaLinkSupport C) uv).2 =
      (M.plaquetteObservableBCF p) uv.1 := by
    apply M.plaquetteObservable_congr_of_agree_on_support p
    intro x μ hxp
    have hm : (x, μ) ∈ nativeReplicaLinkSupport C := Finset.mem_biUnion.mpr ⟨p, hpC, hxp⟩
    simp [linksSwap, hm]
  have hq1 : (M.plaquetteObservableBCF q)
      (M.linksSwap (nativeReplicaLinkSupport C) uv).1 =
      (M.plaquetteObservableBCF q) uv.1 := by
    apply M.plaquetteObservable_congr_of_agree_on_support q
    intro x μ hq
    have hnot : (x, μ) ∉ nativeReplicaLinkSupport C := fun hm => Finset.disjoint_left.mp hqd hq hm
    simp [linksSwap, hnot]
  have hq2 : (M.plaquetteObservableBCF q)
      (M.linksSwap (nativeReplicaLinkSupport C) uv).2 =
      (M.plaquetteObservableBCF q) uv.2 := by
    apply M.plaquetteObservable_congr_of_agree_on_support q
    intro x μ hq
    have hnot : (x, μ) ∉ nativeReplicaLinkSupport C := fun hm => Finset.disjoint_left.mp hqd hq hm
    simp [linksSwap, hnot]
  constructor
  · rw [hp1, hp2]; ring
  · rw [hq1, hq2]

theorem replica_mayer_product_swap {L : ℕ} [NeZero L] (β : ℝ)
    (Su Sv C T : Finset (NativePlaquetteIndex L))
    (hSu : Su ⊆ T) (hSv : Sv ⊆ T)
    (hCcomponent : ∀ r ∈ T, r ∉ C →
      Disjoint (nativePlaquetteSupport r) (nativeReplicaLinkSupport C))
    (uv : M.Links L × M.Links L) :
    (∏ r ∈ (nativeReplicaComponentSwap Su Sv C).1,
        M.mayerActivity L β r (M.linksSwap (nativeReplicaLinkSupport C) uv).1) *
      (∏ r ∈ (nativeReplicaComponentSwap Su Sv C).2,
        M.mayerActivity L β r (M.linksSwap (nativeReplicaLinkSupport C) uv).2) =
    (∏ r ∈ Su, M.mayerActivity L β r uv.1) * (∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
  have hpartS : ∀ S : Finset (NativePlaquetteIndex L), (S \ C) ∪ (S ∩ C) = S := fun S => by
    ext r; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdisjS : ∀ S : Finset (NativePlaquetteIndex L), Disjoint (S \ C) (S ∩ C) := fun S => by
    rw [Finset.disjoint_left]; intro r h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have houtside : ∀ S : Finset (NativePlaquetteIndex L), S ⊆ T →
      (∏ r ∈ S \ C, M.mayerActivity L β r
        (M.linksSwap (nativeReplicaLinkSupport C) uv).1) =
      ∏ r ∈ S \ C, M.mayerActivity L β r uv.1 := fun S hS => by
    apply M.mayer_product_congr_of_agree_on_support β (S \ C)
    intro x μ hxm
    obtain ⟨r, hrS, hxr⟩ := Finset.mem_biUnion.mp hxm
    have hdis := hCcomponent r (hS (Finset.mem_sdiff.mp hrS).1) (Finset.mem_sdiff.mp hrS).2
    have hnot : (x, μ) ∉ nativeReplicaLinkSupport C := fun hm => Finset.disjoint_left.mp hdis hxr hm
    simp [linksSwap, hnot]
  have houtside' : ∀ S : Finset (NativePlaquetteIndex L), S ⊆ T →
      (∏ r ∈ S \ C, M.mayerActivity L β r
        (M.linksSwap (nativeReplicaLinkSupport C) uv).2) =
      ∏ r ∈ S \ C, M.mayerActivity L β r uv.2 := fun S hS => by
    apply M.mayer_product_congr_of_agree_on_support β (S \ C)
    intro x μ hxm
    obtain ⟨r, hrS, hxr⟩ := Finset.mem_biUnion.mp hxm
    have hdis := hCcomponent r (hS (Finset.mem_sdiff.mp hrS).1) (Finset.mem_sdiff.mp hrS).2
    have hnot : (x, μ) ∉ nativeReplicaLinkSupport C := fun hm => Finset.disjoint_left.mp hdis hxr hm
    simp [linksSwap, hnot]
  have hinswap : ∀ S : Finset (NativePlaquetteIndex L),
      (∏ r ∈ S ∩ C, M.mayerActivity L β r
        (M.linksSwap (nativeReplicaLinkSupport C) uv).1) =
      ∏ r ∈ S ∩ C, M.mayerActivity L β r uv.2 := fun S => by
    apply M.mayer_product_congr_of_agree_on_support β (S ∩ C)
    intro x μ hxm
    obtain ⟨r, hrS, hxr⟩ := Finset.mem_biUnion.mp hxm
    have hm : (x, μ) ∈ nativeReplicaLinkSupport C :=
      Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hrS).2, hxr⟩
    simp [linksSwap, hm]
  have hinswap' : ∀ S : Finset (NativePlaquetteIndex L),
      (∏ r ∈ S ∩ C, M.mayerActivity L β r
        (M.linksSwap (nativeReplicaLinkSupport C) uv).2) =
      ∏ r ∈ S ∩ C, M.mayerActivity L β r uv.1 := fun S => by
    apply M.mayer_product_congr_of_agree_on_support β (S ∩ C)
    intro x μ hxm
    obtain ⟨r, hrS, hxr⟩ := Finset.mem_biUnion.mp hxm
    have hm : (x, μ) ∈ nativeReplicaLinkSupport C :=
      Finset.mem_biUnion.mpr ⟨r, (Finset.mem_inter.mp hrS).2, hxr⟩
    simp [linksSwap, hm]
  rw [show (nativeReplicaComponentSwap Su Sv C).1 = (Su \ C) ∪ (Sv ∩ C) by rfl,
    show (nativeReplicaComponentSwap Su Sv C).2 = (Sv \ C) ∪ (Su ∩ C) by rfl]
  rw [Finset.prod_union (by rw [Finset.disjoint_left]; intro r h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
  rw [Finset.prod_union (by rw [Finset.disjoint_left]; intro r h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
  rw [houtside Su hSu, hinswap Sv, houtside' Sv hSv, hinswap' Su]
  have hSuProd : (∏ r ∈ Su \ C, M.mayerActivity L β r uv.1) *
      (∏ r ∈ Su ∩ C, M.mayerActivity L β r uv.1) = ∏ r ∈ Su, M.mayerActivity L β r uv.1 := by
    rw [← Finset.prod_union (hdisjS Su), hpartS Su]
  have hSvProd : (∏ r ∈ Sv \ C, M.mayerActivity L β r uv.2) *
      (∏ r ∈ Sv ∩ C, M.mayerActivity L β r uv.2) = ∏ r ∈ Sv, M.mayerActivity L β r uv.2 := by
    rw [← Finset.prod_union (hdisjS Sv), hpartS Sv]
  calc
    ((∏ r ∈ Su \ C, M.mayerActivity L β r uv.1) * ∏ r ∈ Sv ∩ C, M.mayerActivity L β r uv.2) *
        ((∏ r ∈ Sv \ C, M.mayerActivity L β r uv.2) * ∏ r ∈ Su ∩ C, M.mayerActivity L β r uv.1) =
      ((∏ r ∈ Su \ C, M.mayerActivity L β r uv.1) * ∏ r ∈ Su ∩ C, M.mayerActivity L β r uv.1) *
        ((∏ r ∈ Sv \ C, M.mayerActivity L β r uv.2) * ∏ r ∈ Sv ∩ C, M.mayerActivity L β r uv.2) := by ring
    _ = (∏ r ∈ Su, M.mayerActivity L β r uv.1) * ∏ r ∈ Sv, M.mayerActivity L β r uv.2 := by
      rw [hSuProd, hSvProd]

theorem replica_mayer_integrand_swap_neg {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hdisc : nativeReplicaPairDisconnected Su Sv p q)
    (uv : M.Links L × M.Links L) :
    M.replicaMayerIntegrand β p q
        (nativeReplicaComponentSwap Su Sv (nativeReplicaMarkedComponent Su Sv p q)).1
        (nativeReplicaComponentSwap Su Sv (nativeReplicaMarkedComponent Su Sv p q)).2 uv =
      -M.replicaMayerIntegrand β p q Su Sv
        (M.linksSwap (nativeReplicaLinkSupport (nativeReplicaMarkedComponent Su Sv p q)) uv) := by
  let C := nativeReplicaMarkedComponent Su Sv p q
  let T := nativeReplicaPlaquetteUnion Su Sv p q
  have hSu : Su ⊆ T := fun _ hr => Finset.mem_union_left _ (Finset.mem_union_left _ hr)
  have hSv : Sv ⊆ T := fun _ hr => Finset.mem_union_left _ (Finset.mem_union_right _ hr)
  have hCcomponent : ∀ r ∈ T, r ∉ C →
      Disjoint (nativePlaquetteSupport r) (nativeReplicaLinkSupport C) :=
    nativeReplica_marked_component_support_disjoint_of_not_mem Su Sv p q
  have hprod' := M.replica_mayer_product_swap β Su Sv C T hSu hSv hCcomponent
    (M.linksSwap (nativeReplicaLinkSupport C) uv)
  rw [M.linksSwap_involutive (nativeReplicaLinkSupport C) uv] at hprod'
  have hobs := M.replica_observable_swap p q C
    (nativeReplicaMarkedComponent_mem Su Sv p q)
    (nativeReplicaMarkedComponent_support_disjoint_q_of_disconnected Su Sv p q hdisc) uv
  have hf :
      (M.plaquetteObservableBCF p) uv.1 - (M.plaquetteObservableBCF p) uv.2 =
      -((M.plaquetteObservableBCF p) (M.linksSwap (nativeReplicaLinkSupport C) uv).1 -
        (M.plaquetteObservableBCF p) (M.linksSwap (nativeReplicaLinkSupport C) uv).2) := by
    linarith [hobs.1]
  have hg :
      (M.plaquetteObservableBCF q) uv.1 - (M.plaquetteObservableBCF q) uv.2 =
      (M.plaquetteObservableBCF q) (M.linksSwap (nativeReplicaLinkSupport C) uv).1 -
        (M.plaquetteObservableBCF q) (M.linksSwap (nativeReplicaLinkSupport C) uv).2 :=
    hobs.2.symm
  dsimp [replicaMayerIntegrand]
  calc
    _ = ((∏ r ∈ (nativeReplicaComponentSwap Su Sv C).1, M.mayerActivity L β r uv.1) *
          (∏ r ∈ (nativeReplicaComponentSwap Su Sv C).2, M.mayerActivity L β r uv.2)) *
          (((M.plaquetteObservableBCF p) uv.1 - (M.plaquetteObservableBCF p) uv.2) *
            ((M.plaquetteObservableBCF q) uv.1 - (M.plaquetteObservableBCF q) uv.2)) := by ring
    _ = _ := by rw [hprod', hf, hg]; ring

def linksSwapEquiv {L : ℕ} (S_set : Finset (NativeTorusSite L × Fin 4)) :
    (M.Links L × M.Links L) ≃ᵐ (M.Links L × M.Links L) where
  toFun := M.linksSwap S_set
  invFun := M.linksSwap S_set
  left_inv := M.linksSwap_involutive S_set
  right_inv := M.linksSwap_involutive S_set
  measurable_toFun := M.linksSwap_measurable S_set
  measurable_invFun := M.linksSwap_measurable S_set

theorem replica_mayer_integral_swap_neg {L : ℕ} [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L)
    (Su Sv : Finset (NativePlaquetteIndex L))
    (hdisc : nativeReplicaPairDisconnected Su Sv p q) :
    (∫ uv : M.Links L × M.Links L,
      M.replicaMayerIntegrand β p q
        (nativeReplicaComponentSwap Su Sv (nativeReplicaMarkedComponent Su Sv p q)).1
        (nativeReplicaComponentSwap Su Sv (nativeReplicaMarkedComponent Su Sv p q)).2 uv ∂
        M.replicaHaarPairMeasure) =
      -(∫ uv : M.Links L × M.Links L,
        M.replicaMayerIntegrand β p q Su Sv uv ∂M.replicaHaarPairMeasure) := by
  let C := nativeReplicaMarkedComponent Su Sv p q
  have hmp : MeasurePreserving (M.linksSwapEquiv (nativeReplicaLinkSupport C))
      M.replicaHaarPairMeasure M.replicaHaarPairMeasure :=
    M.linksSwap_measurePreserving (nativeReplicaLinkSupport C)
  have hint :
      (∫ uv : M.Links L × M.Links L,
        M.replicaMayerIntegrand β p q
          (nativeReplicaComponentSwap Su Sv C).1
          (nativeReplicaComponentSwap Su Sv C).2 uv ∂M.replicaHaarPairMeasure) =
      ∫ uv : M.Links L × M.Links L,
        -M.replicaMayerIntegrand β p q Su Sv
          (M.linksSwapEquiv (nativeReplicaLinkSupport C) uv) ∂M.replicaHaarPairMeasure := by
    apply integral_congr_ae
    filter_upwards with uv
    exact M.replica_mayer_integrand_swap_neg β p q Su Sv hdisc uv
  rw [hint, integral_neg]
  exact congrArg Neg.neg
    (hmp.integral_comp' (fun uv : M.Links L × M.Links L => M.replicaMayerIntegrand β p q Su Sv uv))

theorem two_replica_covariance_identity (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (M.Links L) ℝ) :
    2 * M.probabilityCovariance L β hβ f g =
      ∫ x : M.Links L × M.Links L, (f x.1 - f x.2) * (g x.1 - g x.2) ∂
        (((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L)).prod
          ((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))) := by
  let μ : Measure (M.Links L) :=
    ((M.gibbsProbability L β hβ : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  have hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hf : Integrable (fun x : M.Links L => f x) μ :=
    Integrable.of_bound f.measurable.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  have hg : Integrable (fun x : M.Links L => g x) μ :=
    Integrable.of_bound g.measurable.aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x)
  have hfg : Integrable (fun x : M.Links L => f x * g x) μ :=
    hf.mul_bdd g.measurable.aestronglyMeasurable (Filter.Eventually.of_forall g.norm_coe_le_norm)
  have h11 : Integrable (fun x : M.Links L × M.Links L => f x.1 * g x.1) (μ.prod μ) := hfg.comp_fst μ
  have h12 : Integrable (fun x : M.Links L × M.Links L => f x.1 * g x.2) (μ.prod μ) := hf.mul_prod hg
  have h21 : Integrable (fun x : M.Links L × M.Links L => f x.2 * g x.1) (μ.prod μ) := by
    simpa [mul_comm] using hg.mul_prod hf
  have h22 : Integrable (fun x : M.Links L × M.Links L => f x.2 * g x.2) (μ.prod μ) := hfg.comp_snd μ
  have h1 : (∫ x : M.Links L × M.Links L, f x.1 * g x.1 ∂μ.prod μ) =
      ∫ x : M.Links L, f x * g x ∂μ := by
    simpa [hμ.measure_univ] using integral_fun_fst (μ := μ) (ν := μ) (fun x => f x * g x)
  have h2 : (∫ x : M.Links L × M.Links L, f x.1 * g x.2 ∂μ.prod μ) =
      (∫ x : M.Links L, f x ∂μ) * (∫ x : M.Links L, g x ∂μ) := integral_prod_mul f g
  have h3 : (∫ x : M.Links L × M.Links L, f x.2 * g x.1 ∂μ.prod μ) =
      (∫ x : M.Links L, g x ∂μ) * (∫ x : M.Links L, f x ∂μ) := by
    simpa [mul_comm] using integral_prod_mul (μ := μ) (ν := μ) g f
  have h4 : (∫ x : M.Links L × M.Links L, f x.2 * g x.2 ∂μ.prod μ) =
      ∫ x : M.Links L, f x * g x ∂μ := by
    simpa [hμ.measure_univ] using integral_fun_snd (μ := μ) (ν := μ) (fun x => f x * g x)
  have hprod :
      (∫ x : M.Links L × M.Links L, (f x.1 - f x.2) * (g x.1 - g x.2) ∂μ.prod μ) =
        2 * ((∫ x : M.Links L, f x * g x ∂μ) -
          (∫ x : M.Links L, f x ∂μ) * (∫ x : M.Links L, g x ∂μ)) := by
    calc
      (∫ x : M.Links L × M.Links L, (f x.1 - f x.2) * (g x.1 - g x.2) ∂μ.prod μ) =
          ∫ x : M.Links L × M.Links L,
            ((f x.1 * g x.1 - f x.1 * g x.2) - f x.2 * g x.1) + f x.2 * g x.2 ∂μ.prod μ := by
        congr 1; funext x; ring
      _ = ((∫ x, f x.1 * g x.1 ∂μ.prod μ) - (∫ x, f x.1 * g x.2 ∂μ.prod μ) -
            (∫ x, f x.2 * g x.1 ∂μ.prod μ)) + (∫ x, f x.2 * g x.2 ∂μ.prod μ) := by
        have hsub1 : (∫ x, (f x.1 * g x.1 - f x.1 * g x.2) - f x.2 * g x.1 ∂μ.prod μ) =
            (∫ x, f x.1 * g x.1 - f x.1 * g x.2 ∂μ.prod μ) -
              (∫ x, f x.2 * g x.1 ∂μ.prod μ) := by
          simpa only [Pi.sub_apply] using integral_sub (h11.sub h12) h21
        have hsub2 : (∫ x, f x.1 * g x.1 - f x.1 * g x.2 ∂μ.prod μ) =
            (∫ x, f x.1 * g x.1 ∂μ.prod μ) - (∫ x, f x.1 * g x.2 ∂μ.prod μ) := by
          simpa only [Pi.sub_apply] using integral_sub h11 h12
        calc
          _ = (∫ x, (f x.1 * g x.1 - f x.1 * g x.2) - f x.2 * g x.1 ∂μ.prod μ) +
                (∫ x, f x.2 * g x.2 ∂μ.prod μ) := by
            simpa only [Pi.add_apply] using integral_add ((h11.sub h12).sub h21) h22
          _ = _ := by rw [hsub1, hsub2]
      _ = 2 * ((∫ x : M.Links L, f x * g x ∂μ) -
          (∫ x : M.Links L, f x ∂μ) * (∫ x : M.Links L, g x ∂μ)) := by
        rw [h1, h2, h3, h4]; ring
  rw [hprod]
  rfl

theorem two_replica_mayer_expansion (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L) :
    2 * (M.partition L β) ^ 2 *
        M.probabilityCovariance L β hβ (M.plaquetteObservableBCF p) (M.plaquetteObservableBCF q) =
      ∑ Su ∈ (nativePlaquetteSet L).powerset,
        ∑ Sv ∈ (nativePlaquetteSet L).powerset,
          ∫ uv : M.Links L × M.Links L,
            M.replicaMayerIntegrand β p q Su Sv uv ∂M.replicaHaarPairMeasure := by
  let μ : Measure (M.Links L) :=
    ((M.productLinkHaar L : ProbabilityMeasure (M.Links L)) : Measure (M.Links L))
  let P := (nativePlaquetteSet L).powerset
  have hW : Integrable (M.weight L β) μ := M.weight_integrable L β hβ
  have hterm (S : Finset (NativePlaquetteIndex L)) (mark : M.Links L → ℝ)
      (hmark : AEStronglyMeasurable mark μ) (C : ℝ) (hC : ∀ x, ‖mark x‖ ≤ C) :
      Integrable (fun links => (∏ r ∈ S, M.mayerActivity L β r links) * mark links) μ := by
    have hprod : Measurable (fun links : M.Links L => ∏ r ∈ S, M.mayerActivity L β r links) := by
      refine Finset.measurable_fun_prod S fun r _ => ?_
      unfold mayerActivity plaquetteActivity
      exact ((Real.continuous_exp.comp
        (continuous_const.mul (M.plaquetteObservable_continuous r)).neg).sub
          continuous_const).measurable
    refine Integrable.of_bound (hprod.aestronglyMeasurable.mul hmark)
      ((Real.exp (|β| * 2) - 1) ^ S.card * C) (Filter.Eventually.of_forall fun links => ?_)
    have harg : 0 ≤ |β| * 2 := mul_nonneg (abs_nonneg β) (by norm_num)
    have hbase : 0 ≤ Real.exp (|β| * 2) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp harg)
    calc
      ‖(∏ r ∈ S, M.mayerActivity L β r links) * mark links‖ =
          ‖∏ r ∈ S, M.mayerActivity L β r links‖ * ‖mark links‖ := norm_mul _ _
      _ ≤ (Real.exp (|β| * 2) - 1) ^ S.card * ‖mark links‖ :=
        mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact M.mayer_product_abs_le L β S links)
          (norm_nonneg _)
      _ ≤ (Real.exp (|β| * 2) - 1) ^ S.card * C :=
        mul_le_mul_of_nonneg_left (hC links) (pow_nonneg hbase _)
  let f := M.plaquetteObservableBCF p
  let g := M.plaquetteObservableBCF q
  have hfgBound : ∀ x, ‖f x * g x‖ ≤ ‖f‖ * ‖g‖ := fun x => by
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)
  have hSfg (S : Finset (NativePlaquetteIndex L)) :=
    hterm S (fun x => f x * g x) (f.measurable.mul g.measurable).aestronglyMeasurable
      (‖f‖ * ‖g‖) hfgBound
  have hSf (S : Finset (NativePlaquetteIndex L)) :=
    hterm S f f.measurable.aestronglyMeasurable ‖f‖ f.norm_coe_le_norm
  have hSg (S : Finset (NativePlaquetteIndex L)) :=
    hterm S g g.measurable.aestronglyMeasurable ‖g‖ g.norm_coe_le_norm
  have hS1 (S : Finset (NativePlaquetteIndex L)) :
      Integrable (fun x => ∏ r ∈ S, M.mayerActivity L β r x) μ := by
    simpa using hterm S (fun _ => (1 : ℝ)) measurable_const.aestronglyMeasurable 1 (by simp)
  have hpair (S T : Finset (NativePlaquetteIndex L)) :
      Integrable (fun uv : M.Links L × M.Links L => M.replicaMayerIntegrand β p q S T uv)
        (μ.prod μ) := by
    have hsum := (((hSfg S).mul_prod (hS1 T)).sub ((hSf S).mul_prod (hSg T))).sub
      ((hSg S).mul_prod (hSf T)) |>.add ((hS1 S).mul_prod (hSfg T))
    convert hsum using 1
    funext uv; dsimp [replicaMayerIntegrand, f, g]; ring
  have hsum_integral :
      (∫ uv : M.Links L × M.Links L,
        ∑ Su ∈ P, ∑ Sv ∈ P, M.replicaMayerIntegrand β p q Su Sv uv ∂μ.prod μ) =
        ∑ Su ∈ P, ∑ Sv ∈ P, ∫ uv, M.replicaMayerIntegrand β p q Su Sv uv ∂μ.prod μ := by
    rw [MeasureTheory.integral_finset_sum P]
    · refine Finset.sum_congr rfl fun Su _ => MeasureTheory.integral_finset_sum P fun Sv _ => hpair Su Sv
    · exact fun Su _ => integrable_finset_sum P fun Sv _ => hpair Su Sv
  have hRHS :
      (∑ Su ∈ P, ∑ Sv ∈ P, ∫ uv, M.replicaMayerIntegrand β p q Su Sv uv ∂μ.prod μ) =
        ∫ uv : M.Links L × M.Links L,
          ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) * M.weight L β uv.1 * M.weight L β uv.2 ∂μ.prod μ := by
    rw [← hsum_integral]
    apply integral_congr_ae
    filter_upwards with uv
    calc
      (∑ Su ∈ P, ∑ Sv ∈ P, M.replicaMayerIntegrand β p q Su Sv uv) =
          ∑ Su ∈ P,
            (((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
              (∏ r ∈ Su, M.mayerActivity L β r uv.1)) *
              (∑ Sv ∈ P, ∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
        refine Finset.sum_congr rfl fun Su _ => ?_
        simp only [replicaMayerIntegrand, f, g]
        rw [← Finset.mul_sum]
      _ = (∑ Su ∈ P, ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
              ∏ r ∈ Su, M.mayerActivity L β r uv.1) *
            (∑ Sv ∈ P, ∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
        rw [Finset.sum_mul]
      _ = (((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) *
            (∑ Su ∈ P, ∏ r ∈ Su, M.mayerActivity L β r uv.1)) *
            (∑ Sv ∈ P, ∏ r ∈ Sv, M.mayerActivity L β r uv.2) := by
        congr 1; rw [Finset.mul_sum]
      _ = ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) * M.weight L β uv.1 * M.weight L β uv.2 := by
        rw [M.weight_eq_mayer_subset_sum, M.weight_eq_mayer_subset_sum]
  have hWf : Integrable (fun x => M.weight L β x * f x) μ :=
    hW.mul_bdd f.measurable.aestronglyMeasurable (Filter.Eventually.of_forall f.norm_coe_le_norm)
  have hWg : Integrable (fun x => M.weight L β x * g x) μ :=
    hW.mul_bdd g.measurable.aestronglyMeasurable (Filter.Eventually.of_forall g.norm_coe_le_norm)
  have hWfg : Integrable (fun x => M.weight L β x * (f x * g x)) μ :=
    hW.mul_bdd (f.measurable.mul g.measurable).aestronglyMeasurable (Filter.Eventually.of_forall hfgBound)
  have hI :
      (∫ uv : M.Links L × M.Links L,
        ((f uv.1 - f uv.2) * (g uv.1 - g uv.2)) * M.weight L β uv.1 * M.weight L β uv.2 ∂μ.prod μ) =
        2 * ((∫ x, M.weight L β x * (f x * g x) ∂μ) * (∫ x, M.weight L β x ∂μ) -
          (∫ x, M.weight L β x * f x ∂μ) * (∫ x, M.weight L β x * g x ∂μ)) := by
    have h₁ := hWfg.mul_prod hW
    have h₂ := hWf.mul_prod hWg
    have h₃ := hWg.mul_prod hWf
    have h₄ := hW.mul_prod hWfg
    calc
      _ = ∫ uv,
          (((M.weight L β uv.1 * (f uv.1 * g uv.1)) * M.weight L β uv.2 -
            (M.weight L β uv.1 * f uv.1) * (M.weight L β uv.2 * g uv.2)) -
            (M.weight L β uv.1 * g uv.1) * (M.weight L β uv.2 * f uv.2)) +
            M.weight L β uv.1 * (M.weight L β uv.2 * (f uv.2 * g uv.2)) ∂μ.prod μ := by
        congr 1; funext uv; ring
      _ = (((∫ uv, (M.weight L β uv.1 * (f uv.1 * g uv.1)) * M.weight L β uv.2 ∂μ.prod μ) -
            (∫ uv, (M.weight L β uv.1 * f uv.1) * (M.weight L β uv.2 * g uv.2) ∂μ.prod μ)) -
            (∫ uv, (M.weight L β uv.1 * g uv.1) * (M.weight L β uv.2 * f uv.2) ∂μ.prod μ)) +
            (∫ uv, M.weight L β uv.1 * (M.weight L β uv.2 * (f uv.2 * g uv.2)) ∂μ.prod μ) := by
        have hsub1 :
            (∫ uv, (M.weight L β uv.1 * (f uv.1 * g uv.1)) * M.weight L β uv.2 -
                (M.weight L β uv.1 * f uv.1) * (M.weight L β uv.2 * g uv.2) -
                (M.weight L β uv.1 * g uv.1) * (M.weight L β uv.2 * f uv.2) ∂μ.prod μ) =
              (∫ uv, (M.weight L β uv.1 * (f uv.1 * g uv.1)) * M.weight L β uv.2 -
                  (M.weight L β uv.1 * f uv.1) * (M.weight L β uv.2 * g uv.2) ∂μ.prod μ) -
                (∫ uv, (M.weight L β uv.1 * g uv.1) * (M.weight L β uv.2 * f uv.2) ∂μ.prod μ) := by
          simpa only [Pi.sub_apply] using integral_sub (h₁.sub h₂) h₃
        have hsub2 :
            (∫ uv, (M.weight L β uv.1 * (f uv.1 * g uv.1)) * M.weight L β uv.2 -
                (M.weight L β uv.1 * f uv.1) * (M.weight L β uv.2 * g uv.2) ∂μ.prod μ) =
              (∫ uv, (M.weight L β uv.1 * (f uv.1 * g uv.1)) * M.weight L β uv.2 ∂μ.prod μ) -
                (∫ uv, (M.weight L β uv.1 * f uv.1) * (M.weight L β uv.2 * g uv.2) ∂μ.prod μ) := by
          simpa only [Pi.sub_apply] using integral_sub h₁ h₂
        calc
          _ = (∫ uv, (M.weight L β uv.1 * (f uv.1 * g uv.1)) * M.weight L β uv.2 -
                  (M.weight L β uv.1 * f uv.1) * (M.weight L β uv.2 * g uv.2) -
                  (M.weight L β uv.1 * g uv.1) * (M.weight L β uv.2 * f uv.2) ∂μ.prod μ) +
                (∫ uv, M.weight L β uv.1 * (M.weight L β uv.2 * (f uv.2 * g uv.2)) ∂μ.prod μ) := by
            simpa only [Pi.add_apply] using integral_add ((h₁.sub h₂).sub h₃) h₄
          _ = _ := by rw [hsub1, hsub2]
      _ = _ := by
        rw [MeasureTheory.integral_prod_mul (f := fun x => M.weight L β x * (f x * g x)) (g := fun y => M.weight L β y),
          MeasureTheory.integral_prod_mul (f := fun x => M.weight L β x * f x) (g := fun y => M.weight L β y * g y),
          MeasureTheory.integral_prod_mul (f := fun x => M.weight L β x * g x) (g := fun y => M.weight L β y * f y),
          MeasureTheory.integral_prod_mul (f := fun x => M.weight L β x) (g := fun y => M.weight L β y * (f y * g y))]
        ring
  have hZ : M.partition L β ≠ 0 := (M.partition_pos L β hβ).ne'
  have hZdef : M.partition L β = ∫ x, M.weight L β x ∂μ := rfl
  have hcov :
      2 * (M.partition L β) ^ 2 * M.probabilityCovariance L β hβ f g =
        2 * ((∫ x, M.weight L β x * (f x * g x) ∂μ) * (∫ x, M.weight L β x ∂μ) -
          (∫ x, M.weight L β x * f x ∂μ) * (∫ x, M.weight L β x * g x ∂μ)) := by
    rw [M.probability_covariance_eq_normalized]
    unfold normalizedExpectation
    change 2 * (M.partition L β) ^ 2 *
        ((∫ x, M.weight L β x * (f x * g x) ∂μ) / M.partition L β -
          ((∫ x, M.weight L β x * f x ∂μ) / M.partition L β) *
            ((∫ x, M.weight L β x * g x ∂μ) / M.partition L β)) = _
    rw [← hZdef]
    field_simp [hZ]
  exact hcov.trans (hI.symm.trans hRHS.symm)

theorem two_replica_disconnected_sum_eq_zero (L : ℕ) [NeZero L] (β : ℝ)
    (p q : NativePlaquetteIndex L) :
    ∑ x ∈ ((nativePlaquetteSet L).powerset ×ˢ (nativePlaquetteSet L).powerset).filter
          (fun x => nativeReplicaPairDisconnected x.1 x.2 p q),
      ∫ uv : M.Links L × M.Links L,
        M.replicaMayerIntegrand β p q x.1 x.2 uv ∂M.replicaHaarPairMeasure = 0 := by
  let P := (nativePlaquetteSet L).powerset
  let D := (P ×ˢ P).filter (fun x => nativeReplicaPairDisconnected x.1 x.2 p q)
  let swapPair : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) →
      Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) :=
    fun x => nativeReplicaComponentSwap x.1 x.2 (nativeReplicaMarkedComponent x.1 x.2 p q)
  let F : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) → ℝ :=
    fun x => ∫ uv : M.Links L × M.Links L,
      M.replicaMayerIntegrand β p q x.1 x.2 uv ∂M.replicaHaarPairMeasure
  have hmem (x : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L)) (hx : x ∈ D) :
      swapPair x ∈ D := by
    have hx' := Finset.mem_filter.mp hx
    have hSu : x.1 ⊆ nativePlaquetteSet L := Finset.mem_powerset.mp (Finset.mem_product.mp hx'.1).1
    have hSv : x.2 ⊆ nativePlaquetteSet L := Finset.mem_powerset.mp (Finset.mem_product.mp hx'.1).2
    have hsub₁ : (swapPair x).1 ⊆ x.1 ∪ x.2 := fun r hr => by
      simp [swapPair, nativeReplicaComponentSwap] at hr ⊢; tauto
    have hsub₂ : (swapPair x).2 ⊆ x.1 ∪ x.2 := fun r hr => by
      simp [swapPair, nativeReplicaComponentSwap] at hr ⊢; tauto
    have hP₁ : (swapPair x).1 ∈ P := Finset.mem_powerset.mpr (hsub₁.trans (Finset.union_subset hSu hSv))
    have hP₂ : (swapPair x).2 ∈ P := Finset.mem_powerset.mpr (hsub₂.trans (Finset.union_subset hSu hSv))
    have hdisc' : nativeReplicaPairDisconnected (swapPair x).1 (swapPair x).2 p q :=
      (not_congr (nativeReplicaComponentSwap_connected_iff
        x.1 x.2 (nativeReplicaMarkedComponent x.1 x.2 p q) p q)).mpr hx'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP₁, hP₂⟩, hdisc'⟩
  have hinv (x : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L)) (_hx : x ∈ D) :
      swapPair (swapPair x) = x := by
    have hC := nativeReplicaComponentSwap_markedComponent_eq
      x.1 x.2 (nativeReplicaMarkedComponent x.1 x.2 p q) p q
    dsimp [swapPair]
    rw [hC]
    exact nativeReplicaComponentSwap_involutive x.1 x.2 (nativeReplicaMarkedComponent x.1 x.2 p q)
  have hsum : ∀ x ∈ D, F x + F (swapPair x) = 0 := fun x hx => by
    have hneg : F (swapPair x) = -F x :=
      M.replica_mayer_integral_swap_neg β p q x.1 x.2 (Finset.mem_filter.mp hx).2
    linarith
  have hne : ∀ x ∈ D, F x ≠ 0 → swapPair x ≠ x := fun x hx hFx heq => by
    have hz := hsum x hx; rw [heq] at hz; exact hFx (by linarith)
  exact Finset.sum_involution (fun x _ => swapPair x) hsum hne hmem hinv

theorem two_replica_connected_mayer_expansion (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L) :
    2 * (M.partition L β) ^ 2 *
        M.probabilityCovariance L β hβ (M.plaquetteObservableBCF p) (M.plaquetteObservableBCF q) =
      ∑ x ∈ nativeConnectedReplicaClusters p q,
        ∫ uv : M.Links L × M.Links L,
          M.replicaMayerIntegrand β p q x.1 x.2 uv ∂M.replicaHaarPairMeasure := by
  let P := (nativePlaquetteSet L).powerset
  let F : Finset (NativePlaquetteIndex L) × Finset (NativePlaquetteIndex L) → ℝ :=
    fun x => ∫ uv, M.replicaMayerIntegrand β p q x.1 x.2 uv ∂M.replicaHaarPairMeasure
  have hsplit := Finset.sum_filter_add_sum_filter_not (P ×ˢ P)
    (fun x => nativeReplicaPairConnected x.1 x.2 p q) F
  have hExpansion := M.two_replica_mayer_expansion L β hβ p q
  have hDisconnected := M.two_replica_disconnected_sum_eq_zero L β p q
  have hzero : ∑ x ∈ (P ×ˢ P).filter (fun x => ¬nativeReplicaPairConnected x.1 x.2 p q), F x = 0 := by
    convert hDisconnected using 2
    ext x
    simp [nativeReplicaPairDisconnected, P]
  rw [hExpansion, ← Finset.sum_product' P P, ← hsplit, hzero, add_zero]
  rfl

def normalizedConnectedReplicaClusterWeight {L : ℕ} [NeZero L]
    (β : ℝ) (p q : NativePlaquetteIndex L)
    (x : NativeConnectedReplicaCluster L) : ℝ :=
  (∫ uv : M.Links L × M.Links L,
      M.replicaMayerIntegrand β p q x.1 x.2 uv ∂M.replicaHaarPairMeasure) /
    (2 * (M.partition L β) ^ 2)

theorem normalized_connected_replica_cluster_weight_sum_eq_covariance
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) (p q : NativePlaquetteIndex L) :
    M.probabilityCovariance L β hβ (M.plaquetteObservableBCF p) (M.plaquetteObservableBCF q) =
      ∑ x ∈ nativeConnectedReplicaClusters p q,
        M.normalizedConnectedReplicaClusterWeight β p q x := by
  have hZ : 0 < 2 * (M.partition L β) ^ 2 := by
    have hp := M.partition_pos L β hβ
    positivity
  have hmain := M.two_replica_connected_mayer_expansion L β hβ p q
  let D : ℝ := 2 * (M.partition L β) ^ 2
  have hD : D ≠ 0 := hZ.ne'
  calc
    M.probabilityCovariance L β hβ (M.plaquetteObservableBCF p) (M.plaquetteObservableBCF q) =
        (D * M.probabilityCovariance L β hβ
          (M.plaquetteObservableBCF p) (M.plaquetteObservableBCF q)) / D := by
      field_simp [hD]
    _ = (∑ x ∈ nativeConnectedReplicaClusters p q,
        ∫ uv, M.replicaMayerIntegrand β p q x.1 x.2 uv ∂M.replicaHaarPairMeasure) / D := by
      rw [show D = 2 * (M.partition L β) ^ 2 by rfl, hmain]
    _ = ∑ x ∈ nativeConnectedReplicaClusters p q,
        M.normalizedConnectedReplicaClusterWeight β p q x := by
      simp only [normalizedConnectedReplicaClusterWeight, D]
      rw [Finset.sum_div]

end CompactGroupWilsonModel

end

end RequestProject.YangMills
