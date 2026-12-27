import Mathlib
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Native unit-quaternion SU(2) Wilson/Haar/marked-response foundation

This is a DASHI reconstruction on Mathlib's literal unit-quaternion sphere.
It deliberately does not import the older coordinate-record lattice owner:
the physical carrier is `S^3 = {q : Quaternion ℝ | ‖q‖ = 1}`, with its native
group law and normalized Haar measure.  The Wilson cost is the real normalized
fundamental trace `1 - Re(q)`, and the finite link law is the independent
product of one-link Haar measures.

Source attribution:
- Wilson (1974), "Confinement of quarks", Phys. Rev. D 10, 2445,
  DOI: 10.1103/PhysRevD.10.2445.
- Balaban (1988), CMP 119, "Convergent renormalization expansions for lattice
  gauge theories", DOI: 10.1007/BF01217741.
- Mathlib quaternion and Haar constructions are used as the proved concrete
  foundation; the definitions and theorems below are new DASHI reconstruction.

The module proves finite-volume normalization and affine marked response.  It
does not assert CMP119 source-coordinate identification, localization, or any
uniform/continuum estimate.
-/

namespace RequestProject.YangMills

open MeasureTheory
open ProbabilityTheory
open scoped Quaternion

abbrev NativeSU2 := Metric.sphere (0 : Quaternion ℝ) 1

noncomputable instance : MeasurableSpace NativeSU2 := borel _
instance : BorelSpace NativeSU2 := ⟨rfl⟩
instance : Nonempty NativeSU2 :=
  ⟨⟨1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩⟩

@[fun_prop] theorem native_quaternion_re_measurable :
    Measurable (fun q : NativeSU2 => q.1.re) := by
  exact (Quaternion.continuous_re.comp continuous_subtype_val).measurable

@[fun_prop] theorem native_quaternion_re_continuous :
    Continuous (fun q : NativeSU2 => q.1.re) := by
  exact Quaternion.continuous_re.comp continuous_subtype_val

abbrev NativeTorusSite (L : ℕ) := Fin 4 → ZMod L
abbrev NativeLinks (L : ℕ) := NativeTorusSite L → Fin 4 → NativeSU2

noncomputable def nativeOneLinkHaar : ProbabilityMeasure NativeSU2 := by
  let μ : Measure NativeSU2 := Measure.haar
  let finite : FiniteMeasure NativeSU2 := ⟨μ, by infer_instance⟩
  exact finite.normalize

noncomputable def nativeProductLinkHaar (L : ℕ) [NeZero L] :
    ProbabilityMeasure (NativeLinks L) :=
  ProbabilityMeasure.pi (fun _ : NativeTorusSite L =>
    ProbabilityMeasure.pi (fun _ : Fin 4 => nativeOneLinkHaar))

/-! The nested product Haar law has independent coordinate evaluations.  The
proof is an explicit finite-product map calculation, so this is a native
carrier theorem rather than an assumed independence field. -/
set_option maxHeartbeats 800000 in
theorem nativeProductLinkHaar_coordinate_iIndep (L : ℕ) [NeZero L] :
    iIndepFun
      (fun z : NativeTorusSite L × Fin 4 =>
        fun links : NativeLinks L => links z.1 z.2)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let f : (NativeTorusSite L × Fin 4) → NativeLinks L → NativeSU2 :=
    fun z links => links z.1 z.2
  apply (iIndepFun_iff_map_fun_eq_pi_map (μ := μ) (f := f)
    (fun z => by
      have h1 : Measurable (fun links : NativeLinks L => links z.1) :=
        measurable_pi_apply z.1
      have h2 : Measurable (fun v : Fin 4 → NativeSU2 => v z.2) :=
        measurable_pi_apply z.2
      exact (h2.comp h1).aemeasurable)).2
  have hMarg : ∀ z : NativeTorusSite L × Fin 4,
      μ.map (f z) = ((nativeOneLinkHaar : ProbabilityMeasure NativeSU2) :
        Measure NativeSU2) := by
    intro z
    change Measure.map (fun links => links z.1 z.2)
      (Measure.pi (fun _ : NativeTorusSite L =>
        Measure.pi (fun _ : Fin 4 =>
          ((nativeOneLinkHaar : ProbabilityMeasure NativeSU2) : Measure NativeSU2)))) = _
    change Measure.map
      ((fun x : Fin 4 → NativeSU2 => x z.2) ∘
        (fun links : NativeLinks L => links z.1)) _ = _
    rw [← Measure.map_map (measurable_pi_apply z.2) (measurable_pi_apply z.1)]
    rw [(measurePreserving_eval
      (fun _ : NativeTorusSite L => Measure.pi (fun _ : Fin 4 =>
        ((nativeOneLinkHaar : ProbabilityMeasure NativeSU2) : Measure NativeSU2))) z.1).map_eq]
    rw [(measurePreserving_eval
      (fun _ : Fin 4 => ((nativeOneLinkHaar : ProbabilityMeasure NativeSU2) : Measure NativeSU2)) z.2).map_eq]
  have hMargFun : (fun z => μ.map (f z)) = fun _ =>
      ((nativeOneLinkHaar : ProbabilityMeasure NativeSU2) : Measure NativeSU2) := by
    funext z
    exact hMarg z
  rw [hMargFun]
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply_of_aemeasurable]
  · have hpre :
        (fun ω i => f i ω) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun x => Set.univ.pi (fun μ => s (x, μ))) := by
      ext links
      simp [f]
    rw [hpre]
    change (Measure.pi (fun _ : NativeTorusSite L =>
      Measure.pi (fun _ : Fin 4 =>
        ((nativeOneLinkHaar : ProbabilityMeasure NativeSU2) : Measure NativeSU2))))
      (Set.univ.pi (fun x => Set.univ.pi (fun μ => s (x, μ)))) = _
    rw [Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  · exact aemeasurable_pi_lambda _ (fun z => by
      have h1 : Measurable (fun links : NativeLinks L => links z.1) :=
        measurable_pi_apply z.1
      have h2 : Measurable (fun v : Fin 4 → NativeSU2 => v z.2) :=
        measurable_pi_apply z.2
      exact (h2.comp h1).aemeasurable)
  · exact .univ_pi hs

noncomputable def nativePlaquette
    (links : NativeLinks L) (x : NativeTorusSite L) (μ ν : Fin 4) : NativeSU2 :=
  links x μ * links (Function.update x μ (x μ + 1)) ν *
    (links (Function.update x ν (x ν + 1)) μ)⁻¹ * (links x ν)⁻¹

def nativePlaquetteSet (L : ℕ) [NeZero L] :
    Finset (NativeTorusSite L × Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p => p.2.1 < p.2.2)

def nativeFundamentalMatrix (q : NativeSU2) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.1.re : ℂ) + (q.1.imI : ℂ) * Complex.I,
     (q.1.imJ : ℂ) + (q.1.imK : ℂ) * Complex.I;
     -(q.1.imJ : ℂ) + (q.1.imK : ℂ) * Complex.I,
     (q.1.re : ℂ) - (q.1.imI : ℂ) * Complex.I]

theorem native_matrix_trace_eq (q : NativeSU2) :
    Matrix.trace (nativeFundamentalMatrix q) = (2 * q.1.re : ℂ) := by
  simp [nativeFundamentalMatrix, Matrix.trace, Fin.sum_univ_two]
  ring

def nativeWilsonCost (q : NativeSU2) : ℝ := 1 - q.1.re

theorem native_real_part_bounds (q : NativeSU2) :
    -1 ≤ q.1.re ∧ q.1.re ≤ 1 := by
  have hn : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hs := Quaternion.normSq_eq_norm_mul_self q.1
  rw [hn] at hs
  have hsq : Quaternion.normSq q.1 = 1 := by simpa using hs
  have hcoord : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def'] using hsq
  have hb : 0 ≤ q.1.imI ^ 2 := sq_nonneg _
  have hc : 0 ≤ q.1.imJ ^ 2 := sq_nonneg _
  have hd : 0 ≤ q.1.imK ^ 2 := sq_nonneg _
  have ha : 0 ≤ q.1.re ^ 2 := sq_nonneg _
  constructor <;> nlinarith

theorem native_wilson_cost_bounds (q : NativeSU2) :
    0 ≤ nativeWilsonCost q ∧ nativeWilsonCost q ≤ 2 := by
  unfold nativeWilsonCost
  obtain ⟨hlo, hhi⟩ := native_real_part_bounds q
  constructor <;> linarith

@[fun_prop] theorem native_wilson_cost_measurable :
    Measurable nativeWilsonCost := by
  unfold nativeWilsonCost
  fun_prop

noncomputable def nativeWilsonAction (L : ℕ) [NeZero L]
    (links : NativeLinks L) (β : ℝ) : ℝ :=
  β * ∑ p ∈ nativePlaquetteSet L,
    nativeWilsonCost (nativePlaquette links p.1 p.2.1 p.2.2)

theorem native_wilson_action_bounds
    (L : ℕ) [NeZero L] (links : NativeLinks L) (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ nativeWilsonAction L links β ∧
    nativeWilsonAction L links β ≤
      2 * β * ((nativePlaquetteSet L).card : ℝ) := by
  classical
  have hLower :
      0 ≤ ∑ p ∈ nativePlaquetteSet L,
        nativeWilsonCost (nativePlaquette links p.1 p.2.1 p.2.2) := by
    apply Finset.sum_nonneg
    intro p hp
    exact (native_wilson_cost_bounds _).1
  have hUpper :
      (∑ p ∈ nativePlaquetteSet L,
        nativeWilsonCost (nativePlaquette links p.1 p.2.1 p.2.2)) ≤
        2 * ((nativePlaquetteSet L).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ nativePlaquetteSet L, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact (native_wilson_cost_bounds _).2
      _ = 2 * ((nativePlaquetteSet L).card : ℝ) := by simp [mul_comm]
  constructor
  · exact mul_nonneg hβ hLower
  · unfold nativeWilsonAction
    have hb := mul_le_mul_of_nonneg_left hUpper hβ
    nlinarith

abbrev NativePlaquetteIndex (L : ℕ) := NativeTorusSite L × Fin 4 × Fin 4

noncomputable def nativeWilsonPlaquetteObservable
    {L : ℕ} (p : NativePlaquetteIndex L) : NativeLinks L → ℝ :=
  fun links => nativeWilsonCost (nativePlaquette links p.1 p.2.1 p.2.2)

theorem native_wilson_plaquette_observable_continuous
    {L : ℕ} (p : NativePlaquetteIndex L) :
    Continuous (nativeWilsonPlaquetteObservable p) := by
  unfold nativeWilsonPlaquetteObservable nativeWilsonCost
  have hp : Continuous (fun links : NativeLinks L =>
      nativePlaquette links p.1 p.2.1 p.2.2) := by
    unfold nativePlaquette
    fun_prop
  exact continuous_const.sub (native_quaternion_re_continuous.comp hp)

noncomputable def nativeWilsonPlaquetteObservableBCF
    {L : ℕ} (p : NativePlaquetteIndex L) :
    BoundedContinuousFunction (NativeLinks L) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨nativeWilsonPlaquetteObservable p,
      native_wilson_plaquette_observable_continuous p⟩

theorem native_wilson_plaquette_observable_bounds
    {L : ℕ} (p : NativePlaquetteIndex L) (links : NativeLinks L) :
    0 ≤ nativeWilsonPlaquetteObservable p links ∧
      nativeWilsonPlaquetteObservable p links ≤ 2 :=
  native_wilson_cost_bounds _

theorem native_wilson_plaquette_trace_compatibility
    {L : ℕ} (p : NativePlaquetteIndex L) (links : NativeLinks L) :
    nativeWilsonPlaquetteObservable p links =
      1 - (Matrix.trace
        (nativeFundamentalMatrix
          (nativePlaquette links p.1 p.2.1 p.2.2))).re / 2 := by
  rw [native_matrix_trace_eq]
  simp [nativeWilsonPlaquetteObservable, nativeWilsonCost]

def nativeTimeTranslateSite {L : ℕ}
    (x : NativeTorusSite L) (time : ℕ) : NativeTorusSite L :=
  Function.update x 0 (x 0 + (time : ZMod L))

def nativeTimeTranslateIndex {L : ℕ}
    (p : NativePlaquetteIndex L) (time : ℕ) : NativePlaquetteIndex L :=
  (nativeTimeTranslateSite p.1 time, p.2.1, p.2.2)

noncomputable def nativeWilsonObservationFamily {L : ℕ} :
    NativePlaquetteIndex L → BoundedContinuousFunction (NativeLinks L) ℝ :=
  nativeWilsonPlaquetteObservableBCF

noncomputable def nativeWilsonTimeTranslateFamily {L : ℕ} :
    NativePlaquetteIndex L → ℕ →
      BoundedContinuousFunction (NativeLinks L) ℝ :=
  fun p time => nativeWilsonPlaquetteObservableBCF
    (nativeTimeTranslateIndex p time)

theorem nativeWilsonTimeTranslateFamily_preserves_physical_definition
    {L : ℕ} (p : NativePlaquetteIndex L) (time : ℕ)
    (links : NativeLinks L) :
    nativeWilsonTimeTranslateFamily p time links =
      nativeWilsonCost
        (nativePlaquette links
          (nativeTimeTranslateSite p.1 time) p.2.1 p.2.2) := rfl

noncomputable def nativeWilsonWeight (L : ℕ) [NeZero L] (β : ℝ)
    (links : NativeLinks L) : ℝ :=
  Real.exp (-(nativeWilsonAction L links β))

/-! The finite Wilson weight is now exposed as a product of actual plaquette
activities on the same native link carrier. -/
noncomputable def nativeWilsonPlaquetteActivity
    (L : ℕ) [NeZero L] (β : ℝ)
    (p : NativePlaquetteIndex L) (links : NativeLinks L) : ℝ :=
  Real.exp (-(β * nativeWilsonPlaquetteObservable p links))

/-! The high-temperature/Mayer activity is the Boltzmann factor minus one.
It is distinct from `nativeWilsonPlaquetteActivity`: the latter factors the
Boltzmann weight, while this one is the activity used in a polymer gas. -/
noncomputable def nativeWilsonMayerActivity
    (L : ℕ) [NeZero L] (β : ℝ)
    (p : NativePlaquetteIndex L) (links : NativeLinks L) : ℝ :=
  nativeWilsonPlaquetteActivity L β p links - 1

theorem native_wilson_weight_eq_mayer_subset_sum
    (L : ℕ) [NeZero L] (β : ℝ) (links : NativeLinks L) :
    nativeWilsonWeight L β links =
      ∑ S ∈ (nativePlaquetteSet L).powerset,
        ∏ p ∈ S, nativeWilsonMayerActivity L β p links := by
  classical
  unfold nativeWilsonWeight nativeWilsonAction
    nativeWilsonMayerActivity
  simp only [nativeWilsonPlaquetteActivity]
  have harg :
      -(β * ∑ p ∈ nativePlaquetteSet L,
        nativeWilsonCost (nativePlaquette links p.1 p.2.1 p.2.2)) =
        ∑ p ∈ nativePlaquetteSet L,
          -(β * nativeWilsonCost (nativePlaquette links p.1 p.2.1 p.2.2)) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
  rw [harg, Real.exp_sum]
  simp only [nativeWilsonPlaquetteObservable]
  have hfac : ∀ p ∈ nativePlaquetteSet L,
      Real.exp (-(β * nativeWilsonCost (nativePlaquette links p.1 p.2.1 p.2.2))) =
        (Real.exp (-(β * nativeWilsonCost
          (nativePlaquette links p.1 p.2.1 p.2.2))) - 1) + 1 := by
    intro p hp
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_const_one, mul_one]

/-! The marked version is the identity consumed by the polymer
representation.  It is stated on the native quaternion link carrier; no
transport to the older `GaugeConfig` carrier is used. -/
theorem native_wilson_marked_mayer_subset_integral
    (L : ℕ) [NeZero L] (β : ℝ) (mark : NativeLinks L → ℝ)
    (hTerms : ∀ S ∈ (nativePlaquetteSet L).powerset,
      Integrable
        (fun links =>
          (∏ p ∈ S, nativeWilsonMayerActivity L β p links) * mark links)
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) :
    (∫ links : NativeLinks L,
      nativeWilsonWeight L β links * mark links ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) =
      ∑ S ∈ (nativePlaquetteSet L).powerset,
        ∫ links : NativeLinks L,
          (∏ p ∈ S, nativeWilsonMayerActivity L β p links) * mark links ∂
            ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
              Measure (NativeLinks L)) := by
  classical
  have hpoint : (fun links : NativeLinks L =>
      nativeWilsonWeight L β links * mark links) =
      (fun links =>
        ∑ S ∈ (nativePlaquetteSet L).powerset,
          (∏ p ∈ S, nativeWilsonMayerActivity L β p links) * mark links) := by
    funext links
    rw [native_wilson_weight_eq_mayer_subset_sum]
    rw [Finset.sum_mul]
  rw [hpoint]
  exact MeasureTheory.integral_finset_sum _ hTerms

theorem native_wilson_weight_eq_plaquette_activity_product
    (L : ℕ) [NeZero L] (β : ℝ) (links : NativeLinks L) :
    nativeWilsonWeight L β links =
      ∏ p ∈ nativePlaquetteSet L,
        nativeWilsonPlaquetteActivity L β p links := by
  classical
  unfold nativeWilsonWeight nativeWilsonAction
    nativeWilsonPlaquetteActivity
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  simp [nativeWilsonPlaquetteObservable]

noncomputable def nativePlaquetteSupport
    {L : ℕ} (p : NativePlaquetteIndex L) :
    Finset (NativeTorusSite L × Fin 4) := by
  classical
  exact {
    (p.1, p.2.1),
    (Function.update p.1 p.2.1 (p.1 p.2.1 + 1), p.2.2),
    (Function.update p.1 p.2.2 (p.1 p.2.2 + 1), p.2.1),
    (p.1, p.2.2)}

def nativePlaquetteIncompatible
    {L : ℕ} (left right : NativePlaquetteIndex L) : Prop :=
  (nativePlaquetteSupport left ∩ nativePlaquetteSupport right).Nonempty

/-! The polymer relation is lifted from literal plaquette supports.  These
definitions are the source-side data consumed by the connected-component
grouping; they are not an identification with the Eriksson carrier. -/
def nativePlaquetteSetsIncompatible
    {L : ℕ} (S T : Finset (NativePlaquetteIndex L)) : Prop :=
  (S.biUnion nativePlaquetteSupport ∩
    T.biUnion nativePlaquetteSupport).Nonempty

theorem nativePlaquetteSetsIncompatible_symmetric
    {L : ℕ} {S T : Finset (NativePlaquetteIndex L)} :
    nativePlaquetteSetsIncompatible S T ↔
      nativePlaquetteSetsIncompatible T S := by
  simp [nativePlaquetteSetsIncompatible, Finset.inter_comm]

theorem native_mayer_product_union_factorization
    {L : ℕ} [NeZero L] (β : ℝ)
    (S T : Finset (NativePlaquetteIndex L))
    (hST : Disjoint S T) (links : NativeLinks L) :
    (∏ p ∈ S ∪ T, nativeWilsonMayerActivity L β p links) =
      (∏ p ∈ S, nativeWilsonMayerActivity L β p links) *
      (∏ p ∈ T, nativeWilsonMayerActivity L β p links) := by
  rw [Finset.prod_union hST]

theorem native_wilson_plaquette_observable_congr_of_agree_on_support
    {L : ℕ} (p : NativePlaquetteIndex L)
    (links₁ links₂ : NativeLinks L)
    (h : ∀ x μ, (x, μ) ∈ nativePlaquetteSupport p →
      links₁ x μ = links₂ x μ) :
    nativeWilsonPlaquetteObservable p links₁ =
      nativeWilsonPlaquetteObservable p links₂ := by
  unfold nativeWilsonPlaquetteObservable nativeWilsonCost nativePlaquette
  have h₁ : links₁ p.1 p.2.1 = links₂ p.1 p.2.1 :=
    h p.1 p.2.1 (by simp [nativePlaquetteSupport])
  have h₂ : links₁ (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2 =
      links₂ (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2 :=
    h (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2
      (by simp [nativePlaquetteSupport])
  have h₃ : links₁ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1 =
      links₂ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1 :=
    h (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1
      (by simp [nativePlaquetteSupport])
  have h₄ : links₁ p.1 p.2.2 = links₂ p.1 p.2.2 :=
    h p.1 p.2.2 (by simp [nativePlaquetteSupport])
  rw [h₁, h₂, h₃, h₄]

/-! A measurable finite-support factor for the plaquette observable.  This is
the transport surface needed to consume product-coordinate independence; it
does not itself assert any covariance estimate. -/
noncomputable def nativeDefaultLinks (L : ℕ) [NeZero L] : NativeLinks L :=
  fun _ _ => Classical.choice inferInstance

noncomputable def nativePlaquetteSupportExtension
    {L : ℕ} [NeZero L] (p : NativePlaquetteIndex L)
    (u : (nativePlaquetteSupport p) → NativeSU2) : NativeLinks L :=
  fun x μ =>
    if h : (x, μ) ∈ nativePlaquetteSupport p then
      u ⟨(x, μ), h⟩
    else nativeDefaultLinks L x μ

theorem nativePlaquetteSupportExtension_measurable
    {L : ℕ} [NeZero L] (p : NativePlaquetteIndex L) :
    Measurable (nativePlaquetteSupportExtension p) := by
  unfold nativePlaquetteSupportExtension
  apply measurable_pi_iff.mpr
  intro x
  apply measurable_pi_iff.mpr
  intro μ
  by_cases h : (x, μ) ∈ nativePlaquetteSupport p
  · simp only [dif_pos h]
    change Measurable (fun u : (nativePlaquetteSupport p) → NativeSU2 =>
      u ⟨(x, μ), h⟩)
    exact measurable_pi_apply _
  · simp [h]

noncomputable def nativePlaquetteSupportFactor
    {L : ℕ} [NeZero L] (p : NativePlaquetteIndex L) :
    ((nativePlaquetteSupport p) → NativeSU2) → ℝ :=
  fun u => nativeWilsonPlaquetteObservable p
    (nativePlaquetteSupportExtension p u)

theorem nativePlaquetteSupportFactor_measurable
    {L : ℕ} [NeZero L] (p : NativePlaquetteIndex L) :
    Measurable (nativePlaquetteSupportFactor p) := by
  unfold nativePlaquetteSupportFactor
  exact (native_wilson_plaquette_observable_continuous p).measurable.comp
    (nativePlaquetteSupportExtension_measurable p)

theorem nativePlaquetteSupportFactor_apply
    {L : ℕ} [NeZero L] (p : NativePlaquetteIndex L)
    (links : NativeLinks L) :
    nativePlaquetteSupportFactor p
      (fun z => links z.1.1 z.1.2) =
      nativeWilsonPlaquetteObservable p links := by
  unfold nativePlaquetteSupportFactor
  apply native_wilson_plaquette_observable_congr_of_agree_on_support p
  intro x μ h
  simp [nativePlaquetteSupportExtension, h]

theorem native_wilson_plaquette_activity_congr_of_agree_on_support
    {L : ℕ} [NeZero L] (β : ℝ) (p : NativePlaquetteIndex L)
    (links₁ links₂ : NativeLinks L)
    (h : ∀ x μ, (x, μ) ∈ nativePlaquetteSupport p →
      links₁ x μ = links₂ x μ) :
    nativeWilsonPlaquetteActivity L β p links₁ =
      nativeWilsonPlaquetteActivity L β p links₂ := by
  unfold nativeWilsonPlaquetteActivity
  rw [native_wilson_plaquette_observable_congr_of_agree_on_support p links₁ links₂ h]

theorem native_mayer_product_congr_of_agree_on_support
    {L : ℕ} [NeZero L] (β : ℝ)
    (S : Finset (NativePlaquetteIndex L))
    (links₁ links₂ : NativeLinks L)
    (h : ∀ x μ, (x, μ) ∈ S.biUnion nativePlaquetteSupport →
      links₁ x μ = links₂ x μ) :
    (∏ p ∈ S, nativeWilsonMayerActivity L β p links₁) =
      (∏ p ∈ S, nativeWilsonMayerActivity L β p links₂) := by
  apply Finset.prod_congr rfl
  intro p hp
  unfold nativeWilsonMayerActivity nativeWilsonPlaquetteActivity
  rw [native_wilson_plaquette_observable_congr_of_agree_on_support p]
  intro x μ hxp
  exact h x μ (Finset.mem_biUnion.mpr ⟨p, hp, hxp⟩)

theorem native_plaquette_incompatible_symmetric
    {L : ℕ} {left right : NativePlaquetteIndex L} :
    nativePlaquetteIncompatible left right ↔
      nativePlaquetteIncompatible right left := by
  unfold nativePlaquetteIncompatible
  rw [Finset.inter_comm]

theorem native_plaquette_support_nonempty
    {L : ℕ} (p : NativePlaquetteIndex L) :
    (nativePlaquetteSupport p).Nonempty := by
  refine ⟨(p.1, p.2.1), ?_⟩
  simp [nativePlaquetteSupport]

theorem native_plaquette_disjoint_of_not_incompatible
    {L : ℕ} {S T : Finset (NativePlaquetteIndex L)}
    (h : ¬ nativePlaquetteSetsIncompatible S T) :
    Disjoint S T := by
  rw [Finset.disjoint_left]
  intro p hpS hpT
  apply h
  obtain ⟨e, he⟩ := native_plaquette_support_nonempty p
  exact ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hpS, he⟩,
    Finset.mem_biUnion.mpr ⟨p, hpT, he⟩⟩⟩

def nativePlaquetteGraph
    {L : ℕ} (S : Finset (NativePlaquetteIndex L)) : SimpleGraph ↥S where
  Adj u v := u ≠ v ∧ nativePlaquetteIncompatible u.1 v.1
  symm _ _ h := ⟨h.1.symm, native_plaquette_incompatible_symmetric.mp h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def nativePlaquetteConnected
    {L : ℕ} (γ : Finset (NativePlaquetteIndex L)) : Prop :=
  γ.Nonempty ∧ (nativePlaquetteGraph γ).Preconnected

noncomputable def nativeConnectedPolymers
    (L : ℕ) [NeZero L] : Finset (Finset (NativePlaquetteIndex L)) := by
  classical
  exact (nativePlaquetteSet L).powerset.filter (fun γ => nativePlaquetteConnected γ)

noncomputable def nativeCompatiblePolymerSets
    (L : ℕ) [NeZero L] : Finset (Finset (Finset (NativePlaquetteIndex L))) := by
  classical
  exact (nativeConnectedPolymers L).powerset.filter
    (fun Γ => ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ¬ nativePlaquetteSetsIncompatible γ₁ γ₂)

noncomputable def nativeComponentFinset
    {L : ℕ} (S : Finset (NativePlaquetteIndex L))
    (c : (nativePlaquetteGraph S).ConnectedComponent) :
    Finset (NativePlaquetteIndex L) := by
  classical
  exact (Finset.univ.filter (fun u : ↥S =>
    (nativePlaquetteGraph S).connectedComponentMk u = c)).map
    ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def nativeComponents
    {L : ℕ} (S : Finset (NativePlaquetteIndex L)) :
    Finset (Finset (NativePlaquetteIndex L)) := by
  classical
  exact (Finset.univ : Finset (nativePlaquetteGraph S).ConnectedComponent).image
    (nativeComponentFinset S)

theorem mem_nativeComponentFinset_iff
    {L : ℕ} {S : Finset (NativePlaquetteIndex L)}
    {c : (nativePlaquetteGraph S).ConnectedComponent}
    {p : NativePlaquetteIndex L} :
    p ∈ nativeComponentFinset S c ↔
      ∃ hp : p ∈ S, (nativePlaquetteGraph S).connectedComponentMk ⟨p, hp⟩ = c := by
  classical
  unfold nativeComponentFinset
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  constructor
  · rintro ⟨q, hq, hqc, rfl⟩
    exact ⟨hq, hqc⟩
  · rintro ⟨hp, hpc⟩
    exact ⟨p, hp, hpc, rfl⟩

theorem nativeComponentFinset_subset
    {L : ℕ} {S : Finset (NativePlaquetteIndex L)}
    (c : (nativePlaquetteGraph S).ConnectedComponent) :
    nativeComponentFinset S c ⊆ S := by
  intro p hp
  exact (mem_nativeComponentFinset_iff.mp hp).1

theorem nativeComponentFinset_nonempty
    {L : ℕ} {S : Finset (NativePlaquetteIndex L)}
    (c : (nativePlaquetteGraph S).ConnectedComponent) :
    (nativeComponentFinset S c).Nonempty := by
  obtain ⟨u, rfl⟩ := c.exists_rep
  exact ⟨u.1, mem_nativeComponentFinset_iff.mpr ⟨u.2, rfl⟩⟩

theorem nativeComponentFinset_injective
    {L : ℕ} {S : Finset (NativePlaquetteIndex L)} :
    Function.Injective (nativeComponentFinset S) := by
  intro c₁ c₂ h
  obtain ⟨u, hu⟩ := (nativeComponentFinset_nonempty c₁)
  have hu₁ := (mem_nativeComponentFinset_iff.mp hu)
  have hu₂ := (mem_nativeComponentFinset_iff.mp (h ▸ hu))
  obtain ⟨hp₁, hc₁⟩ := hu₁
  obtain ⟨hp₂, hc₂⟩ := hu₂
  rw [← hc₁, ← hc₂]

theorem nativeComponents_biUnion
    {L : ℕ} (S : Finset (NativePlaquetteIndex L)) :
    (nativeComponents S).biUnion id = S := by
  classical
  ext p
  simp only [Finset.mem_biUnion, id_eq, nativeComponents, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨γ, ⟨c, _, rfl⟩, hp⟩
    exact nativeComponentFinset_subset c hp
  · intro hp
    refine ⟨nativeComponentFinset S ((nativePlaquetteGraph S).connectedComponentMk ⟨p, hp⟩),
      ⟨(nativePlaquetteGraph S).connectedComponentMk ⟨p, hp⟩, rfl⟩, ?_⟩
    exact mem_nativeComponentFinset_iff.mpr ⟨hp, rfl⟩

theorem nativeComponents_pairwise_not_incompatible
    {L : ℕ} (S : Finset (NativePlaquetteIndex L)) :
    ∀ γ₁ ∈ nativeComponents S, ∀ γ₂ ∈ nativeComponents S,
      γ₁ ≠ γ₂ → ¬ nativePlaquetteSetsIncompatible γ₁ γ₂ := by
  classical
  intro γ₁ hγ₁ γ₂ hγ₂ hne hinc
  simp only [nativeComponents, Finset.mem_image, Finset.mem_univ, true_and] at hγ₁ hγ₂
  rcases hγ₁ with ⟨c₁, rfl⟩
  rcases hγ₂ with ⟨c₂, rfl⟩
  obtain ⟨e, he⟩ := hinc
  rw [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_biUnion] at he
  rcases he with ⟨⟨p, hp₁, hep⟩, ⟨q, hp₂, heq⟩⟩
  obtain ⟨hpS, hpc₁⟩ := mem_nativeComponentFinset_iff.mp hp₁
  obtain ⟨hqS, hqc₂⟩ := mem_nativeComponentFinset_iff.mp hp₂
  have hpq_ne : (⟨p, hpS⟩ : ↥S) ≠ ⟨q, hqS⟩ := by
    intro h
    apply hne
    have h' : p = q := congrArg Subtype.val h
    subst h'
    rw [← hpc₁, ← hqc₂]
  have hadj : (nativePlaquetteGraph S).Adj ⟨p, hpS⟩ ⟨q, hqS⟩ :=
    ⟨hpq_ne, ⟨e, Finset.mem_inter.mpr ⟨hep, heq⟩⟩⟩
  have hcomp : c₁ = c₂ := by
    rw [← hpc₁, ← hqc₂]
    exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  exact hne (congrArg (nativeComponentFinset S) hcomp)

theorem nativeComponents_pairwise_disjoint
    {L : ℕ} (S : Finset (NativePlaquetteIndex L)) :
    (nativeComponents S : Set (Finset (NativePlaquetteIndex L))).PairwiseDisjoint id := by
  intro γ₁ hγ₁ γ₂ hγ₂ hne
  exact native_plaquette_disjoint_of_not_incompatible
    (nativeComponents_pairwise_not_incompatible S γ₁ hγ₁ γ₂ hγ₂ hne)

theorem nativeComponents_connected
    {L : ℕ} (S : Finset (NativePlaquetteIndex L)) :
    ∀ γ ∈ nativeComponents S, nativePlaquetteConnected γ := by
  classical
  intro γ hγ
  simp only [nativeComponents, Finset.mem_image, Finset.mem_univ, true_and] at hγ
  rcases hγ with ⟨c, rfl⟩
  refine ⟨nativeComponentFinset_nonempty c, ?_⟩
  intro u v
  have hu := mem_nativeComponentFinset_iff.mp u.2
  have hv := mem_nativeComponentFinset_iff.mp v.2
  obtain ⟨huS, huc⟩ := hu
  obtain ⟨hvS, hvc⟩ := hv
  have hreach : (nativePlaquetteGraph S).Reachable ⟨u.1, huS⟩ ⟨v.1, hvS⟩ := by
    rw [← SimpleGraph.ConnectedComponent.eq]
    exact huc.trans hvc.symm
  obtain ⟨w⟩ := hreach
  have hwalk : ∀ {a b : ↥S} (w' : (nativePlaquetteGraph S).Walk a b),
      (ha : (nativePlaquetteGraph S).connectedComponentMk a = c) →
      (nativePlaquetteGraph (nativeComponentFinset S c)).Reachable
        ⟨a.1, mem_nativeComponentFinset_iff.mpr ⟨a.2, ha⟩⟩
        ⟨b.1, mem_nativeComponentFinset_iff.mpr
          ⟨b.2, (SimpleGraph.ConnectedComponent.eq.mpr w'.reachable).symm.trans ha⟩⟩ := by
    intro a b w' ha
    induction w' with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy wyz ih =>
      have hy : (nativePlaquetteGraph S).connectedComponentMk y = c :=
        (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans ha
      have hxy' : (nativePlaquetteGraph (nativeComponentFinset S c)).Adj
          ⟨x.1, mem_nativeComponentFinset_iff.mpr ⟨x.2, ha⟩⟩
          ⟨y.1, mem_nativeComponentFinset_iff.mpr ⟨y.2, hy⟩⟩ :=
        ⟨fun h => hxy.1 (Subtype.ext (congrArg (fun z : ↥(nativeComponentFinset S c) => z.1) h)), hxy.2⟩
      exact hxy'.reachable.trans (ih hy)
  exact hwalk w huc

theorem nativeComponents_mem_compatible
    {L : ℕ} [NeZero L] {S : Finset (NativePlaquetteIndex L)}
    (hS : S ∈ (nativePlaquetteSet L).powerset) :
    nativeComponents S ∈ nativeCompatiblePolymerSets L := by
  classical
  rw [nativeCompatiblePolymerSets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, nativeComponents_pairwise_not_incompatible S⟩
  intro γ hγ
  rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, nativeComponents_connected S γ hγ⟩
  have hγS : γ ⊆ S := by
    simp only [nativeComponents, Finset.mem_image, Finset.mem_univ, true_and] at hγ
    rcases hγ with ⟨c, rfl⟩
    exact nativeComponentFinset_subset c
  exact Finset.Subset.trans hγS (Finset.mem_powerset.mp hS)

theorem biUnion_mem_powerset
    {L : ℕ} [NeZero L] {Γ : Finset (Finset (NativePlaquetteIndex L))}
    (hΓ : Γ ∈ nativeCompatiblePolymerSets L) :
    Γ.biUnion id ∈ (nativePlaquetteSet L).powerset := by
  classical
  rw [nativeCompatiblePolymerSets, Finset.mem_filter, Finset.mem_powerset] at hΓ
  rw [Finset.mem_powerset]
  intro p hp
  rw [Finset.mem_biUnion] at hp
  rcases hp with ⟨γ, hγΓ, hpγ⟩
  have hγ := hΓ.1 hγΓ
  rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset] at hγ
  exact hγ.1 hpγ

theorem nativeComponents_biUnion_eq
    {L : ℕ} [NeZero L] {Γ : Finset (Finset (NativePlaquetteIndex L))}
    (hΓ : Γ ∈ nativeCompatiblePolymerSets L) :
    nativeComponents (Γ.biUnion id) = Γ := by
  classical
  rw [nativeCompatiblePolymerSets, Finset.mem_filter, Finset.mem_powerset] at hΓ
  rcases hΓ with ⟨hΓ_conn, hΓ_compat⟩
  have h_mem_conn : ∀ γ ∈ Γ, nativePlaquetteConnected γ := by
    intro γ hγ
    have hmem := hΓ_conn hγ
    simp only [nativeConnectedPolymers, Finset.mem_filter] at hmem
    exact hmem.2
  ext γ
  constructor
  · intro hγ
    simp only [nativeComponents, Finset.mem_image, Finset.mem_univ, true_and] at hγ
    rcases hγ with ⟨c, rfl⟩
    obtain ⟨u, rfl⟩ := c.exists_rep
    have hu : u.1 ∈ Γ.biUnion id := u.2
    rw [Finset.mem_biUnion] at hu
    rcases hu with ⟨γ₀, hγ₀Γ, huγ₀⟩
    have h_eq : nativeComponentFinset (Γ.biUnion id)
        ((nativePlaquetteGraph (Γ.biUnion id)).connectedComponentMk u) = γ₀ := by
      ext p
      rw [mem_nativeComponentFinset_iff]
      constructor
      · rintro ⟨hp, hpc⟩
        have hreach : (nativePlaquetteGraph (Γ.biUnion id)).Reachable ⟨p, hp⟩ u :=
          SimpleGraph.ConnectedComponent.eq.mp hpc
        obtain ⟨w⟩ := hreach
        -- Every vertex on a walk from u ∈ γ₀ stays in γ₀ because Γ is pairwise compatible
        have h_stay : ∀ {x y : ↥(Γ.biUnion id)},
            (nativePlaquetteGraph (Γ.biUnion id)).Adj x y → y.1 ∈ γ₀ → x.1 ∈ γ₀ := by
          intro x y hxy hyγ₀
          by_contra hxγ₀
          have hx_mem := x.2
          rw [Finset.mem_biUnion] at hx_mem
          rcases hx_mem with ⟨γ₁, hγ₁Γ, hxγ₁⟩
          have hne : γ₁ ≠ γ₀ := fun h => hxγ₀ (h ▸ hxγ₁)
          apply hΓ_compat γ₁ hγ₁Γ γ₀ hγ₀Γ hne
          obtain ⟨e, he⟩ := hxy.2
          exact ⟨e, Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨x.1, hxγ₁, (Finset.mem_inter.mp he).1⟩,
             Finset.mem_biUnion.mpr ⟨y.1, hyγ₀, (Finset.mem_inter.mp he).2⟩⟩⟩
        have hw_stay : ∀ {a b : ↥(Γ.biUnion id)}
            (w' : (nativePlaquetteGraph (Γ.biUnion id)).Walk a b),
            b.1 ∈ γ₀ → a.1 ∈ γ₀ := by
          intro a b w' hb
          induction w' with
          | nil => exact hb
          | cons hadj _ ih => exact h_stay hadj (ih hb)
        exact hw_stay w huγ₀
      · intro hpγ₀
        have hp_union : p ∈ Γ.biUnion id := Finset.mem_biUnion.mpr ⟨γ₀, hγ₀Γ, hpγ₀⟩
        refine ⟨hp_union, ?_⟩
        rw [SimpleGraph.ConnectedComponent.eq]
        have hconn := (h_mem_conn γ₀ hγ₀Γ).2
        obtain ⟨w⟩ := hconn ⟨p, hpγ₀⟩ ⟨u.1, huγ₀⟩
        let f : nativePlaquetteGraph γ₀ →g nativePlaquetteGraph (Γ.biUnion id) :=
          { toFun := fun x => ⟨x.1, Finset.mem_biUnion.mpr ⟨γ₀, hγ₀Γ, x.2⟩⟩
            map_rel' := fun {a b} hab =>
              ⟨fun h => hab.1 (Subtype.ext (congrArg (fun z : ↥(Γ.biUnion id) => z.1) h)), hab.2⟩ }
        refine ⟨w.map f⟩
    change nativeComponentFinset (Γ.biUnion id)
      ((nativePlaquetteGraph (Γ.biUnion id)).connectedComponentMk u) ∈ Γ
    rw [h_eq]
    exact hγ₀Γ
  · intro hγΓ
    obtain ⟨p₀, hp₀⟩ := (h_mem_conn γ hγΓ).1
    have hp₀_union : p₀ ∈ Γ.biUnion id := Finset.mem_biUnion.mpr ⟨γ, hγΓ, hp₀⟩
    simp only [nativeComponents, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨(nativePlaquetteGraph (Γ.biUnion id)).connectedComponentMk ⟨p₀, hp₀_union⟩, ?_⟩
    ext p
    rw [mem_nativeComponentFinset_iff]
    constructor
    · rintro ⟨hp, hpc⟩
      have hreach : (nativePlaquetteGraph (Γ.biUnion id)).Reachable ⟨p, hp⟩ ⟨p₀, hp₀_union⟩ :=
        SimpleGraph.ConnectedComponent.eq.mp hpc
      obtain ⟨w⟩ := hreach
      have h_stay : ∀ {x y : ↥(Γ.biUnion id)},
          (nativePlaquetteGraph (Γ.biUnion id)).Adj x y → y.1 ∈ γ → x.1 ∈ γ := by
        intro x y hxy hyγ
        by_contra hxγ
        have hx_mem := x.2
        rw [Finset.mem_biUnion] at hx_mem
        rcases hx_mem with ⟨γ₁, hγ₁Γ, hxγ₁⟩
        have hne : γ₁ ≠ γ := fun h => hxγ (h ▸ hxγ₁)
        apply hΓ_compat γ₁ hγ₁Γ γ hγΓ hne
        obtain ⟨e, he⟩ := hxy.2
        exact ⟨e, Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨x.1, hxγ₁, (Finset.mem_inter.mp he).1⟩,
           Finset.mem_biUnion.mpr ⟨y.1, hyγ, (Finset.mem_inter.mp he).2⟩⟩⟩
      have hw_stay : ∀ {a b : ↥(Γ.biUnion id)}
          (w' : (nativePlaquetteGraph (Γ.biUnion id)).Walk a b),
          b.1 ∈ γ → a.1 ∈ γ := by
        intro a b w' hb
        induction w' with
        | nil => exact hb
        | cons hadj _ ih => exact h_stay hadj (ih hb)
      exact hw_stay w hp₀
    · intro hpγ
      have hp_union : p ∈ Γ.biUnion id := Finset.mem_biUnion.mpr ⟨γ, hγΓ, hpγ⟩
      refine ⟨hp_union, ?_⟩
      rw [SimpleGraph.ConnectedComponent.eq]
      obtain ⟨w⟩ := (h_mem_conn γ hγΓ).2 ⟨p, hpγ⟩ ⟨p₀, hp₀⟩
      let f : nativePlaquetteGraph γ →g nativePlaquetteGraph (Γ.biUnion id) :=
        { toFun := fun x => ⟨x.1, Finset.mem_biUnion.mpr ⟨γ, hγΓ, x.2⟩⟩
          map_rel' := fun {a b} hab =>
            ⟨fun h => hab.1 (Subtype.ext (congrArg (fun z : ↥(Γ.biUnion id) => z.1) h)), hab.2⟩ }
      refine ⟨w.map f⟩

theorem native_mayer_subset_sum_eq_compatible_polymer_sum
    {L : ℕ} [NeZero L] (f : Finset (NativePlaquetteIndex L) → ℝ) :
    ∑ S ∈ (nativePlaquetteSet L).powerset, f S =
      ∑ Γ ∈ nativeCompatiblePolymerSets L, f (Γ.biUnion id) := by
  refine Finset.sum_bij (fun S _ => nativeComponents S) ?_ ?_ ?_ ?_
  · intro S hS
    exact nativeComponents_mem_compatible hS
  · intro S₁ _ S₂ _ h
    dsimp only at h
    rw [← nativeComponents_biUnion S₁, ← nativeComponents_biUnion S₂, h]
  · intro Γ hΓ
    exact ⟨Γ.biUnion id, biUnion_mem_powerset hΓ, nativeComponents_biUnion_eq hΓ⟩
  · intro S _
    rw [nativeComponents_biUnion]

theorem native_mayer_product_eq_polymer_product
    {L : ℕ} [NeZero L] (β : ℝ)
    {Γ : Finset (Finset (NativePlaquetteIndex L))}
    (hΓ : Γ ∈ nativeCompatiblePolymerSets L) (links : NativeLinks L) :
    (∏ p ∈ Γ.biUnion id, nativeWilsonMayerActivity L β p links) =
      ∏ γ ∈ Γ, ∏ p ∈ γ, nativeWilsonMayerActivity L β p links := by
  classical
  rw [nativeCompatiblePolymerSets, Finset.mem_filter] at hΓ
  refine Finset.prod_biUnion ?_
  intro γ₁ hγ₁ γ₂ hγ₂ hne
  exact native_plaquette_disjoint_of_not_incompatible (hΓ.2 γ₁ hγ₁ γ₂ hγ₂ hne)

theorem native_wilson_marked_polymer_integral
    (L : ℕ) [NeZero L] (β : ℝ) (mark : NativeLinks L → ℝ)
    (hTerms : ∀ S ∈ (nativePlaquetteSet L).powerset,
      Integrable
        (fun links =>
          (∏ p ∈ S, nativeWilsonMayerActivity L β p links) * mark links)
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) :
    (∫ links : NativeLinks L,
      nativeWilsonWeight L β links * mark links ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) =
      ∑ Γ ∈ nativeCompatiblePolymerSets L,
        ∫ links : NativeLinks L,
          (∏ γ ∈ Γ, ∏ p ∈ γ, nativeWilsonMayerActivity L β p links) * mark links ∂
            ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
              Measure (NativeLinks L)) := by
  rw [native_wilson_marked_mayer_subset_integral L β mark hTerms]
  rw [native_mayer_subset_sum_eq_compatible_polymer_sum]
  refine Finset.sum_congr rfl ?_
  intro Γ hΓ
  congr 1
  funext links
  rw [native_mayer_product_eq_polymer_product β hΓ links]

theorem native_wilson_weight_pos
    (L : ℕ) [NeZero L] (β : ℝ) (links : NativeLinks L) :
    0 < nativeWilsonWeight L β links :=
  Real.exp_pos _

theorem native_wilson_weight_measurable
    (L : ℕ) [NeZero L] (β : ℝ) :
    Measurable (nativeWilsonWeight L β) := by
  unfold nativeWilsonWeight nativeWilsonAction nativePlaquette
  fun_prop

theorem native_wilson_weight_integrable
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (nativeWilsonWeight L β)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) := by
  apply Integrable.of_bound
    (native_wilson_weight_measurable L β).aestronglyMeasurable 1
  filter_upwards with links
  rw [Real.norm_eq_abs, abs_of_nonneg (native_wilson_weight_pos L β links).le]
  unfold nativeWilsonWeight
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr
    (neg_nonpos.mpr (native_wilson_action_bounds L links β hβ).1)

noncomputable def nativeWilsonPartition
    (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∫ links : NativeLinks L, nativeWilsonWeight L β links ∂
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))

theorem native_wilson_partition_eq_activity_product_integral
    (L : ℕ) [NeZero L] (β : ℝ) :
    nativeWilsonPartition L β =
      ∫ links : NativeLinks L,
        (∏ p ∈ nativePlaquetteSet L,
          nativeWilsonPlaquetteActivity L β p links) ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)) := by
  unfold nativeWilsonPartition
  apply integral_congr_ae
  filter_upwards with links
  exact native_wilson_weight_eq_plaquette_activity_product L β links

theorem native_wilson_partition_pos
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    0 < nativeWilsonPartition L β := by
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  let w : NativeLinks L → ℝ := nativeWilsonWeight L β
  have hwNonnegative : ∀ links, 0 ≤ w links := by
    intro links
    exact (native_wilson_weight_pos L β links).le
  have hwIntegrable : Integrable w μ := by
    exact native_wilson_weight_integrable L β hβ
  have hSupport : Function.support w = Set.univ := by
    ext links
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (native_wilson_weight_pos L β links)
  unfold nativeWilsonPartition
  apply (integral_pos_iff_support_of_nonneg hwNonnegative hwIntegrable).2
  rw [hSupport]
  simp [μ]

def nativeMarkedAffineObservable {L : ℕ}
    (leftMark rightMark : NativeLinks L → ℝ) (s t : ℝ)
    (links : NativeLinks L) : ℝ :=
  s * leftMark links + t * rightMark links

/-! The physical two-source insertion keeps the mixed `s*t` term. -/
def nativeMarkedProductObservable {L : ℕ}
    (leftMark rightMark : NativeLinks L → ℝ) (s t : ℝ)
    (links : NativeLinks L) : ℝ :=
  (1 + s * leftMark links) * (1 + t * rightMark links)

noncomputable def nativeWilsonNormalizedExpectation
    (L : ℕ) [NeZero L] (β : ℝ) (observable : NativeLinks L → ℝ) : ℝ :=
  (∫ links : NativeLinks L,
      nativeWilsonWeight L β links * observable links ∂
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) /
    nativeWilsonPartition L β

noncomputable def nativeWilsonGibbsProbability
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    ProbabilityMeasure (NativeLinks L) :=
  ⟨((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L)).tilted
      (fun links => -(nativeWilsonAction L links β)),
    by
      haveI : NeZero
          ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
            Measure (NativeLinks L)) := inferInstance
      exact MeasureTheory.isProbabilityMeasure_tilted
        (native_wilson_weight_integrable L β hβ)⟩

theorem native_wilson_gibbs_expectation_eq_ratio
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (observable : NativeLinks L → ℝ) :
    (∫ links : NativeLinks L, observable links
      ∂((nativeWilsonGibbsProbability L β hβ :
        ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L))) =
    (∫ links : NativeLinks L,
      nativeWilsonWeight L β links * observable links
      ∂((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))) /
      nativeWilsonPartition L β := by
  change
    (∫ links : NativeLinks L, observable links
      ∂(((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)).tilted
            (fun links => -(nativeWilsonAction L links β)))) = _
  rw [MeasureTheory.integral_tilted]
  simp only [smul_eq_mul]
  simp_rw [div_mul_eq_mul_div]
  rw [MeasureTheory.integral_div]
  rfl

noncomputable def nativeWilsonProbabilityCovariance
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (NativeLinks L) ℝ) : ℝ :=
  (∫ links : NativeLinks L, (f * g) links
    ∂((nativeWilsonGibbsProbability L β hβ :
      ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L))) -
    (∫ links : NativeLinks L, f links
      ∂((nativeWilsonGibbsProbability L β hβ :
        ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L))) *
    (∫ links : NativeLinks L, g links
      ∂((nativeWilsonGibbsProbability L β hβ :
        ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)))

theorem native_wilson_probability_covariance_eq_normalized
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (NativeLinks L) ℝ) :
    nativeWilsonProbabilityCovariance L β hβ f g =
      nativeWilsonNormalizedExpectation L β
        (fun links => f links * g links) -
      nativeWilsonNormalizedExpectation L β f *
        nativeWilsonNormalizedExpectation L β g := by
  unfold nativeWilsonProbabilityCovariance
  rw [native_wilson_gibbs_expectation_eq_ratio L β hβ]
  rw [native_wilson_gibbs_expectation_eq_ratio L β hβ]
  rw [native_wilson_gibbs_expectation_eq_ratio L β hβ]
  rfl

noncomputable def nativeWilsonCutoffLaw
    (L : ℕ) [NeZero L] (β : ℕ → ℝ)
    (hβ : ∀ cutoff, 0 ≤ β cutoff) :
    ℕ → ProbabilityMeasure (NativeLinks L) :=
  fun cutoff => nativeWilsonGibbsProbability L (β cutoff) (hβ cutoff)

noncomputable def nativeWilsonCMP116Observable
    {L : ℕ} : NativePlaquetteIndex L →
      BoundedContinuousFunction (NativeLinks L) ℝ :=
  nativeWilsonPlaquetteObservableBCF

noncomputable def nativeWilsonCMP116TimeTranslate
    {L : ℕ} : NativePlaquetteIndex L → ℕ →
      BoundedContinuousFunction (NativeLinks L) ℝ :=
  nativeWilsonTimeTranslateFamily

theorem native_wilson_translated_plaquette_covariance_readback
    (L : ℕ) [NeZero L] (β : ℕ → ℝ)
    (hβ : ∀ cutoff, 0 ≤ β cutoff)
    (cutoff : ℕ) (left right : NativePlaquetteIndex L) (time : ℕ) :
    nativeWilsonProbabilityCovariance L (β cutoff) (hβ cutoff)
        (nativeWilsonCMP116Observable left)
        (nativeWilsonCMP116TimeTranslate right time) =
      nativeWilsonNormalizedExpectation L (β cutoff)
        (fun links =>
          nativeWilsonPlaquetteObservable left links *
          nativeWilsonPlaquetteObservable
            (nativeTimeTranslateIndex right time) links) -
      nativeWilsonNormalizedExpectation L (β cutoff)
        (fun links => nativeWilsonPlaquetteObservable left links) *
      nativeWilsonNormalizedExpectation L (β cutoff)
        (fun links =>
          nativeWilsonPlaquetteObservable
            (nativeTimeTranslateIndex right time) links) := by
  exact native_wilson_probability_covariance_eq_normalized
    L (β cutoff) (hβ cutoff)
    (nativeWilsonCMP116Observable left)
    (nativeWilsonCMP116TimeTranslate right time)

theorem native_wilson_marked_response
    (L : ℕ) [NeZero L] (β s t : ℝ)
    (leftMark rightMark : NativeLinks L → ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hZ : nativeWilsonPartition L β ≠ 0) :
    nativeWilsonNormalizedExpectation L β
        (nativeMarkedAffineObservable leftMark rightMark s t)
      = s * nativeWilsonNormalizedExpectation L β leftMark
        + t * nativeWilsonNormalizedExpectation L β rightMark := by
  unfold nativeWilsonNormalizedExpectation nativeMarkedAffineObservable
  have hAffine :
      (fun links => nativeWilsonWeight L β links *
        (s * leftMark links + t * rightMark links)) =
      (fun links => s * (nativeWilsonWeight L β links * leftMark links) +
        t * (nativeWilsonWeight L β links * rightMark links)) := by
    funext links
    ring
  rw [hAffine, integral_add]
  · rw [integral_const_mul, integral_const_mul]
    field_simp [hZ]
  · exact hLeft.const_mul s
  · exact hRight.const_mul t

theorem native_wilson_two_marked_response
    (L : ℕ) [NeZero L] (β s t : ℝ) (hβ : 0 ≤ β)
    (leftMark rightMark : NativeLinks L → ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hProduct : Integrable
      (fun links => nativeWilsonWeight L β links *
        (leftMark links * rightMark links))
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hZ : nativeWilsonPartition L β ≠ 0) :
    nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable leftMark rightMark s t) =
      1 + s * nativeWilsonNormalizedExpectation L β leftMark
        + t * nativeWilsonNormalizedExpectation L β rightMark
        + (s * t) * nativeWilsonNormalizedExpectation L β
            (fun links => leftMark links * rightMark links) := by
  unfold nativeWilsonNormalizedExpectation nativeMarkedProductObservable
  let μ : Measure (NativeLinks L) :=
    (nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L))
  let w : NativeLinks L → ℝ := nativeWilsonWeight L β
  have hW : Integrable w μ := by
    exact native_wilson_weight_integrable L β hβ
  have hExpanded :
      (fun links => w links *
        ((1 + s * leftMark links) * (1 + t * rightMark links))) =
      (fun links =>
        ((w links + s * (w links * leftMark links)) +
          t * (w links * rightMark links)) +
          (s * t) * (w links * (leftMark links * rightMark links))) := by
    funext links
    ring
  rw [hExpanded]
  have hLeftScaled :
      Integrable (fun links => s * (w links * leftMark links)) μ :=
    hLeft.const_mul s
  have hRightScaled :
      Integrable (fun links => t * (w links * rightMark links)) μ :=
    hRight.const_mul t
  have hProductScaled :
      Integrable
        (fun links => (s * t) * (w links * (leftMark links * rightMark links))) μ :=
    hProduct.const_mul (s * t)
  have hLeftSum :
      Integrable
        (fun links => w links + s * (w links * leftMark links)) μ :=
    hW.add hLeftScaled
  have hMiddleSum :
      Integrable
        (fun links =>
          (w links + s * (w links * leftMark links)) +
            t * (w links * rightMark links)) μ :=
    hLeftSum.add hRightScaled
  rw [integral_add hMiddleSum hProductScaled]
  rw [integral_add hLeftSum hRightScaled]
  rw [integral_add hW hLeftScaled]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  unfold nativeWilsonPartition
  dsimp [μ, w]
  have hZ' :
      (∫ links : NativeLinks L, nativeWilsonWeight L β links ∂
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) ≠ 0 := by
    simpa [nativeWilsonPartition] using hZ
  field_simp [hZ']

theorem native_wilson_mixed_marked_difference
    (L : ℕ) [NeZero L] (β s t : ℝ) (hβ : 0 ≤ β)
    (leftMark rightMark : NativeLinks L → ℝ)
    (hLeft : Integrable
      (fun links => nativeWilsonWeight L β links * leftMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hRight : Integrable
      (fun links => nativeWilsonWeight L β links * rightMark links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hProduct : Integrable
      (fun links => nativeWilsonWeight L β links *
        (leftMark links * rightMark links))
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)))
    (hZ : nativeWilsonPartition L β ≠ 0) :
    nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable leftMark rightMark s t) -
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable leftMark rightMark s 0) -
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable leftMark rightMark 0 t) +
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable leftMark rightMark 0 0) =
      (s * t) * nativeWilsonNormalizedExpectation L β
        (fun links => leftMark links * rightMark links) := by
  have hst := native_wilson_two_marked_response
    L β s t hβ leftMark rightMark hLeft hRight hProduct hZ
  have hs0 := native_wilson_two_marked_response
    L β s 0 hβ leftMark rightMark hLeft hRight hProduct hZ
  have h0t := native_wilson_two_marked_response
    L β 0 t hβ leftMark rightMark hLeft hRight hProduct hZ
  have h00 := native_wilson_two_marked_response
    L β 0 0 hβ leftMark rightMark hLeft hRight hProduct hZ
  rw [hst, hs0, h0t, h00]
  ring

theorem native_wilson_plaquette_mark_integrable
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p : NativePlaquetteIndex L) :
    Integrable
      (fun links => nativeWilsonWeight L β links *
        nativeWilsonPlaquetteObservable p links)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) := by
  have hMeas : Measurable (fun links =>
      nativeWilsonWeight L β links * nativeWilsonPlaquetteObservable p links) := by
    exact (native_wilson_weight_measurable L β).mul
      (native_wilson_plaquette_observable_continuous p).measurable
  apply Integrable.of_bound hMeas.aestronglyMeasurable 2
  filter_upwards with links
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · have hw : nativeWilsonWeight L β links ≤ 1 := by
      unfold nativeWilsonWeight
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr
        (neg_nonpos.mpr (native_wilson_action_bounds L links β hβ).1)
    have ho := native_wilson_plaquette_observable_bounds p links
    nlinarith [mul_le_mul_of_nonneg_right hw ho.1]
  · exact mul_nonneg
      (native_wilson_weight_pos L β links).le
      (native_wilson_plaquette_observable_bounds p links).1

theorem native_wilson_translated_plaquette_marked_response
    (L : ℕ) [NeZero L] (β s t : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ) :
    nativeWilsonNormalizedExpectation L β
        (nativeMarkedAffineObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          s t) =
      s * nativeWilsonNormalizedExpectation L β
        (fun links => nativeWilsonPlaquetteObservable left links) +
      t * nativeWilsonNormalizedExpectation L β
        (fun links =>
          nativeWilsonPlaquetteObservable
            (nativeTimeTranslateIndex right time) links) := by
  apply native_wilson_marked_response
  · exact native_wilson_plaquette_mark_integrable L β hβ left
  · exact native_wilson_plaquette_mark_integrable L β hβ
      (nativeTimeTranslateIndex right time)
  · exact ne_of_gt (native_wilson_partition_pos L β hβ)

theorem native_wilson_translated_plaquette_two_marked_response
    (L : ℕ) [NeZero L] (β s t : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ) :
    nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          s t) =
      1 + s * nativeWilsonNormalizedExpectation L β
        (fun links => nativeWilsonPlaquetteObservable left links) +
      t * nativeWilsonNormalizedExpectation L β
        (fun links =>
          nativeWilsonPlaquetteObservable
            (nativeTimeTranslateIndex right time) links) +
      (s * t) * nativeWilsonNormalizedExpectation L β
        (fun links =>
          nativeWilsonPlaquetteObservable left links *
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links) := by
  apply native_wilson_two_marked_response (L := L) (hβ := hβ)
  · exact native_wilson_plaquette_mark_integrable L β hβ left
  · exact native_wilson_plaquette_mark_integrable L β hβ
      (nativeTimeTranslateIndex right time)
  · have hMeas : Measurable (fun links =>
        nativeWilsonWeight L β links *
          (nativeWilsonPlaquetteObservable left links *
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)) := by
      exact (native_wilson_weight_measurable L β).mul
        ((native_wilson_plaquette_observable_continuous left).measurable.mul
          (native_wilson_plaquette_observable_continuous
            (nativeTimeTranslateIndex right time)).measurable)
    apply Integrable.of_bound hMeas.aestronglyMeasurable 4
    filter_upwards with links
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · have hw : nativeWilsonWeight L β links ≤ 1 := by
        unfold nativeWilsonWeight
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr
          (neg_nonpos.mpr (native_wilson_action_bounds L links β hβ).1)
      have hleft := native_wilson_plaquette_observable_bounds left links
      have hright := native_wilson_plaquette_observable_bounds
        (nativeTimeTranslateIndex right time) links
      have hprod :
          nativeWilsonPlaquetteObservable left links *
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links ≤ 4 := by
        calc
          nativeWilsonPlaquetteObservable left links *
              nativeWilsonPlaquetteObservable
                (nativeTimeTranslateIndex right time) links ≤
              2 * nativeWilsonPlaquetteObservable
                (nativeTimeTranslateIndex right time) links :=
            mul_le_mul_of_nonneg_right hleft.2 hright.1
          _ ≤ 2 * 2 :=
            mul_le_mul_of_nonneg_left hright.2 (by norm_num)
          _ = 4 := by norm_num
      calc
        nativeWilsonWeight L β links *
            (nativeWilsonPlaquetteObservable left links *
              nativeWilsonPlaquetteObservable
                (nativeTimeTranslateIndex right time) links) ≤
            1 * (nativeWilsonPlaquetteObservable left links *
              nativeWilsonPlaquetteObservable
                (nativeTimeTranslateIndex right time) links) :=
          mul_le_mul_of_nonneg_right hw
            (mul_nonneg hleft.1 hright.1)
        _ ≤ 1 * 4 := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 4 := by norm_num
    · exact mul_nonneg
        (native_wilson_weight_pos L β links).le
        (mul_nonneg
          (native_wilson_plaquette_observable_bounds left links).1
          (native_wilson_plaquette_observable_bounds
            (nativeTimeTranslateIndex right time) links).1)
  · exact ne_of_gt (native_wilson_partition_pos L β hβ)

theorem native_wilson_translated_plaquette_mixed_marked_difference
    (L : ℕ) [NeZero L] (β s t : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ) :
    nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          s t) -
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          s 0) -
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          0 t) +
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          0 0) =
      (s * t) * nativeWilsonNormalizedExpectation L β
        (fun links =>
          nativeWilsonPlaquetteObservable left links *
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links) := by
  have hst := native_wilson_translated_plaquette_two_marked_response
    L β s t hβ left right time
  have hs0 := native_wilson_translated_plaquette_two_marked_response
    L β s 0 hβ left right time
  have h0t := native_wilson_translated_plaquette_two_marked_response
    L β 0 t hβ left right time
  have h00 := native_wilson_translated_plaquette_two_marked_response
    L β 0 0 hβ left right time
  rw [hst, hs0, h0t, h00]
  ring

theorem native_wilson_translated_plaquette_centered_mixed_difference
    (L : ℕ) [NeZero L] (β s t : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ) :
    (nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          s t) -
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          s 0) -
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          0 t) +
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          0 0)) -
      (s * t) *
        (nativeWilsonNormalizedExpectation L β
          (fun links => nativeWilsonPlaquetteObservable left links)) *
        (nativeWilsonNormalizedExpectation L β
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)) =
      (s * t) * nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable left)
        (nativeWilsonCMP116TimeTranslate right time) := by
  have hMixed := native_wilson_translated_plaquette_mixed_marked_difference
    L β s t hβ left right time
  have hCov := native_wilson_probability_covariance_eq_normalized
    L β hβ (nativeWilsonCMP116Observable left)
      (nativeWilsonCMP116TimeTranslate right time)
  have hCov' :
      nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable left)
        (nativeWilsonCMP116TimeTranslate right time) =
      nativeWilsonNormalizedExpectation L β
        (fun links =>
          nativeWilsonPlaquetteObservable left links *
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links) -
      nativeWilsonNormalizedExpectation L β
        (fun links => nativeWilsonPlaquetteObservable left links) *
      nativeWilsonNormalizedExpectation L β
        (fun links =>
          nativeWilsonPlaquetteObservable
            (nativeTimeTranslateIndex right time) links) := by
    simpa [nativeWilsonCMP116Observable, nativeWilsonCMP116TimeTranslate,
      nativeWilsonTimeTranslateFamily, nativeWilsonPlaquetteObservableBCF]
      using hCov
  rw [hMixed, hCov']
  ring

/-! Named W1 consumer surface for the native marked expansion.  The four
marked products are evaluated on the same Gibbs law and the one-point product
is subtracted explicitly, so this is an exact covariance identity rather than
a source field. -/
noncomputable def nativeWilsonCenteredMarkedDifference
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ) : ℝ :=
    (nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          1 1) -
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          1 0) -
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          0 1) +
      nativeWilsonNormalizedExpectation L β
        (nativeMarkedProductObservable
          (fun links => nativeWilsonPlaquetteObservable left links)
          (fun links =>
            nativeWilsonPlaquetteObservable
              (nativeTimeTranslateIndex right time) links)
          0 0)) -
      nativeWilsonNormalizedExpectation L β
        (fun links => nativeWilsonPlaquetteObservable left links) *
      nativeWilsonNormalizedExpectation L β
        (fun links =>
          nativeWilsonPlaquetteObservable
            (nativeTimeTranslateIndex right time) links)

theorem native_wilson_covariance_eq_centered_marked_difference
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (left right : NativePlaquetteIndex L) (time : ℕ) :
    nativeWilsonCenteredMarkedDifference L β hβ left right time =
      nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable left)
        (nativeWilsonCMP116TimeTranslate right time) := by
  simpa [nativeWilsonCenteredMarkedDifference] using
    (native_wilson_translated_plaquette_centered_mixed_difference
      L β 1 1 hβ left right time)

theorem nativeTimeTranslateSite_mul_left
    {L : ℕ} (x : NativeTorusSite L) (n : ℕ) :
    nativeTimeTranslateSite x (n * L) = x := by
  unfold nativeTimeTranslateSite
  have hzero : ((n * L : ℕ) : ZMod L) = 0 := by
    simp [Nat.cast_mul]
  rw [hzero, add_zero]
  ext i
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [Function.update, hi]

theorem nativeTimeTranslateIndex_mul_left
    {L : ℕ} (p : NativePlaquetteIndex L) (n : ℕ) :
    nativeTimeTranslateIndex p (n * L) = p := by
  rcases p with ⟨x, μ, ν⟩
  simp [nativeTimeTranslateIndex, nativeTimeTranslateSite_mul_left]

theorem nativeWilsonCMP116TimeTranslate_mul_left
    {L : ℕ} (p : NativePlaquetteIndex L) (n : ℕ) :
    nativeWilsonCMP116TimeTranslate p (n * L) =
      nativeWilsonCMP116Observable p := by
  unfold nativeWilsonCMP116TimeTranslate nativeWilsonTimeTranslateFamily
    nativeWilsonCMP116Observable
  rw [nativeTimeTranslateIndex_mul_left]

/-- Fixed periodic `L > 0` with unrestricted `time : ℕ` forces any
half-rate exponential bound on translated self-covariance to vanish at
recurrence times `n * L`, hence `Cov(p, p) = 0`. -/
theorem native_wilson_fixed_L_half_rate_forces_zero_self_covariance
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p : NativePlaquetteIndex L)
    (hBound : ∀ time : ℕ,
      |nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable p)
          (nativeWilsonCMP116TimeTranslate p time)| ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ time) :
    nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable p)
        (nativeWilsonCMP116Observable p) = 0 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hRec : ∀ n : ℕ,
      |nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable p)
          (nativeWilsonCMP116Observable p)| ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n * L) := by
    intro n
    simpa [nativeWilsonCMP116TimeTranslate_mul_left p n] using hBound (n * L)
  have hPow : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ L) ^ n) Filter.atTop (nhds 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · positivity
    · exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hL)
  have hLim : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n * L))
      Filter.atTop (nhds 0) := by
    have hEq : (fun n : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n * L)) =
        fun n : ℕ => (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ L) ^ n := by
      ext n
      rw [mul_comm n L, pow_mul]
    rw [hEq]
    simpa using (tendsto_const_nhds.mul hPow)
  have hLe :
      |nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable p)
          (nativeWilsonCMP116Observable p)| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hLim hRec
  exact abs_eq_zero.mp (le_antisymm hLe (abs_nonneg _))

theorem native_one_link_haar_open_pos
    {U : Set NativeSU2} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (nativeOneLinkHaar : Measure NativeSU2) U := by
  unfold nativeOneLinkHaar
  have hHaar : 0 < (Measure.haar : Measure NativeSU2) U :=
    hU.measure_pos Measure.haar hne
  have hFin : (Measure.haar : Measure NativeSU2) Set.univ ≠ ⊤ :=
    measure_ne_top Measure.haar Set.univ
  have hMass : FiniteMeasure.mass (⟨Measure.haar, inferInstance⟩ : FiniteMeasure NativeSU2) ≠ 0 := by
    rw [FiniteMeasure.mass]
    exact ne_of_gt (ENNReal.toNNReal_pos (ne_of_gt (isOpen_univ.measure_pos Measure.haar Set.univ_nonempty)) hFin)
  dsimp [FiniteMeasure.normalize]
  rw [dif_neg hMass]
  exact ENNReal.mul_pos (by simp [hMass]) (ne_of_gt hHaar)

theorem native_product_link_haar_open_pos
    (L : ℕ) [NeZero L] {U : Set (NativeLinks L)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L)) U := by
  rcases hne with ⟨x₀, hx₀⟩
  rw [isOpen_pi_iff] at hU
  rcases hU x₀ hx₀ with ⟨s, t, ht_open, hsub⟩
  let tFull : NativeTorusSite L → Set (Fin 4 → NativeSU2) :=
    fun x => if x ∈ s then t x else Set.univ
  have hsubFull : Set.univ.pi tFull ⊆ (s : Set (NativeTorusSite L)).pi t := by
    intro f hf x hx
    have hfx := hf x (Set.mem_univ x)
    dsimp only [tFull] at hfx
    rwa [if_pos (Finset.mem_coe.mp hx)] at hfx
  have hPi :
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) (Set.univ.pi tFull) =
      ∏ x : NativeTorusSite L, (ProbabilityMeasure.pi (fun _ : Fin 4 => nativeOneLinkHaar) :
        Measure (Fin 4 → NativeSU2)) (tFull x) := by
    unfold nativeProductLinkHaar
    rw [ProbabilityMeasure.toMeasure_pi]
    exact Measure.pi_pi (fun _ : NativeTorusSite L =>
      (ProbabilityMeasure.pi (fun _ : Fin 4 => nativeOneLinkHaar) :
        Measure (Fin 4 → NativeSU2))) tFull
  refine lt_of_lt_of_le ?_ (measure_mono (hsubFull.trans hsub))
  rw [hPi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro x _
  by_cases hx : x ∈ s
  · simp only [tFull, hx, ↓reduceIte]
    rcases ht_open x hx with ⟨hx_open, hx_mem⟩
    rw [isOpen_pi_iff] at hx_open
    rcases hx_open (x₀ x) hx_mem with ⟨s', t', ht'_open, hsub'⟩
    let t'Full : Fin 4 → Set NativeSU2 := fun μ => if μ ∈ s' then t' μ else Set.univ
    have hsub'Full : Set.univ.pi t'Full ⊆ (s' : Set (Fin 4)).pi t' := by
      intro f hf μ hμ
      have hfμ := hf μ (Set.mem_univ μ)
      dsimp only [t'Full] at hfμ
      rwa [if_pos (Finset.mem_coe.mp hμ)] at hfμ
    have hPi' :
        (ProbabilityMeasure.pi (fun _ : Fin 4 => nativeOneLinkHaar) :
          Measure (Fin 4 → NativeSU2)) (Set.univ.pi t'Full) =
        ∏ μ : Fin 4, (nativeOneLinkHaar : Measure NativeSU2) (t'Full μ) := by
      rw [ProbabilityMeasure.toMeasure_pi]
      exact Measure.pi_pi (fun _ : Fin 4 => (nativeOneLinkHaar : Measure NativeSU2)) t'Full
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (hsub'Full.trans hsub')))
    rw [hPi', pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro μ _
    by_cases hμ : μ ∈ s'
    · simp only [t'Full, hμ, ↓reduceIte]
      rcases ht'_open μ hμ with ⟨hμ_open, hμ_mem⟩
      exact ne_of_gt (native_one_link_haar_open_pos hμ_open ⟨x₀ x μ, hμ_mem⟩)
    · simp only [t'Full, hμ, ↓reduceIte, measure_univ, ne_eq, one_ne_zero, not_false_eq_true]
  · simp only [tFull, hx, ↓reduceIte, measure_univ, ne_eq, one_ne_zero, not_false_eq_true]

theorem native_wilson_gibbs_open_pos
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    {U : Set (NativeLinks L)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < ((nativeWilsonGibbsProbability L β hβ : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L)) U := by
  have hPos := native_product_link_haar_open_pos L hU hne
  have hAC :
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) ≪
      ((nativeWilsonGibbsProbability L β hβ : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) := by
    change
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)) ≪
      (((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L)).tilted (fun links => -(nativeWilsonAction L links β)))
    exact MeasureTheory.absolutelyContinuous_tilted (native_wilson_weight_integrable L β hβ)
  exact pos_iff_ne_zero.mpr (fun hZero => (ne_of_gt hPos) (hAC hZero))

theorem native_wilson_self_covariance_pos_of_ne
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f : BoundedContinuousFunction (NativeLinks L) ℝ)
    (links₁ links₂ : NativeLinks L) (hne : f links₁ ≠ f links₂) :
    0 < nativeWilsonProbabilityCovariance L β hβ f f := by
  let μ : Measure (NativeLinks L) :=
    ((nativeWilsonGibbsProbability L β hβ : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  haveI : IsProbabilityMeasure μ :=
    (nativeWilsonGibbsProbability L β hβ).prop
  let m : ℝ := ∫ x, f x ∂μ
  have hf_int : Integrable (fun x => f x) μ := f.integrable μ
  have hf2_int : Integrable (fun x => f x * f x) μ := (f * f).integrable μ
  have hVar :
      nativeWilsonProbabilityCovariance L β hβ f f =
        ∫ x, (f x - m) ^ 2 ∂μ := by
    unfold nativeWilsonProbabilityCovariance
    change (∫ x, (f * f) x ∂μ) - m * m = ∫ x, (f x - m) ^ 2 ∂μ
    have hExp : (fun x => (f x - m) ^ 2) =
        fun x => (f x * f x - 2 * m * f x) + m ^ 2 := by
      ext x
      ring
    rw [hExp]
    have h1 : Integrable (fun x => f x * f x - 2 * m * f x) μ :=
      hf2_int.sub (hf_int.const_mul (2 * m))
    have h2 : Integrable (fun _ : NativeLinks L => m ^ 2) μ := integrable_const _
    rw [integral_add h1 h2, integral_sub hf2_int (hf_int.const_mul (2 * m)),
      integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hm_eq : (∫ x, (f * f) x ∂μ) = ∫ a, f a * f a ∂μ := rfl
    have hm_eq2 : m = ∫ a, f a ∂μ := rfl
    rw [← hm_eq, ← hm_eq2]
    ring
  rw [hVar]
  have h_exists : ∃ x₀ : NativeLinks L, 0 < (f x₀ - m) ^ 2 := by
    by_cases h1 : f links₁ = m
    · refine ⟨links₂, sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)⟩
      intro h2
      exact hne (h1.trans h2.symm)
    · exact ⟨links₁, sq_pos_of_ne_zero (sub_ne_zero.mpr h1)⟩
  rcases h_exists with ⟨x₀, hx₀⟩
  have hg_cont : Continuous (fun x => (f x - m) ^ 2) :=
    (f.continuous.sub continuous_const).pow 2
  have hg_nonneg : ∀ x, 0 ≤ (f x - m) ^ 2 := fun x => sq_nonneg _
  exact (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all μ hg_nonneg)
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
    (by
      rw [Function.support]
      have hOpen : IsOpen {x : NativeLinks L | (f x - m) ^ 2 ≠ 0} :=
        isOpen_ne_fun hg_cont continuous_const
      have hNe : ({x : NativeLinks L | (f x - m) ^ 2 ≠ 0}).Nonempty :=
        ⟨x₀, ne_of_gt hx₀⟩
      exact native_wilson_gibbs_open_pos L β hβ hOpen hNe)

theorem native_wilson_L2_plaquette_self_covariance_pos
    (β : ℝ) (hβ : 0 ≤ β) :
    0 < nativeWilsonProbabilityCovariance 2 β hβ
      (nativeWilsonCMP116Observable (0, 0, 1))
      (nativeWilsonCMP116Observable (0, 0, 1)) := by
  let oneSU2 : NativeSU2 := ⟨1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩
  let negOneSU2 : NativeSU2 := ⟨-1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩
  let links₁ : NativeLinks 2 := fun _ _ => oneSU2
  let links₂ : NativeLinks 2 := fun x μ =>
    if x = 0 ∧ μ = 0 then negOneSU2 else oneSU2
  apply native_wilson_self_covariance_pos_of_ne 2 β hβ _ links₁ links₂
  change nativeWilsonPlaquetteObservable (0, 0, 1) links₁ ≠
    nativeWilsonPlaquetteObservable (0, 0, 1) links₂
  have hone_inv : oneSU2⁻¹ = oneSU2 := by
    apply Subtype.ext
    change (oneSU2.1)⁻¹ = oneSU2.1
    simp [oneSU2]
  have hone_mul : oneSU2 * oneSU2 = oneSU2 := by
    apply Subtype.ext
    change oneSU2.1 * oneSU2.1 = oneSU2.1
    simp [oneSU2]
  have hneg_mul : negOneSU2 * oneSU2 = negOneSU2 := by
    apply Subtype.ext
    change negOneSU2.1 * oneSU2.1 = negOneSU2.1
    simp [negOneSU2, oneSU2]
  have h1 : nativeWilsonPlaquetteObservable (0, 0, 1) links₁ = 0 := by
    unfold nativeWilsonPlaquetteObservable nativeWilsonCost nativePlaquette
    simp only [links₁, hone_inv, hone_mul]
    simp [oneSU2]
  have h2 : nativeWilsonPlaquetteObservable (0, 0, 1) links₂ = 2 := by
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have hx0 : Function.update (0 : NativeTorusSite 2) 0 (0 + 1) ≠ 0 := by
      intro h
      have := congr_fun h 0
      simp at this
    have hx1 : Function.update (0 : NativeTorusSite 2) 1 (0 + 1) ≠ 0 := by
      intro h
      have := congr_fun h 1
      simp at this
    unfold nativeWilsonPlaquetteObservable nativeWilsonCost nativePlaquette
    dsimp only [links₂]
    rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => h01 h.2.symm),
      if_neg (fun h => hx1 h.1), if_neg (fun h => h01 h.2.symm)]
    rw [hone_inv, hneg_mul, hneg_mul, hneg_mul]
    simp only [negOneSU2]
    norm_num
  rw [h1, h2]
  norm_num

theorem native_wilson_L2_all_time_half_rate_refuted
    (β : ℝ) (hβ : 0 ≤ β) :
    ¬ (∀ time : ℕ,
      |nativeWilsonProbabilityCovariance 2 β hβ
          (nativeWilsonCMP116Observable (0, 0, 1))
          (nativeWilsonCMP116TimeTranslate (0, 0, 1) time)| ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ time) := by
  intro hBound
  have hZero := native_wilson_fixed_L_half_rate_forces_zero_self_covariance
    2 β hβ (0, 0, 1) hBound
  have hPos := native_wilson_L2_plaquette_self_covariance_pos β hβ
  linarith

/-!
## Finite-volume periodic separation and infinite `ℤ⁴`-link carrier

To avoid the `L = 2` wrap-around obstruction (`native_wilson_L2_all_time_half_rate_refuted`),
finite-volume clustering is formulated for separations `t` satisfying `2 * t ≤ L` (so the
periodic torus distance equals `t`).  We also construct the common infinite `ℤ⁴`-link
carrier `NativeInfiniteLinks`, the literal periodic extension `nativePeriodicLinkExtension L`,
its pushforward measure `nativeWilsonInfinitePushforward`, plaquette/time-translate
correspondence, and the fixed-separation infinite-volume passage under a supplied
covariance convergence hypothesis.

For physical-unit / Euclidean time-step conversion of the lattice rate `m_lat`, reuse
`YangMills.HalfRatePhysicalTimeNormalization` (`WilsonPhysicalTimeStep`,
`energy_ge_log_two_div_step_of_half_rate`) and Agda `BalabanClayPhysicalScaleExponentExact`
rather than duplicating conversion definitions here.
-/

def nativePeriodicTimeDistance (L t : ℕ) : ℕ :=
  min (t % L) (L - t % L)

theorem nativePeriodicTimeDistance_eq_of_two_mul_le
    {L t : ℕ} (hL : 0 < L) (ht : 2 * t ≤ L) :
    nativePeriodicTimeDistance L t = t := by
  have htL : t < L := by omega
  unfold nativePeriodicTimeDistance
  rw [Nat.mod_eq_of_lt htL]
  exact min_eq_left (by omega)

theorem nativePeriodicTimeDistance_add_mul
    {L t k : ℕ} (hL : 0 < L) :
    nativePeriodicTimeDistance L (t + k * L) =
      nativePeriodicTimeDistance L t := by
  unfold nativePeriodicTimeDistance
  have hmod : (t + k * L) % L = t % L := by
    exact Nat.add_mul_mod_self_right t k L
  rw [hmod]

theorem two_mul_nativePeriodicTimeDistance_le
    {L t : ℕ} (hL : 0 < L) :
    2 * nativePeriodicTimeDistance L t ≤ L := by
  unfold nativePeriodicTimeDistance
  have hmod : t % L < L := Nat.mod_lt _ hL
  by_cases h : t % L ≤ L - t % L
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (le_of_not_ge h)]
    omega

abbrev NativeInfiniteSite := Fin 4 → ℤ
abbrev NativeInfiniteLinks := NativeInfiniteSite → Fin 4 → NativeSU2
abbrev NativeInfinitePlaquetteIndex := NativeInfiniteSite × Fin 4 × Fin 4

def nativePeriodicSiteProj (L : ℕ) (x : NativeInfiniteSite) : NativeTorusSite L :=
  fun μ => (x μ : ZMod L)

def nativePeriodicLinkExtension (L : ℕ) (links : NativeLinks L) : NativeInfiniteLinks :=
  fun x μ => links (nativePeriodicSiteProj L x) μ

@[fun_prop] theorem native_periodic_link_extension_continuous (L : ℕ) :
    Continuous (nativePeriodicLinkExtension L) := by
  unfold nativePeriodicLinkExtension
  apply continuous_pi
  intro x
  apply continuous_pi
  intro μ
  exact (continuous_apply μ).comp (continuous_apply (nativePeriodicSiteProj L x))

@[fun_prop] theorem native_periodic_link_extension_measurable (L : ℕ) :
    Measurable (nativePeriodicLinkExtension L) := by
  unfold nativePeriodicLinkExtension
  refine measurable_pi_lambda _ (fun x => measurable_pi_lambda _ (fun μ => ?_))
  exact (measurable_pi_apply μ).comp (measurable_pi_apply (nativePeriodicSiteProj L x))

noncomputable def nativeWilsonInfinitePushforward
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) : Measure NativeInfiniteLinks :=
  Measure.map (nativePeriodicLinkExtension L)
    ((nativeWilsonGibbsProbability L β hβ : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))

noncomputable def nativeInfinitePlaquette
    (links : NativeInfiniteLinks) (x : NativeInfiniteSite) (μ ν : Fin 4) : NativeSU2 :=
  links x μ * links (Function.update x μ (x μ + 1)) ν *
    (links (Function.update x ν (x ν + 1)) μ)⁻¹ * (links x ν)⁻¹

noncomputable def nativeInfinitePlaquetteObservable
    (p : NativeInfinitePlaquetteIndex) : NativeInfiniteLinks → ℝ :=
  fun links => nativeWilsonCost (nativeInfinitePlaquette links p.1 p.2.1 p.2.2)

def nativeInfiniteTimeTranslateSite
    (x : NativeInfiniteSite) (time : ℕ) : NativeInfiniteSite :=
  Function.update x 0 (x 0 + (time : ℤ))

def nativeInfiniteTimeTranslateIndex
    (p : NativeInfinitePlaquetteIndex) (time : ℕ) : NativeInfinitePlaquetteIndex :=
  (nativeInfiniteTimeTranslateSite p.1 time, p.2.1, p.2.2)

theorem native_periodic_site_proj_update
    (L : ℕ) (x : NativeInfiniteSite) (μ : Fin 4) (v : ℤ) :
    nativePeriodicSiteProj L (Function.update x μ v) =
      Function.update (nativePeriodicSiteProj L x) μ (v : ZMod L) := by
  ext ν
  by_cases h : ν = μ
  · subst h
    simp [nativePeriodicSiteProj]
  · simp [nativePeriodicSiteProj, h]

theorem native_infinite_plaquette_periodic_correspondence
    (L : ℕ) (links : NativeLinks L) (x : NativeInfiniteSite) (μ ν : Fin 4) :
    nativeInfinitePlaquette (nativePeriodicLinkExtension L links) x μ ν =
      nativePlaquette links (nativePeriodicSiteProj L x) μ ν := by
  unfold nativeInfinitePlaquette nativePlaquette nativePeriodicLinkExtension
  rw [native_periodic_site_proj_update L x μ (x μ + 1)]
  rw [native_periodic_site_proj_update L x ν (x ν + 1)]
  simp only [nativePeriodicSiteProj, Int.cast_add, Int.cast_one]

theorem native_infinite_plaquette_observable_periodic_correspondence
    (L : ℕ) (links : NativeLinks L) (p : NativeInfinitePlaquetteIndex) :
    nativeInfinitePlaquetteObservable p (nativePeriodicLinkExtension L links) =
      nativeWilsonPlaquetteObservable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2) links := by
  unfold nativeInfinitePlaquetteObservable nativeWilsonPlaquetteObservable
  rw [native_infinite_plaquette_periodic_correspondence]

theorem native_infinite_time_translate_periodic_correspondence
    (L : ℕ) (links : NativeLinks L) (p : NativeInfinitePlaquetteIndex) (time : ℕ) :
    nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex p time)
        (nativePeriodicLinkExtension L links) =
      nativeWilsonPlaquetteObservable
        (nativeTimeTranslateIndex (nativePeriodicSiteProj L p.1, p.2.1, p.2.2) time) links := by
  rw [native_infinite_plaquette_observable_periodic_correspondence]
  unfold nativeInfiniteTimeTranslateIndex nativeInfiniteTimeTranslateSite
    nativeTimeTranslateIndex nativeTimeTranslateSite
  rw [native_periodic_site_proj_update]
  simp [nativePeriodicSiteProj]

@[fun_prop] theorem native_infinite_plaquette_continuous
    (x : NativeInfiniteSite) (μ ν : Fin 4) :
    Continuous (fun links : NativeInfiniteLinks => nativeInfinitePlaquette links x μ ν) := by
  unfold nativeInfinitePlaquette
  have h1 : Continuous (fun links : NativeInfiniteLinks => links x μ) :=
    (continuous_apply μ).comp (continuous_apply x)
  have h2 : Continuous (fun links : NativeInfiniteLinks => links (Function.update x μ (x μ + 1)) ν) :=
    (continuous_apply ν).comp (continuous_apply (Function.update x μ (x μ + 1)))
  have h3 : Continuous (fun links : NativeInfiniteLinks => (links (Function.update x ν (x ν + 1)) μ)⁻¹) :=
    Continuous.inv ((continuous_apply μ).comp (continuous_apply (Function.update x ν (x ν + 1))))
  have h4 : Continuous (fun links : NativeInfiniteLinks => (links x ν)⁻¹) :=
    Continuous.inv ((continuous_apply ν).comp (continuous_apply x))
  exact ((h1.mul h2).mul h3).mul h4

@[fun_prop] theorem native_infinite_plaquette_observable_continuous
    (p : NativeInfinitePlaquetteIndex) :
    Continuous (nativeInfinitePlaquetteObservable p) := by
  unfold nativeInfinitePlaquetteObservable nativeWilsonCost
  have hPlaq : Continuous (fun links : NativeInfiniteLinks =>
      nativeInfinitePlaquette links p.1 p.2.1 p.2.2) :=
    native_infinite_plaquette_continuous p.1 p.2.1 p.2.2
  have hVal : Continuous (fun links : NativeInfiniteLinks =>
      ((nativeInfinitePlaquette links p.1 p.2.1 p.2.2 : NativeSU2) :
        Quaternion ℝ)) :=
    continuous_subtype_val.comp hPlaq
  exact continuous_const.sub (Quaternion.continuous_re.comp hVal)

noncomputable def nativeWilsonInfinitePushforwardCovariance
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : NativeInfiniteLinks → ℝ) : ℝ :=
  (∫ links : NativeInfiniteLinks, f links * g links
    ∂(nativeWilsonInfinitePushforward L β hβ)) -
    (∫ links : NativeInfiniteLinks, f links
      ∂(nativeWilsonInfinitePushforward L β hβ)) *
    (∫ links : NativeInfiniteLinks, g links
      ∂(nativeWilsonInfinitePushforward L β hβ))

theorem native_wilson_infinite_pushforward_integral_eq
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f : NativeInfiniteLinks → ℝ) (hf : Continuous f) :
    (∫ links : NativeInfiniteLinks, f links
      ∂(nativeWilsonInfinitePushforward L β hβ)) =
      ∫ links : NativeLinks L, f (nativePeriodicLinkExtension L links)
        ∂((nativeWilsonGibbsProbability L β hβ :
          ProbabilityMeasure (NativeLinks L)) : Measure (NativeLinks L)) := by
  unfold nativeWilsonInfinitePushforward
  exact MeasureTheory.integral_map
    (native_periodic_link_extension_measurable L).aemeasurable
    hf.aestronglyMeasurable

theorem native_wilson_infinite_pushforward_covariance_eq_finite
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativeInfinitePlaquetteIndex) (t : ℕ) :
    nativeWilsonInfinitePushforwardCovariance L β hβ
        (nativeInfinitePlaquetteObservable p)
        (nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t)) =
      nativeWilsonProbabilityCovariance L β hβ
        (nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
        (nativeWilsonCMP116TimeTranslate (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t) := by
  unfold nativeWilsonInfinitePushforwardCovariance nativeWilsonProbabilityCovariance
  have hpCont : Continuous (nativeInfinitePlaquetteObservable p) :=
    native_infinite_plaquette_observable_continuous p
  have hqCont : Continuous
      (nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t)) :=
    native_infinite_plaquette_observable_continuous (nativeInfiniteTimeTranslateIndex q t)
  rw [native_wilson_infinite_pushforward_integral_eq L β hβ
    (fun links => nativeInfinitePlaquetteObservable p links *
      nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t) links)
    (hpCont.mul hqCont)]
  rw [native_wilson_infinite_pushforward_integral_eq L β hβ _ hpCont]
  rw [native_wilson_infinite_pushforward_integral_eq L β hβ _ hqCont]
  have hpEq :
      (fun links : NativeLinks L =>
        nativeInfinitePlaquetteObservable p (nativePeriodicLinkExtension L links)) =
      fun links =>
        nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2) links := by
    funext links
    exact native_infinite_plaquette_observable_periodic_correspondence L links p
  have hqEq :
      (fun links : NativeLinks L =>
        nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t)
          (nativePeriodicLinkExtension L links)) =
      fun links =>
        nativeWilsonCMP116TimeTranslate
          (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t links := by
    funext links
    exact native_infinite_time_translate_periodic_correspondence L links q t
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply]
  simp_rw [congr_fun hpEq, congr_fun hqEq]

/-- Fixed-separation infinite-volume passage: if volume-uniform clustering holds
for all sufficiently large `L` with `2 * t ≤ L` and the finite-volume covariances
converge as `L → ∞` to `covInf` (supplied hypothesis), then `covInf` satisfies
the same exponential decay bound at lattice separation `t`.
For physical-unit conversion, see `YangMills.HalfRatePhysicalTimeNormalization`
and Agda `BalabanClayPhysicalScaleExponentExact`. -/
theorem native_wilson_fixed_separation_infinite_volume_clustering
    (t : ℕ) (C m_lat covInf : ℝ)
    (cov : ℕ → ℝ)
    (hEventual : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 2 * t ≤ L →
      |cov L| ≤ C * Real.exp (-m_lat * (t : ℝ)))
    (hTendsto : Filter.Tendsto cov Filter.atTop (nhds covInf)) :
    |covInf| ≤ C * Real.exp (-m_lat * (t : ℝ)) := by
  obtain ⟨L₀, hL₀⟩ := hEventual
  have hEv : ∀ᶠ L in Filter.atTop, |cov L| ≤ C * Real.exp (-m_lat * (t : ℝ)) := by
    refine Filter.eventually_atTop.2 ⟨max L₀ (2 * t), ?_⟩
    intro L hL
    exact hL₀ L (le_trans (le_max_left _ _) hL) (le_trans (le_max_right _ _) hL)
  exact le_of_tendsto (hTendsto.abs) hEv

/-- Specialized fixed-separation infinite-volume clustering for the actual
periodic-pushforward Wilson plaquette family, under explicit volume-uniform
finite-volume clustering and convergence hypotheses. -/
theorem native_wilson_periodic_pushforward_fixed_separation_clustering
    (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativeInfinitePlaquetteIndex) (t : ℕ)
    (C m_lat covInf : ℝ)
    (hEventual : ∃ L₀ : ℕ, ∀ L : ℕ, [NeZero L] → L₀ ≤ L → 2 * t ≤ L →
      |nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
          (nativeWilsonCMP116TimeTranslate (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t)| ≤
        C * Real.exp (-m_lat * (t : ℝ)))
    (hTendsto : Filter.Tendsto
      (fun L : ℕ =>
        if hL : 0 < L then
          @nativeWilsonInfinitePushforwardCovariance L ⟨Nat.ne_of_gt hL⟩ β hβ
            (nativeInfinitePlaquetteObservable p)
            (nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t))
        else 0)
      Filter.atTop (nhds covInf)) :
    |covInf| ≤ C * Real.exp (-m_lat * (t : ℝ)) := by
  let cov : ℕ → ℝ := fun L =>
    if hL : 0 < L then
      @nativeWilsonInfinitePushforwardCovariance L ⟨Nat.ne_of_gt hL⟩ β hβ
        (nativeInfinitePlaquetteObservable p)
        (nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t))
    else 0
  refine native_wilson_fixed_separation_infinite_volume_clustering t C m_lat covInf cov ?_ hTendsto
  obtain ⟨L₀, hL₀⟩ := hEventual
  refine ⟨max L₀ 1, fun L hL htL => ?_⟩
  have hPos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hL)
  letI : NeZero L := ⟨Nat.ne_of_gt hPos⟩
  have hCov :
      cov L =
        nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
          (nativeWilsonCMP116TimeTranslate (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t) := by
    simp only [cov, dif_pos hPos]
    exact native_wilson_infinite_pushforward_covariance_eq_finite L β hβ p q t
  rw [hCov]
  exact @hL₀ L (by infer_instance)
    (le_trans (le_max_left _ _) hL) htL

/-! A source estimate may be stated directly with the periodic torus distance.
This is the preferred finite-volume interface: it does not silently identify a
translated separation with its lattice representative when the translate wraps
around the torus.  The fixed-separation theorem above is recovered by the
elementary identity `nativePeriodicTimeDistance L t = t` for `2*t ≤ L`. -/
theorem native_wilson_periodic_distance_fixed_separation_clustering
    (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativeInfinitePlaquetteIndex) (t : ℕ)
    (C m_lat covInf : ℝ)
    (hPeriodic : ∀ L : ℕ, [NeZero L] →
      |nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
          (nativeWilsonCMP116TimeTranslate (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t)| ≤
        C * Real.exp (-m_lat * (nativePeriodicTimeDistance L t : ℝ)))
    (hTendsto : Filter.Tendsto
      (fun L : ℕ =>
        if hL : 0 < L then
          @nativeWilsonInfinitePushforwardCovariance L ⟨Nat.ne_of_gt hL⟩ β hβ
            (nativeInfinitePlaquetteObservable p)
            (nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t))
        else 0)
      Filter.atTop (nhds covInf)) :
    |covInf| ≤ C * Real.exp (-m_lat * (t : ℝ)) := by
  let cov : ℕ → ℝ := fun L =>
    if hL : 0 < L then
      @nativeWilsonInfinitePushforwardCovariance L ⟨Nat.ne_of_gt hL⟩ β hβ
        (nativeInfinitePlaquetteObservable p)
        (nativeInfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex q t))
    else 0
  refine native_wilson_fixed_separation_infinite_volume_clustering
    t C m_lat covInf cov ?_ hTendsto
  refine ⟨max (2 * t) 1, fun L hL htL => ?_⟩
  have hPos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right _ _) hL)
  letI : NeZero L := ⟨Nat.ne_of_gt hPos⟩
  have hCov :
      cov L =
        nativeWilsonProbabilityCovariance L β hβ
          (nativeWilsonCMP116Observable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
          (nativeWilsonCMP116TimeTranslate (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t) := by
    simp only [cov, dif_pos hPos]
    exact native_wilson_infinite_pushforward_covariance_eq_finite L β hβ p q t
  rw [hCov]
  have hbound := @hPeriodic L (by infer_instance)
  rw [nativePeriodicTimeDistance_eq_of_two_mul_le hPos htL] at hbound
  exact hbound

end RequestProject.YangMills
