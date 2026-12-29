import Mathlib
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences
import YangMills.LiteralSU3WilsonCrossingBridge
import YangMills.CompactGroupWilsonClusteringCore
import YangMills.CompactGroupWilsonMarkedFactorization
import YangMills.NativeSU2WilsonSmallBetaClustering

/-!
# Literal SU(3) Small-β Uniform-in-Volume Clustering and Infinite-Volume Weak Limit

This module instantiates `CompactGroupWilsonClusteringCore` and
`CompactGroupWilsonMarkedFactorization` on the literal finite-volume `SU(3)`
Wilson lattice gauge model (`SU3Matrix`, `su3ClassCost`, `su3FiniteWilsonProbability`),
proving:

1. Same-object identification `su3WilsonModel.gibbsProbability L β hβ = su3FiniteWilsonProbability L β hβ`.
2. Unconditional non-empty small-coupling regime (`0 < β` and `su3SmallBetaRatio β ≤ 1 / 5`).
3. Uniform-in-volume `L` periodic exponential clustering for any same-time-slice
   plaquette pair (`p.1 0 = q.1 0`) and diagonal pairs under `su3FiniteWilsonProbability L β hβ`.
4. Uniform-in-`L` periodic susceptibility (`ℓ¹`) bound.
5. Subsequential `ℤ⁴` infinite-volume weak-limit probability measure `muInf` inheriting
   all-times exponential clustering with the same volume-uniform constants.

## Source attribution

- Wilson lattice gauge action and plaquette observable:
  K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974), 2445–2459,
  DOI: `10.1103/PhysRevD.10.2445`.
- Lattice Gibbs measure and polymer/cluster expansion framework:
  K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys.
  110 (1978), 440–471, DOI: `10.1016/0003-4916(78)90039-8`;
  T. Bałaban, *Renormalization Group Approach to Lattice Gauge Field Theories.
  II. Cluster Expansions*, Commun. Math. Phys. 116 (1988), 1–22,
  DOI: `10.1007/BF01239022`.
- All literal `SU(3)` small-`β` theorems below are DASHI formal derivations from
  `su3ClassCost`, `su3_class_cost_bounds`, `su3_class_cost_continuous`,
  `four_dimensional_native_haar_eq_product_haar_closed`, and
  `su3FiniteWilsonProbability`.  No physical-time continuum scaling, mass gap,
  or Clay promotion is claimed here.
-/

namespace RequestProject.YangMills

open MeasureTheory
open ProbabilityTheory
open Filter
open scoped Topology
open Classical

noncomputable section

/-- Literal 4D `SU(3)` Wilson lattice gauge model (`G = SU3Matrix`, `cost = su3ClassCost`). -/
def su3WilsonModel : CompactGroupWilsonModel where
  G := SU3Matrix
  cost := su3ClassCost
  cost_continuous := su3_class_cost_continuous
  cost_bounds := su3_class_cost_bounds

/-- Same-object equality between `su3WilsonModel.gibbsProbability` (defined on product Haar)
and `su3FiniteWilsonProbability` (defined on `fourDimensionalNativeLinkHaar SU3Matrix L`). -/
theorem su3WilsonModel_gibbs_eq_su3FiniteWilsonProbability
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    su3WilsonModel.gibbsProbability L β hβ = su3FiniteWilsonProbability L β hβ := by
  apply Subtype.ext
  exact su3WilsonModel.gibbsProbability_eq_nativeTilted L β hβ

/-- Single-plaquette `su3ClassCost` observable on `FourDimensionalGroupLinks SU3Matrix L`. -/
def su3PlaquetteObservable {L : ℕ} (p : NativePlaquetteIndex L) :
    BoundedContinuousFunction (FourDimensionalGroupLinks SU3Matrix L) ℝ :=
  su3WilsonModel.plaquetteObservableBCF p

/-- Euclidean time-translated `su3ClassCost` plaquette observable on torus side `L`. -/
def su3PlaquetteTimeTranslate {L : ℕ} (q : NativePlaquetteIndex L) (time : ℕ) :
    BoundedContinuousFunction (FourDimensionalGroupLinks SU3Matrix L) ℝ :=
  su3PlaquetteObservable (nativeTimeTranslateIndex q time)

/-- Connected covariance under the literal finite-volume Gibbs probability `su3FiniteWilsonProbability`. -/
def su3FiniteWilsonCovariance (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (FourDimensionalGroupLinks SU3Matrix L) ℝ) : ℝ :=
  (∫ links : FourDimensionalGroupLinks SU3Matrix L, (f * g) links
    ∂((su3FiniteWilsonProbability L β hβ :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))) -
    (∫ links : FourDimensionalGroupLinks SU3Matrix L, f links
      ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))) *
    (∫ links : FourDimensionalGroupLinks SU3Matrix L, g links
      ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)))

theorem su3FiniteWilsonCovariance_eq_model (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f g : BoundedContinuousFunction (FourDimensionalGroupLinks SU3Matrix L) ℝ) :
    su3FiniteWilsonCovariance L β hβ f g = su3WilsonModel.probabilityCovariance L β hβ f g := by
  unfold su3FiniteWilsonCovariance CompactGroupWilsonModel.probabilityCovariance
  rw [← su3WilsonModel_gibbs_eq_su3FiniteWilsonProbability L β hβ]
  rfl

abbrev su3SmallBetaRatio (β : ℝ) : ℝ := nativeSmallBetaRatio β
abbrev su3SmallBetaAmplitude (β : ℝ) : ℝ := nativeSmallBetaAmplitude β
abbrev su3SmallBetaMassRate (β : ℝ) : ℝ := nativeSmallBetaMassRate β
abbrev su3SmallBetaShellCharge {L : ℕ} (β : ℝ) (C : Finset (NativePlaquetteIndex L)) : ℝ :=
  nativeSmallBetaShellCharge β C

/-- Non-vacuity: the literal `SU(3)` small-`β` clustering regime is inhabited by `β > 0`. -/
theorem su3_small_beta_regime_nonempty :
    ∃ β : ℝ, 0 < β ∧ su3SmallBetaRatio β ≤ 1 / 5 :=
  native_small_beta_regime_nonempty

/-- Elementary bound `|Cov(p, q)| ≤ 2` on `su3FiniteWilsonProbability`. -/
theorem su3_wilson_plaquette_covariance_abs_le_two
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L) :
    |su3FiniteWilsonCovariance L β hβ (su3PlaquetteObservable p) (su3PlaquetteObservable q)| ≤ 2 := by
  rw [su3FiniteWilsonCovariance_eq_model]
  let μ : Measure (su3WilsonModel.Links L) :=
    ((su3WilsonModel.gibbsProbability L β hβ : ProbabilityMeasure (su3WilsonModel.Links L)) :
      Measure (su3WilsonModel.Links L))
  letI : IsProbabilityMeasure (μ.prod μ) := by dsimp [μ]; infer_instance
  have hid := su3WilsonModel.two_replica_covariance_identity L β hβ
    (su3PlaquetteObservable p) (su3PlaquetteObservable q)
  have hint :
      |∫ x : su3WilsonModel.Links L × su3WilsonModel.Links L,
          (su3PlaquetteObservable p x.1 - su3PlaquetteObservable p x.2) *
            (su3PlaquetteObservable q x.1 - su3PlaquetteObservable q x.2) ∂μ.prod μ| ≤ 4 := by
    have hconst := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ.prod μ)
      (f := fun x : su3WilsonModel.Links L × su3WilsonModel.Links L =>
        (su3PlaquetteObservable p x.1 - su3PlaquetteObservable p x.2) *
          (su3PlaquetteObservable q x.1 - su3PlaquetteObservable q x.2))
      (C := (4 : ℝ)) (Filter.Eventually.of_forall fun x => by
        have hp1 := su3WilsonModel.plaquetteObservable_bounds p x.1
        have hp2 := su3WilsonModel.plaquetteObservable_bounds p x.2
        have hq1 := su3WilsonModel.plaquetteObservable_bounds q x.1
        have hq2 := su3WilsonModel.plaquetteObservable_bounds q x.2
        have hdp : |su3PlaquetteObservable p x.1 - su3PlaquetteObservable p x.2| ≤ 2 := by
          change |su3WilsonModel.plaquetteObservable p x.1 -
            su3WilsonModel.plaquetteObservable p x.2| ≤ 2
          exact abs_le.mpr ⟨by linarith [hp1.1, hp1.2, hp2.1, hp2.2],
            by linarith [hp1.1, hp1.2, hp2.1, hp2.2]⟩
        have hdq : |su3PlaquetteObservable q x.1 - su3PlaquetteObservable q x.2| ≤ 2 := by
          change |su3WilsonModel.plaquetteObservable q x.1 -
            su3WilsonModel.plaquetteObservable q x.2| ≤ 2
          exact abs_le.mpr ⟨by linarith [hq1.1, hq1.2, hq2.1, hq2.2],
            by linarith [hq1.1, hq1.2, hq2.1, hq2.2]⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |su3PlaquetteObservable p x.1 - su3PlaquetteObservable p x.2| *
              |su3PlaquetteObservable q x.1 - su3PlaquetteObservable q x.2| ≤ 2 * 2 := by gcongr
          _ = 4 := by norm_num)
    simpa [Real.norm_eq_abs, measure_univ] using hconst
  have h2 :
      |2 * su3WilsonModel.probabilityCovariance L β hβ
          (su3PlaquetteObservable p) (su3PlaquetteObservable q)| ≤ 4 := by
    rw [hid]; exact hint
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  linarith

theorem su3_wilson_covariance_eq_component_fiber_sum
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativePlaquetteIndex L) (time : ℕ) :
    su3FiniteWilsonCovariance L β hβ (su3PlaquetteObservable p) (su3PlaquetteTimeTranslate q time) =
      ∑ C ∈ (nativeConnectedReplicaClusters p (nativeTimeTranslateIndex q time)).image
          (fun x => nativeReplicaMarkedComponent x.1 x.2 p (nativeTimeTranslateIndex q time)),
        ∑ x ∈ nativeReplicaComponentFiber p (nativeTimeTranslateIndex q time) C,
          su3WilsonModel.normalizedConnectedReplicaClusterWeight β p
            (nativeTimeTranslateIndex q time) x := by
  rw [su3FiniteWilsonCovariance_eq_model]
  change su3WilsonModel.probabilityCovariance L β hβ
      (su3WilsonModel.plaquetteObservableBCF p)
      (su3WilsonModel.plaquetteObservableBCF (nativeTimeTranslateIndex q time)) = _
  rw [su3WilsonModel.normalized_connected_replica_cluster_weight_sum_eq_covariance L β hβ p
    (nativeTimeTranslateIndex q time)]
  exact nativeReplicaComponentFiber_sum_regroup p (nativeTimeTranslateIndex q time) _

theorem su3_wilson_component_fiber_pointwise_localization
    {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 < β)
    (p q : NativePlaquetteIndex L)
    (hp : p ∈ nativePlaquetteSet L) (hq : q ∈ nativePlaquetteSet L) (hpq : p ≠ q)
    (hsmall : su3SmallBetaRatio β ≤ 1 / 5)
    {C : Finset (NativePlaquetteIndex L)}
    (hCimage : C ∈ (nativeConnectedReplicaClusters p q).image
      (fun x => nativeReplicaMarkedComponent x.1 x.2 p q)) :
    |∑ x ∈ nativeReplicaComponentFiber p q C,
        su3WilsonModel.normalizedConnectedReplicaClusterWeight β p q x| ≤
      su3SmallBetaShellCharge β C := by
  have ha1 : Real.exp (|β| * 2) - 1 ≤ 1 := by
    have hexp1028 : 1 ≤ Real.exp (1028 * β) := Real.one_le_exp (by positivity)
    have ha_nonneg : 0 ≤ Real.exp (β * 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have h1 : (257 : ℝ) ^ 2 * 4 * Real.exp (1028 * β) * (Real.exp (β * 2) - 1) ≤ 1 / 5 := by
      simpa [su3SmallBetaRatio, nativeSmallBetaRatio, mul_assoc] using hsmall
    rw [abs_of_nonneg hβ.le]
    nlinarith [hexp1028, ha_nonneg]
  have hbound := su3WilsonModel.replicaComponentFiber_abs_sum_le_geometric_charge
    β hβ hp hq hpq hCimage ha1
  simpa [su3SmallBetaShellCharge, nativeSmallBetaShellCharge, abs_of_nonneg hβ.le] using hbound

private theorem periodicTimeDistance_eq_zero_of_timeTranslate_eq
    {L : ℕ} [NeZero L] {p q : NativePlaquetteIndex L}
    (hpq0 : p.1 0 = q.1 0) {time : ℕ}
    (heq : p = nativeTimeTranslateIndex q time) :
    nativePeriodicTimeDistance L time = 0 := by
  have h0 : p.1 0 = (nativeTimeTranslateIndex q time).1 0 := congrArg (fun r => r.1 0) heq
  simp only [nativeTimeTranslateIndex, nativeTimeTranslateSite, Function.update_self] at h0
  have hcast : (time : ZMod L) = 0 := by linear_combination -h0 + hpq0
  have hdvd : L ∣ time := (ZMod.natCast_eq_zero_iff time L).mp hcast
  unfold nativePeriodicTimeDistance
  rw [Nat.mod_eq_zero_of_dvd hdvd]
  simp

/-- Unconditional small-`β` uniform-in-volume periodic exponential clustering on the
literal `SU(3)` finite Wilson Gibbs measure `su3FiniteWilsonProbability L β hβ`. -/
theorem su3_wilson_small_beta_mixed_periodic_clustering
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 < β)
    (hsmall : su3SmallBetaRatio β ≤ 1 / 5)
    (p q : NativePlaquetteIndex L)
    (hp : p ∈ nativePlaquetteSet L)
    (hq : q ∈ nativePlaquetteSet L)
    (hpq0 : p.1 0 = q.1 0) (time : ℕ) :
    |su3FiniteWilsonCovariance L β hβ.le
        (su3PlaquetteObservable p) (su3PlaquetteTimeTranslate q time)| ≤
      su3SmallBetaAmplitude β *
        Real.exp (-su3SmallBetaMassRate β * (nativePeriodicTimeDistance L time : ℝ)) := by
  let q' : NativePlaquetteIndex L := nativeTimeTranslateIndex q time
  have hq' : q' ∈ nativePlaquetteSet L := by
    simpa [q', nativePlaquetteSet, nativeTimeTranslateIndex] using hq
  by_cases hpq : p = q'
  · have hd0 : nativePeriodicTimeDistance L time = 0 :=
      periodicTimeDistance_eq_zero_of_timeTranslate_eq hpq0 hpq
    rw [hd0]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    have hcov : |su3FiniteWilsonCovariance L β hβ.le
        (su3PlaquetteObservable p) (su3PlaquetteTimeTranslate q time)| ≤ 2 :=
      su3_wilson_plaquette_covariance_abs_le_two L β hβ.le p q'
    exact hcov.trans (two_le_nativeSmallBetaAmplitude hβ hsmall)
  · rw [su3_wilson_covariance_eq_component_fiber_sum L β hβ.le p q time]
    calc
      |∑ C ∈ (nativeConnectedReplicaClusters p q').image
          (fun x => nativeReplicaMarkedComponent x.1 x.2 p q'),
          ∑ x ∈ nativeReplicaComponentFiber p q' C,
            su3WilsonModel.normalizedConnectedReplicaClusterWeight β p q' x| ≤
          ∑ C ∈ (nativeConnectedReplicaClusters p q').image
            (fun x => nativeReplicaMarkedComponent x.1 x.2 p q'),
            |∑ x ∈ nativeReplicaComponentFiber p q' C,
              su3WilsonModel.normalizedConnectedReplicaClusterWeight β p q' x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ C ∈ (nativeConnectedReplicaClusters p q').image
            (fun x => nativeReplicaMarkedComponent x.1 x.2 p q'),
            su3SmallBetaShellCharge β C := by
        apply Finset.sum_le_sum
        intro C hC
        exact su3_wilson_component_fiber_pointwise_localization β hβ p q' hp hq' hpq hsmall hC
      _ ≤ su3SmallBetaAmplitude β *
          Real.exp (-su3SmallBetaMassRate β * (nativePeriodicTimeDistance L time : ℝ)) :=
        native_wilson_mixed_shell_charge_sum_le β hβ hsmall p q hp hq hpq0 time

/-- Diagonal periodic small-`β` clustering specialization (`q = p`) on literal `SU(3)`. -/
theorem su3_wilson_small_beta_periodic_clustering
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 < β)
    (hsmall : su3SmallBetaRatio β ≤ 1 / 5)
    (p : NativePlaquetteIndex L) (hp : p ∈ nativePlaquetteSet L) (time : ℕ) :
    |su3FiniteWilsonCovariance L β hβ.le
        (su3PlaquetteObservable p) (su3PlaquetteTimeTranslate p time)| ≤
      su3SmallBetaAmplitude β *
        Real.exp (-su3SmallBetaMassRate β * (nativePeriodicTimeDistance L time : ℝ)) :=
  su3_wilson_small_beta_mixed_periodic_clustering L β hβ hsmall p p hp hp rfl time

/-- Uniform-in-`L` periodic susceptibility (`ℓ¹`) bound for literal `SU(3)` at small `β`. -/
theorem su3_wilson_small_beta_periodic_susceptibility_bound
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 < β)
    (hsmall : su3SmallBetaRatio β ≤ 1 / 5)
    (p q : NativePlaquetteIndex L)
    (hp : p ∈ nativePlaquetteSet L) (hq : q ∈ nativePlaquetteSet L)
    (hpq0 : p.1 0 = q.1 0) :
    (∑ t : Fin L,
      |su3FiniteWilsonCovariance L β hβ.le
          (su3PlaquetteObservable p) (su3PlaquetteTimeTranslate q t.1)|) ≤
      su3SmallBetaAmplitude β *
        ((1 + Real.exp (-su3SmallBetaMassRate β)) /
          (1 - Real.exp (-su3SmallBetaMassRate β))) := by
  have hC : 0 ≤ su3SmallBetaAmplitude β := nativeSmallBetaAmplitude_nonneg hβ hsmall
  have hm : 0 < su3SmallBetaMassRate β := nativeSmallBetaMassRate_pos hβ hsmall
  calc
    (∑ t : Fin L,
      |su3FiniteWilsonCovariance L β hβ.le
          (su3PlaquetteObservable p) (su3PlaquetteTimeTranslate q t.1)|) ≤
        ∑ t : Fin L, su3SmallBetaAmplitude β *
          Real.exp (-su3SmallBetaMassRate β * (nativePeriodicTimeDistance L t.1 : ℝ)) :=
      Finset.sum_le_sum fun t _ =>
        su3_wilson_small_beta_mixed_periodic_clustering L β hβ hsmall p q hp hq hpq0 t.1
    _ = su3SmallBetaAmplitude β *
        ∑ t : Fin L, Real.exp (-su3SmallBetaMassRate β * (nativePeriodicTimeDistance L t.1 : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ su3SmallBetaAmplitude β *
        ((1 + Real.exp (-su3SmallBetaMassRate β)) / (1 - Real.exp (-su3SmallBetaMassRate β))) :=
      mul_le_mul_of_nonneg_left (nativePeriodicTimeDistance_exp_sum_le L hm) hC

/-! ### Infinite-lattice `ℤ⁴` subsequential weak limit for literal SU(3) -/

abbrev SU3InfiniteLinks := NativeInfiniteSite → Fin 4 → SU3Matrix

def su3PeriodicLinkExtension (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L) :
    SU3InfiniteLinks :=
  fun x μ => links (nativePeriodicSiteProj L x) μ

@[fun_prop]
theorem su3_periodic_link_extension_continuous (L : ℕ) :
    Continuous (su3PeriodicLinkExtension L) := by
  unfold su3PeriodicLinkExtension
  apply continuous_pi; intro x
  apply continuous_pi; intro μ
  exact (continuous_apply μ).comp (continuous_apply (nativePeriodicSiteProj L x))

@[fun_prop]
theorem su3_periodic_link_extension_measurable (L : ℕ) :
    Measurable (su3PeriodicLinkExtension L) := by
  unfold su3PeriodicLinkExtension
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  exact (measurable_pi_apply μ).comp (measurable_pi_apply (nativePeriodicSiteProj L x))

def su3WilsonInfiniteProbability (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    ProbabilityMeasure SU3InfiniteLinks :=
  (su3FiniteWilsonProbability L β hβ).map (su3_periodic_link_extension_measurable L).aemeasurable

def su3WilsonGrowingVolumeProbability (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    ProbabilityMeasure SU3InfiniteLinks :=
  su3WilsonInfiniteProbability (n + 1) β hβ

def su3InfinitePlaquette (links : SU3InfiniteLinks) (x : NativeInfiniteSite) (μ ν : Fin 4) :
    SU3Matrix :=
  links x μ * links (Function.update x μ (x μ + 1)) ν *
    (links (Function.update x ν (x ν + 1)) μ)⁻¹ * (links x ν)⁻¹

def su3InfinitePlaquetteObservable (p : NativeInfinitePlaquetteIndex) : SU3InfiniteLinks → ℝ :=
  fun links => su3ClassCost (su3InfinitePlaquette links p.1 p.2.1 p.2.2)

@[fun_prop]
theorem su3_infinite_plaquette_continuous (x : NativeInfiniteSite) (μ ν : Fin 4) :
    Continuous (fun links : SU3InfiniteLinks => su3InfinitePlaquette links x μ ν) := by
  unfold su3InfinitePlaquette
  have h1 : Continuous (fun links : SU3InfiniteLinks => links x μ) :=
    (continuous_apply μ).comp (continuous_apply x)
  have h2 : Continuous (fun links : SU3InfiniteLinks => links (Function.update x μ (x μ + 1)) ν) :=
    (continuous_apply ν).comp (continuous_apply (Function.update x μ (x μ + 1)))
  have h3 : Continuous (fun links : SU3InfiniteLinks => (links (Function.update x ν (x ν + 1)) μ)⁻¹) :=
    Continuous.inv ((continuous_apply μ).comp (continuous_apply (Function.update x ν (x ν + 1))))
  have h4 : Continuous (fun links : SU3InfiniteLinks => (links x ν)⁻¹) :=
    Continuous.inv ((continuous_apply ν).comp (continuous_apply x))
  exact ((h1.mul h2).mul h3).mul h4

@[fun_prop]
theorem su3_infinite_plaquette_observable_continuous (p : NativeInfinitePlaquetteIndex) :
    Continuous (su3InfinitePlaquetteObservable p) :=
  su3_class_cost_continuous.comp (su3_infinite_plaquette_continuous p.1 p.2.1 p.2.2)

def su3InfiniteBoundedPlaquetteObservable (p : NativeInfinitePlaquetteIndex) :
    BoundedContinuousFunction SU3InfiniteLinks ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨su3InfinitePlaquetteObservable p, su3_infinite_plaquette_observable_continuous p⟩

def su3LimitCovariance (μ : ProbabilityMeasure SU3InfiniteLinks)
    (f g : BoundedContinuousFunction SU3InfiniteLinks ℝ) : ℝ :=
  (∫ x, (f * g) x ∂(μ : Measure SU3InfiniteLinks)) -
    (∫ x, f x ∂(μ : Measure SU3InfiniteLinks)) *
    (∫ x, g x ∂(μ : Measure SU3InfiniteLinks))

theorem su3_infinite_plaquette_periodic_correspondence
    (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : NativeInfiniteSite) (μ ν : Fin 4) :
    su3InfinitePlaquette (su3PeriodicLinkExtension L links) x μ ν =
      fourDimensionalPlaquette links (nativePeriodicSiteProj L x) μ ν := by
  unfold su3InfinitePlaquette fourDimensionalPlaquette fourDimensionalShift su3PeriodicLinkExtension
  rw [native_periodic_site_proj_update L x μ (x μ + 1),
    native_periodic_site_proj_update L x ν (x ν + 1)]
  simp only [nativePeriodicSiteProj, Int.cast_add, Int.cast_one]

theorem su3_infinite_plaquette_observable_periodic_correspondence
    (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L)
    (p : NativeInfinitePlaquetteIndex) :
    su3InfinitePlaquetteObservable p (su3PeriodicLinkExtension L links) =
      su3PlaquetteObservable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2) links := by
  unfold su3InfinitePlaquetteObservable su3PlaquetteObservable
  change su3ClassCost (su3InfinitePlaquette (su3PeriodicLinkExtension L links) p.1 p.2.1 p.2.2) =
    su3ClassCost (fourDimensionalPlaquette links (nativePeriodicSiteProj L p.1) p.2.1 p.2.2)
  rw [su3_infinite_plaquette_periodic_correspondence]

theorem su3_infinite_time_translate_periodic_correspondence
    (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L)
    (p : NativeInfinitePlaquetteIndex) (time : ℕ) :
    su3InfinitePlaquetteObservable (nativeInfiniteTimeTranslateIndex p time)
        (su3PeriodicLinkExtension L links) =
      su3PlaquetteTimeTranslate (nativePeriodicSiteProj L p.1, p.2.1, p.2.2) time links := by
  rw [su3_infinite_plaquette_observable_periodic_correspondence]
  unfold nativeInfiniteTimeTranslateIndex nativeInfiniteTimeTranslateSite
    su3PlaquetteTimeTranslate nativeTimeTranslateIndex nativeTimeTranslateSite
  rw [native_periodic_site_proj_update]
  simp [nativePeriodicSiteProj]

private theorem su3_infinite_pushforward_integral_eq
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (f : BoundedContinuousFunction SU3InfiniteLinks ℝ) :
    (∫ x : SU3InfiniteLinks, f x ∂((su3WilsonInfiniteProbability L β hβ :
        ProbabilityMeasure SU3InfiniteLinks) : Measure SU3InfiniteLinks)) =
      ∫ links : FourDimensionalGroupLinks SU3Matrix L,
        f (su3PeriodicLinkExtension L links)
        ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
  unfold su3WilsonInfiniteProbability
  rw [ProbabilityMeasure.toMeasure_map]
  exact MeasureTheory.integral_map
    (su3_periodic_link_extension_measurable L).aemeasurable
    f.continuous.aestronglyMeasurable

theorem su3_limit_covariance_eq_finite (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (p q : NativeInfinitePlaquetteIndex) (t : ℕ) :
    su3LimitCovariance (su3WilsonInfiniteProbability L β hβ)
        (su3InfiniteBoundedPlaquetteObservable p)
        (su3InfiniteBoundedPlaquetteObservable (nativeInfiniteTimeTranslateIndex q t)) =
      su3FiniteWilsonCovariance L β hβ
        (su3PlaquetteObservable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2))
        (su3PlaquetteTimeTranslate (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t) := by
  let fp := su3InfiniteBoundedPlaquetteObservable p
  let fq := su3InfiniteBoundedPlaquetteObservable (nativeInfiniteTimeTranslateIndex q t)
  let gp := su3PlaquetteObservable (nativePeriodicSiteProj L p.1, p.2.1, p.2.2)
  let gq := su3PlaquetteTimeTranslate (nativePeriodicSiteProj L q.1, q.2.1, q.2.2) t
  have hpEq : ∀ links : FourDimensionalGroupLinks SU3Matrix L,
      fp (su3PeriodicLinkExtension L links) = gp links := fun links =>
    su3_infinite_plaquette_observable_periodic_correspondence L links p
  have hqEq : ∀ links : FourDimensionalGroupLinks SU3Matrix L,
      fq (su3PeriodicLinkExtension L links) = gq links := fun links =>
    su3_infinite_time_translate_periodic_correspondence L links q t
  have hpMap :
      (∫ x : SU3InfiniteLinks, fp x ∂((su3WilsonInfiniteProbability L β hβ :
        ProbabilityMeasure SU3InfiniteLinks) : Measure SU3InfiniteLinks)) =
      ∫ links : FourDimensionalGroupLinks SU3Matrix L, gp links
        ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
    rw [su3_infinite_pushforward_integral_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall hpEq)
  have hqMap :
      (∫ x : SU3InfiniteLinks, fq x ∂((su3WilsonInfiniteProbability L β hβ :
        ProbabilityMeasure SU3InfiniteLinks) : Measure SU3InfiniteLinks)) =
      ∫ links : FourDimensionalGroupLinks SU3Matrix L, gq links
        ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
    rw [su3_infinite_pushforward_integral_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall hqEq)
  have hpqMap :
      (∫ x : SU3InfiniteLinks, (fp * fq) x ∂((su3WilsonInfiniteProbability L β hβ :
        ProbabilityMeasure SU3InfiniteLinks) : Measure SU3InfiniteLinks)) =
      ∫ links : FourDimensionalGroupLinks SU3Matrix L, (gp * gq) links
        ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
    rw [su3_infinite_pushforward_integral_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun links => ?_)
    simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    rw [hpEq links, hqEq links]
  unfold su3LimitCovariance su3FiniteWilsonCovariance
  change (∫ x : SU3InfiniteLinks, (fp * fq) x ∂_) -
      (∫ x : SU3InfiniteLinks, fp x ∂_) * (∫ x : SU3InfiniteLinks, fq x ∂_) =
    (∫ links, (gp * gq) links ∂_) - (∫ links, gp links ∂_) * (∫ links, gq links ∂_)
  rw [hpqMap, hpMap, hqMap]

theorem su3_wilson_subsequence_with_plaquette_covariances (β : ℝ) (hβ : 0 ≤ β) :
    ∃ muInf : ProbabilityMeasure SU3InfiniteLinks, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (su3WilsonGrowingVolumeProbability β hβ ∘ φ) atTop (𝓝 muInf) ∧
      ∀ p q : NativeInfinitePlaquetteIndex, ∀ t : ℕ,
        Tendsto (fun n => su3LimitCovariance (su3WilsonGrowingVolumeProbability β hβ (φ n))
            (su3InfiniteBoundedPlaquetteObservable p)
            (su3InfiniteBoundedPlaquetteObservable (nativeInfiniteTimeTranslateIndex q t)))
          atTop
          (𝓝 (su3LimitCovariance muInf
            (su3InfiniteBoundedPlaquetteObservable p)
            (su3InfiniteBoundedPlaquetteObservable (nativeInfiniteTimeTranslateIndex q t)))) := by
  have hmem : ∀ n : ℕ, su3WilsonGrowingVolumeProbability β hβ n ∈
      (Set.univ : Set (ProbabilityMeasure SU3InfiniteLinks)) := fun _ => Set.mem_univ _
  rcases isCompact_univ.tendsto_subseq hmem with ⟨muInf, _, φ, hφ, hconv⟩
  refine ⟨muInf, φ, hφ, hconv, fun p q t => ?_⟩
  have hAll := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).1 hconv
  exact (hAll (_ * _)).sub ((hAll _).mul (hAll _))

/-- Unconditional infinite-volume `ℤ⁴` weak-limit all-times exponential clustering for
literal `SU(3)` Wilson lattice gauge theory at small coupling (`β > 0`, `su3SmallBetaRatio β ≤ 1/5`). -/
theorem su3_wilson_small_beta_mixed_infinite_clustering
    (β : ℝ) (hβ : 0 < β)
    (hsmall : su3SmallBetaRatio β ≤ 1 / 5)
    (p q : NativeInfinitePlaquetteIndex)
    (hp : p.2.1 < p.2.2) (hq : q.2.1 < q.2.2) (hpq0 : p.1 0 = q.1 0) :
    ∃ muInf : ProbabilityMeasure SU3InfiniteLinks, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (su3WilsonGrowingVolumeProbability β hβ.le ∘ φ) atTop (𝓝 muInf) ∧
      ∀ t : ℕ,
        |su3LimitCovariance muInf
            (su3InfiniteBoundedPlaquetteObservable p)
            (su3InfiniteBoundedPlaquetteObservable (nativeInfiniteTimeTranslateIndex q t))| ≤
          su3SmallBetaAmplitude β * Real.exp (-su3SmallBetaMassRate β * (t : ℝ)) := by
  obtain ⟨muInf, φ, hφ, hconv, hcov⟩ := su3_wilson_subsequence_with_plaquette_covariances β hβ.le
  refine ⟨muInf, φ, hφ, hconv, fun t => ?_⟩
  apply le_of_tendsto (hcov p q t).abs
  have hev : ∀ᶠ n in atTop, 2 * t ≤ φ n + 1 := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (2 * t))] with n hn
    omega
  filter_upwards [hev] with n hn
  change |su3LimitCovariance (su3WilsonInfiniteProbability (φ n + 1) β hβ.le) _ _| ≤ _
  rw [su3_limit_covariance_eq_finite]
  let pL : NativePlaquetteIndex (φ n + 1) := (nativePeriodicSiteProj (φ n + 1) p.1, p.2.1, p.2.2)
  let qL : NativePlaquetteIndex (φ n + 1) := (nativePeriodicSiteProj (φ n + 1) q.1, q.2.1, q.2.2)
  have hpL : pL ∈ nativePlaquetteSet (φ n + 1) := by simp [pL, nativePlaquetteSet, hp]
  have hqL : qL ∈ nativePlaquetteSet (φ n + 1) := by simp [qL, nativePlaquetteSet, hq]
  have hpq0L : pL.1 0 = qL.1 0 := by simp [pL, qL, nativePeriodicSiteProj, hpq0]
  have hbound := su3_wilson_small_beta_mixed_periodic_clustering
    (φ n + 1) β hβ hsmall pL qL hpL hqL hpq0L t
  rwa [nativePeriodicTimeDistance_eq_of_two_mul_le (Nat.succ_pos _) hn] at hbound

end

end RequestProject.YangMills
