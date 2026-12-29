import Mathlib
import YangMills.LiteralSU3SiteHyperplaneOSShift

/-!
# Cutoff-Indexed SU(3) Heterogeneous-Cylinder Bridge

## Source Attribution
- **External sources (physics / constructive QFT):**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (finite-lattice site-hyperplane reflection positivity for Wilson gauge theory).
  - K. Osterwalder and R. Schrader, "Axioms for Euclidean Green's Functions",
    *Communications in Mathematical Physics* 31 (1973), 83–112,
    DOI `10.1007/BF01645738`
    (OS reflection positivity on finite-prefix cylinder observables).
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (Wilson lattice plaquette action).
- **DASHI prior art reused:**
  - `YangMills.LiteralSU3SiteHyperplaneOSRP` (`su3FiniteWilsonProbability`,
    `su3SiteTimeReflectLinks`, `isSU3PosOrBdryCoord`,
    `su3_wilson_site_hyperplane_reflection_positivity`).
  - `YangMills.LiteralSU3SiteHyperplaneOSGram` (`SU3PosHalfObservable`).
  - `YangMills.LiteralSU3SiteHyperplaneOSShift` (`SU3MarginObservable`,
    `SU3MarginObservable.toPosHalf`).
  - Modeled directly on `YangMills.CMP119SelectedHeterogeneousCylinderLaw`,
    `YangMills.CountableObservableMarginals`, and
    `YangMills.ProjectiveCylinderPhysicalReflectionWeld` (not imported directly
    because their upstream files `WilsonCountableStoneWeierstrass.lean` and
    `ProjectiveCylinderMeasure.lean` currently fail to build on Lean 4.28.0).
- **Scope boundary:**
  - Cutoff `k : ℕ` is indexed with `M := k + 2` (so `2 ≤ M` and `L = 2 * M > 1`).
  - This file pushes `su3FiniteWilsonProbability (2 * (k + 2)) (β k) (hβ k)` onto
    `SU3HeterogeneousCylinderState := ℕ → Set.Icc (-1 : ℝ) 1` along a paired
    positive/reflected family of `SU3PosHalfObservable (k + 2)` (or
    `SU3MarginObservable (k + 2) K`) observables, proves finite-cutoff
    projective consistency, and proves finite-cutoff OS2 positivity on
    `SU3PositivePrefixTest` using `su3_wilson_site_hyperplane_reflection_positivity`.
  - It keeps `su3SiteTimeReflectLinks` separate from `fourDimensionalEvenTimeReflectLinks`
    and does NOT claim continuum/cutoff limits of expectations, finite-torus
    Gram contraction, transfer-matrix positivity, clustering, spectral gap, or
    Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

section PairedRawObservables

/-- Interleave a countable family of positive-half `SU(3)` observables at cutoff
`M = k + 2` (`2 ≤ M`) with their site-hyperplane time reflections:
even indices `2 * j` evaluate `(rawPos k j).toFun links`, and odd indices
`2 * j + 1` evaluate `(rawPos k j).toFun (su3SiteTimeReflectLinks (2 * (k + 2)) links)`. -/
noncomputable def su3PairedRawObservable
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (k i : ℕ) (links : FourDimensionalGroupLinks SU3Matrix (2 * (k + 2))) : ℝ :=
  if i % 2 = 0 then
    (rawPos k (i / 2)).toFun links
  else
    (rawPos k (i / 2)).toFun (su3SiteTimeReflectLinks (2 * (k + 2)) links)

theorem su3PairedRawObservable_measurable
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (k i : ℕ) :
    Measurable (su3PairedRawObservable rawPos k i) := by
  unfold su3PairedRawObservable
  by_cases hi : i % 2 = 0
  · simp only [hi, ↓reduceIte]
    exact (rawPos k (i / 2)).measurable
  · simp only [hi, ↓reduceIte]
    exact (rawPos k (i / 2)).measurable.comp (su3SiteTimeReflectLinks_measurable (2 * (k + 2)))

theorem su3PairedRawObservable_even
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (k j : ℕ) (links : FourDimensionalGroupLinks SU3Matrix (2 * (k + 2))) :
    su3PairedRawObservable rawPos k (2 * j) links =
      (rawPos k j).toFun links := by
  unfold su3PairedRawObservable
  have heven : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  simp only [heven, ↓reduceIte, hdiv]

theorem su3PairedRawObservable_odd
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (k j : ℕ) (links : FourDimensionalGroupLinks SU3Matrix (2 * (k + 2))) :
    su3PairedRawObservable rawPos k (2 * j + 1) links =
      (rawPos k j).toFun (su3SiteTimeReflectLinks (2 * (k + 2)) links) := by
  unfold su3PairedRawObservable
  have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp only [hodd, ↓reduceIte, hdiv]

/-- Specialize `su3PairedRawObservable` to interior-margin observables
`SU3MarginObservable (k + 2) K` via `SU3MarginObservable.toPosHalf`. -/
noncomputable def su3PairedMarginRawObservable
    (K : ℕ)
    (rawMargin : ∀ k : ℕ, ℕ → SU3MarginObservable (k + 2) K) :
    ∀ k : ℕ, ℕ → FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)) → ℝ :=
  su3PairedRawObservable (fun k j => SU3MarginObservable.toPosHalf K (rawMargin k j))

end PairedRawObservables

section HeterogeneousCylinderPushforward

/-- Closed unit interval `[-1, 1]` for bounded `tanh`-compressed Wilson coordinates. -/
abbrev SU3WilsonUnitInterval := Set.Icc (-1 : ℝ) 1

noncomputable instance : CompactSpace SU3WilsonUnitInterval :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Common compact countable cylinder cube `[-1, 1]^ℕ` shared across cutoffs. -/
abbrev SU3HeterogeneousCylinderState := ℕ → SU3WilsonUnitInterval

/-- Canonical continuous real coordinate on `SU3HeterogeneousCylinderState`. -/
def su3HeterogeneousCylinderCoordinate (i : ℕ) :
    C(SU3HeterogeneousCylinderState, ℝ) where
  toFun := fun z => (z i).1
  continuous_toFun := by fun_prop

/-- The common cube coordinates separate points tautologically. -/
theorem su3HeterogeneousCylinderCoordinateMap_injective :
    Function.Injective
      (fun z : SU3HeterogeneousCylinderState =>
        fun i => su3HeterogeneousCylinderCoordinate i z) := by
  intro x y hxy
  funext i
  apply Subtype.ext
  exact congrFun hxy i

/-- Bounded `tanh`-cube coordinate map for literal `SU(3)` link fields at cutoff
`M = k + 2` (`2 ≤ M`, `L = 2 * M > 1`). -/
noncomputable def su3HeterogeneousCutoffTanhCubeMap
    (raw : ∀ k : ℕ, ℕ → FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)) → ℝ)
    (k : ℕ) :
    FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)) → SU3HeterogeneousCylinderState :=
  fun links i =>
    ⟨Real.tanh (raw k i links), by
      constructor
      · exact le_of_lt (Real.neg_one_lt_tanh (raw k i links))
      · exact le_of_lt (Real.tanh_lt_one (raw k i links))⟩

theorem su3HeterogeneousCutoffTanhCubeMap_measurable
    (raw : ∀ k : ℕ, ℕ → FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)) → ℝ)
    (hMeas : ∀ k i, Measurable (raw k i))
    (k : ℕ) :
    Measurable (su3HeterogeneousCutoffTanhCubeMap raw k) := by
  apply measurable_pi_lambda
  intro i
  apply Measurable.subtype_mk
  have htanh : Continuous Real.tanh := by
    have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  exact htanh.measurable.comp (hMeas k i)

/-- Push the literal `SU(3)` finite-torus Wilson Gibbs probability measure
`su3FiniteWilsonProbability (2 * (k + 2)) (β k) (hβ k)` onto `SU3HeterogeneousCylinderState`. -/
noncomputable def su3HeterogeneousCylinderPushforward
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (raw : ∀ k : ℕ, ℕ → FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)) → ℝ)
    (hMeas : ∀ k i, Measurable (raw k i))
    (k : ℕ) :
    ProbabilityMeasure SU3HeterogeneousCylinderState :=
  ⟨((su3FiniteWilsonProbability (2 * (k + 2)) (β k) (hβ k) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)))).map
        (su3HeterogeneousCutoffTanhCubeMap raw k),
    (Measure.isProbabilityMeasure_map_iff
      (su3HeterogeneousCutoffTanhCubeMap_measurable raw hMeas k).aemeasurable).2
      inferInstance⟩

/-- Cutoff-indexed `SU(3)` Wilson Gibbs family on the common compact cylinder cube. -/
noncomputable def su3HeterogeneousCylinderCutoffLaw
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (raw : ∀ k : ℕ, ℕ → FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)) → ℝ)
    (hMeas : ∀ k i, Measurable (raw k i)) :
    ℕ → ProbabilityMeasure SU3HeterogeneousCylinderState :=
  fun k => su3HeterogeneousCylinderPushforward β hβ raw hMeas k

/-- First `m` real coordinates of `SU3HeterogeneousCylinderState`. -/
def su3HeterogeneousPrefixMap (m : ℕ) (z : SU3HeterogeneousCylinderState) : Fin m → ℝ :=
  fun i => su3HeterogeneousCylinderCoordinate i.1 z

theorem su3HeterogeneousPrefixMap_continuous (m : ℕ) :
    Continuous (su3HeterogeneousPrefixMap m) := by
  apply continuous_pi
  intro i
  exact (su3HeterogeneousCylinderCoordinate i.1).continuous

theorem su3HeterogeneousPrefixMap_measurable (m : ℕ) :
    Measurable (su3HeterogeneousPrefixMap m) :=
  (su3HeterogeneousPrefixMap_continuous m).measurable

/-- Canonical restriction from `n` real coordinates to the first `m`. -/
def su3FinPrefixProjection (m n : ℕ) (h : m ≤ n) : (Fin n → ℝ) → (Fin m → ℝ) :=
  fun x i => x ⟨i.1, lt_of_lt_of_le i.2 h⟩

theorem su3FinPrefixProjection_measurable (m n : ℕ) (h : m ≤ n) :
    Measurable (su3FinPrefixProjection m n h) := by
  have hc : Continuous (su3FinPrefixProjection m n h) :=
    continuous_pi fun i => continuous_apply (⟨i.1, lt_of_lt_of_le i.2 h⟩ : Fin n)
  exact hc.measurable

/-- Selected `m`-dimensional marginal of the literal `SU(3)` heterogeneous-cylinder
law at cutoff `k` (`M = k + 2`). -/
noncomputable def su3HeterogeneousMarginal
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (raw : ∀ k : ℕ, ℕ → FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)) → ℝ)
    (hMeas : ∀ k i, Measurable (raw k i))
    (m k : ℕ) : ProbabilityMeasure (Fin m → ℝ) :=
  (su3HeterogeneousCylinderCutoffLaw β hβ raw hMeas k).map
    (su3HeterogeneousPrefixMap_measurable m).aemeasurable

/-- Finite-cutoff projective consistency for `su3HeterogeneousMarginal`. -/
theorem su3HeterogeneousMarginal_projective
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (raw : ∀ k : ℕ, ℕ → FourDimensionalGroupLinks SU3Matrix (2 * (k + 2)) → ℝ)
    (hMeas : ∀ k i, Measurable (raw k i))
    (m n : ℕ) (h : m ≤ n) (k : ℕ) :
    (su3HeterogeneousMarginal β hβ raw hMeas n k).map
        (su3FinPrefixProjection_measurable m n h).aemeasurable =
      su3HeterogeneousMarginal β hβ raw hMeas m k := by
  apply Subtype.ext
  change Measure.map (su3FinPrefixProjection m n h)
      (Measure.map (su3HeterogeneousPrefixMap n)
        ((su3HeterogeneousCylinderCutoffLaw β hβ raw hMeas k :
          ProbabilityMeasure SU3HeterogeneousCylinderState) :
          Measure SU3HeterogeneousCylinderState)) =
    Measure.map (su3HeterogeneousPrefixMap m)
      ((su3HeterogeneousCylinderCutoffLaw β hβ raw hMeas k :
        ProbabilityMeasure SU3HeterogeneousCylinderState) :
        Measure SU3HeterogeneousCylinderState)
  rw [Measure.map_map (su3FinPrefixProjection_measurable m n h)
    (su3HeterogeneousPrefixMap_measurable n)]
  have hcomp :
      su3FinPrefixProjection m n h ∘ su3HeterogeneousPrefixMap n =
        su3HeterogeneousPrefixMap m := by
    funext z i
    rfl
  rw [hcomp]

end HeterogeneousCylinderPushforward

section E1ReflectionAdapter

/-- Smallest typed family of bounded finite-prefix positive-half cylinder tests:
a finite arity `N : ℕ` together with a `BoundedContinuousFunction (Fin N → ℝ) ℝ`. -/
abbrev SU3PositivePrefixTest :=
  Σ N : ℕ, BoundedContinuousFunction (Fin N → ℝ) ℝ

private def su3EvenPrefixMap (m N : ℕ) (x : Fin m → ℝ) : Fin N → ℝ :=
  fun j => if h : 2 * j.1 + 1 < m then x ⟨2 * j.1, by omega⟩ else 0

private def su3OddPrefixMap (m N : ℕ) (x : Fin m → ℝ) : Fin N → ℝ :=
  fun j => if h : 2 * j.1 + 1 < m then x ⟨2 * j.1 + 1, h⟩ else 0

private theorem su3EvenPrefixMap_continuous (m N : ℕ) :
    Continuous (su3EvenPrefixMap m N) := by
  refine continuous_pi fun j => ?_
  dsimp only [su3EvenPrefixMap]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

private theorem su3OddPrefixMap_continuous (m N : ℕ) :
    Continuous (su3OddPrefixMap m N) := by
  refine continuous_pi fun j => ?_
  dsimp only [su3OddPrefixMap]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- Evaluate a `SU3PositivePrefixTest` on the positive-half (even) coordinates of `Fin m → ℝ`. -/
def su3PositivePrefixEval (m : ℕ) (t : SU3PositivePrefixTest) :
    BoundedContinuousFunction (Fin m → ℝ) ℝ :=
  t.2.compContinuous ⟨su3EvenPrefixMap m t.1, su3EvenPrefixMap_continuous m t.1⟩

/-- Evaluate a `SU3PositivePrefixTest` on the time-reflected (odd) coordinates of `Fin m → ℝ`. -/
def su3ReflectedPrefixEval (m : ℕ) (t : SU3PositivePrefixTest) :
    BoundedContinuousFunction (Fin m → ℝ) ℝ :=
  t.2.compContinuous ⟨su3OddPrefixMap m t.1, su3OddPrefixMap_continuous m t.1⟩

/-- Reflected product on `SU3PositivePrefixTest` at prefix length `m`. -/
def su3PrefixReflectedProduct (m : ℕ) (left right : SU3PositivePrefixTest) :
    BoundedContinuousFunction (Fin m → ℝ) ℝ :=
  su3ReflectedPrefixEval m left * su3PositivePrefixEval m right

/-- **Finite-cutoff OS2 positivity** for the literal `SU(3)` heterogeneous-cylinder
bridge at any cutoff `k` (`M = k + 2 ≥ 2`, `L = 2 * M > 1`), proved from
`su3_wilson_site_hyperplane_reflection_positivity` with no continuum-limit,
Gram-contraction, or Clay-promotion assumptions. -/
theorem su3_heterogeneous_cutoff_os2
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (m r : ℕ) (tests : Fin r → SU3PositivePrefixTest) (coeff : Fin r → ℝ) (k : ℕ) :
    0 ≤ ∫ x,
      (∑ i : Fin r, ∑ j : Fin r,
        (coeff i * coeff j) • su3PrefixReflectedProduct m (tests i) (tests j)) x
      ∂(((su3HeterogeneousMarginal β hβ
          (su3PairedRawObservable rawPos) (su3PairedRawObservable_measurable rawPos) m k :
        ProbabilityMeasure (Fin m → ℝ)) : Measure (Fin m → ℝ))) := by
  let M : ℕ := k + 2
  let μGibbs : Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)) :=
    ((su3FiniteWilsonProbability (2 * M) (β k) (hβ k) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
  let cubeMap := su3HeterogeneousCutoffTanhCubeMap (su3PairedRawObservable rawPos) k
  have hcubeMeas : Measurable cubeMap :=
    su3HeterogeneousCutoffTanhCubeMap_measurable
      (su3PairedRawObservable rawPos) (su3PairedRawObservable_measurable rawPos) k
  let prefMap : SU3HeterogeneousCylinderState → (Fin m → ℝ) :=
    su3HeterogeneousPrefixMap m
  have hprefMeas : Measurable prefMap := su3HeterogeneousPrefixMap_measurable m
  have hmarg :
      (((su3HeterogeneousMarginal β hβ
          (su3PairedRawObservable rawPos) (su3PairedRawObservable_measurable rawPos) m k :
        ProbabilityMeasure (Fin m → ℝ)) : Measure (Fin m → ℝ))) =
      μGibbs.map (prefMap ∘ cubeMap) := by
    change (Measure.map prefMap (Measure.map cubeMap μGibbs)) = μGibbs.map (prefMap ∘ cubeMap)
    exact Measure.map_map hprefMeas hcubeMeas
  rw [hmarg]
  let gram : BoundedContinuousFunction (Fin m → ℝ) ℝ :=
    ∑ i : Fin r, ∑ j : Fin r,
      (coeff i * coeff j) • su3PrefixReflectedProduct m (tests i) (tests j)
  rw [MeasureTheory.integral_map (hprefMeas.comp hcubeMeas).aemeasurable
    gram.continuous.measurable.aestronglyMeasurable]
  let F : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ :=
    fun links => ∑ i : Fin r, coeff i * su3PositivePrefixEval m (tests i) (prefMap (cubeMap links))
  have hFmeas : Measurable F := by
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact measurable_const.mul
      ((su3PositivePrefixEval m (tests i)).continuous.measurable.comp (hprefMeas.comp hcubeMeas))
  have hFbound : ∃ C : ℝ, ∀ links, |F links| ≤ C := by
    refine ⟨∑ i : Fin r, |coeff i| * ‖su3PositivePrefixEval m (tests i)‖, fun links => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((su3PositivePrefixEval m (tests i)).norm_coe_le_norm _) (abs_nonneg _)
  have hpref_even (links₁ links₂ : FourDimensionalGroupLinks SU3Matrix (2 * M))
      (hEq : ∀ q, isSU3PosOrBdryCoord M q → links₁ q.1 q.2 = links₂ q.1 q.2)
      (N : ℕ) :
      su3EvenPrefixMap m N (prefMap (cubeMap links₁)) =
        su3EvenPrefixMap m N (prefMap (cubeMap links₂)) := by
    ext j
    dsimp only [su3EvenPrefixMap]
    split_ifs with hlt
    · have hev1 : prefMap (cubeMap links₁) ⟨2 * j.1, by omega⟩ =
          Real.tanh ((rawPos k j.1).toFun links₁) := by
        simp [prefMap, su3HeterogeneousPrefixMap, cubeMap, su3HeterogeneousCutoffTanhCubeMap,
          su3HeterogeneousCylinderCoordinate, su3PairedRawObservable_even]
      have hev2 : prefMap (cubeMap links₂) ⟨2 * j.1, by omega⟩ =
          Real.tanh ((rawPos k j.1).toFun links₂) := by
        simp [prefMap, su3HeterogeneousPrefixMap, cubeMap, su3HeterogeneousCutoffTanhCubeMap,
          su3HeterogeneousCylinderCoordinate, su3PairedRawObservable_even]
      rw [hev1, hev2, (rawPos k j.1).supported links₁ links₂ hEq]
    · rfl
  have hFsupp : ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
      (∀ q, isSU3PosOrBdryCoord M q → l₁ q.1 q.2 = l₂ q.1 q.2) → F l₁ = F l₂ := by
    intro l₁ l₂ hEq
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    change (tests i).2 (su3EvenPrefixMap m (tests i).1 (prefMap (cubeMap l₁))) =
      (tests i).2 (su3EvenPrefixMap m (tests i).1 (prefMap (cubeMap l₂)))
    rw [hpref_even l₁ l₂ hEq]
  have hodd_eq (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) (N : ℕ) :
      su3OddPrefixMap m N (prefMap (cubeMap links)) =
        su3EvenPrefixMap m N (prefMap (cubeMap (su3SiteTimeReflectLinks (2 * M) links))) := by
    ext j
    dsimp only [su3OddPrefixMap, su3EvenPrefixMap]
    split_ifs with hlt
    · have h1 : prefMap (cubeMap links) ⟨2 * j.1 + 1, hlt⟩ =
          Real.tanh ((rawPos k j.1).toFun (su3SiteTimeReflectLinks (2 * M) links)) := by
        simp [prefMap, su3HeterogeneousPrefixMap, cubeMap, su3HeterogeneousCutoffTanhCubeMap,
          su3HeterogeneousCylinderCoordinate, su3PairedRawObservable_odd]
        rfl
      have h2 : prefMap (cubeMap (su3SiteTimeReflectLinks (2 * M) links)) ⟨2 * j.1, by omega⟩ =
          Real.tanh ((rawPos k j.1).toFun (su3SiteTimeReflectLinks (2 * M) links)) := by
        simp [prefMap, su3HeterogeneousPrefixMap, cubeMap, su3HeterogeneousCutoffTanhCubeMap,
          su3HeterogeneousCylinderCoordinate, su3PairedRawObservable_even]
      rw [h1, h2]
    · rfl
  have hgram_eq : ∀ links : FourDimensionalGroupLinks SU3Matrix (2 * M),
      gram (prefMap (cubeMap links)) =
        F links * F (su3SiteTimeReflectLinks (2 * M) links) := by
    intro links
    have hrefl : ∀ i : Fin r,
        su3ReflectedPrefixEval m (tests i) (prefMap (cubeMap links)) =
          su3PositivePrefixEval m (tests i)
            (prefMap (cubeMap (su3SiteTimeReflectLinks (2 * M) links))) := by
      intro i
      change (tests i).2 (su3OddPrefixMap m (tests i).1 (prefMap (cubeMap links))) =
        (tests i).2 (su3EvenPrefixMap m (tests i).1
          (prefMap (cubeMap (su3SiteTimeReflectLinks (2 * M) links))))
      rw [hodd_eq]
    dsimp only [gram]
    simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
      Finset.sum_apply, smul_eq_mul, su3PrefixReflectedProduct,
      BoundedContinuousFunction.coe_mul, Pi.mul_apply, hrefl]
    dsimp only [F]
    rw [mul_comm (∑ i : Fin r, _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [Function.comp_apply, hgram_eq]
  exact su3_wilson_site_hyperplane_reflection_positivity M (β k) (hβ k) F hFmeas hFbound hFsupp

/-- Intermediate E1 heterogeneous-cylinder adapter packaging the literal `SU(3)`
cutoff laws, finite-prefix marginals, projective consistency, and finite-cutoff
OS2 positivity on `SU3PositivePrefixTest`. -/
structure SU3HeterogeneousCylinderOSAdapter where
  cutoffLaw : ℕ → ProbabilityMeasure SU3HeterogeneousCylinderState
  prefixMarginal : (m k : ℕ) → ProbabilityMeasure (Fin m → ℝ)
  prefixProjective :
    ∀ (m n : ℕ) (h : m ≤ n) (k : ℕ),
      (prefixMarginal n k).map (su3FinPrefixProjection_measurable m n h).aemeasurable =
        prefixMarginal m k
  reflectedProduct : ∀ m, SU3PositivePrefixTest → SU3PositivePrefixTest →
    BoundedContinuousFunction (Fin m → ℝ) ℝ
  cutoffPhysicalOS2 :
    ∀ (m r : ℕ) (tests : Fin r → SU3PositivePrefixTest) (coeff : Fin r → ℝ) (k : ℕ),
      0 ≤ ∫ x,
        (∑ i : Fin r, ∑ j : Fin r,
          (coeff i * coeff j) • reflectedProduct m (tests i) (tests j)) x
        ∂(((prefixMarginal m k : ProbabilityMeasure (Fin m → ℝ)) :
          Measure (Fin m → ℝ)))

/-- Construct `SU3HeterogeneousCylinderOSAdapter` for any `β ≥ 0` and any
countable family `rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)`. -/
noncomputable def su3HeterogeneousCylinderOSAdapter
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    SU3HeterogeneousCylinderOSAdapter where
  cutoffLaw := su3HeterogeneousCylinderCutoffLaw β hβ
    (su3PairedRawObservable rawPos) (su3PairedRawObservable_measurable rawPos)
  prefixMarginal := su3HeterogeneousMarginal β hβ
    (su3PairedRawObservable rawPos) (su3PairedRawObservable_measurable rawPos)
  prefixProjective := su3HeterogeneousMarginal_projective β hβ
    (su3PairedRawObservable rawPos) (su3PairedRawObservable_measurable rawPos)
  reflectedProduct := su3PrefixReflectedProduct
  cutoffPhysicalOS2 := su3_heterogeneous_cutoff_os2 β hβ rawPos

end E1ReflectionAdapter

end RequestProject.YangMills
