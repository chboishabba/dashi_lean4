import Mathlib
import Mathlib.MeasureTheory.Measure.Tilted
import YangMills.FourDimensionalCompactGroupLinks
import YangMills.FourDimensionalCompactGroupHaar
import YangMills.LiteralSU2EvenTimeReflectionGeometry
import YangMills.LiteralSU3CrossingFrobeniusRP

/-!
# Same-Object Bridge: Literal SU(3) 4D Wilson Action & Crossing Exponential

External source attribution:
* K. G. Wilson, "Confinement of Quarks",
  Physical Review D 10 (1974), 2445--2459.
  DOI: 10.1103/PhysRevD.10.2445.
* K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
  Annals of Physics 110 (1978), 440--471.
  DOI: 10.1016/0003-4916(78)90039-8.

DASHI formalization boundary:
1. Defines the literal `SU(3)` normalized Wilson plaquette class cost
   `su3ClassCost U = 1 - Re Tr(U) / 3` on `SU3Matrix := Matrix.specialUnitaryGroup (Fin 3) ℂ`,
   proves conjugacy invariance and `[0, 2]` bounds, and instantiates the genuine
   normalized 4D Wilson Gibbs `ProbabilityMeasure` (`su3FiniteWilsonProbability`)
   from `FourDimensionalCompactGroupGibbs` at every torus side `L` and coupling `β ≥ 0`.
2. Proves the exact half-holonomy factorization
   `fourDimensionalPlaquette links x μ ν = A * B⁻¹`
   on `FourDimensionalGroupLinks G L` for all groups `G`, and identifies the literal
   `SU(3)` plaquette trace `Re Tr(P) / 3` and class cost `1 - Re Tr(P) / 3` with
   `su3RelativeNormalizedTrace A B` and the 18-coordinate real Frobenius Gram
   from `LiteralSU3CrossingFrobeniusRP`.
3. Splits the literal `SU(3)` Wilson Boltzmann weight on `FourDimensionalGroupLinks SU3Matrix (2 * n)`
   along `su2EvenTimeCut` into positive, negative, and crossing-slab factors,
   rewriting the crossing-slab Wilson exponential directly as
   `exp(-β * |P_cross|) * exp(β * ∑ p ∈ P_cross, su3RelativeNormalizedTrace (A_p links) (B_p links))`.
4. Keeps `SU3FullTorusHaarBallPartitionLowerBound`, full multi-plane chessboard iteration,
   and the full Peierls estimate open and unassumed.
-/

namespace RequestProject.YangMills

/-- Literal normalized `SU(3)` Wilson plaquette class cost `1 - Re Tr(U) / 3`. -/
noncomputable def su3ClassCost (U : SU3Matrix) : ℝ :=
  1 - ((U.1).trace).re / 3

theorem su3_class_cost_conj_invariant (g U : SU3Matrix) :
    su3ClassCost (g * U * g⁻¹) = su3ClassCost U := by
  unfold su3ClassCost
  have hmat : (g * U * g⁻¹).1 = g.1 * U.1 * g.1⁻¹ := by
    have hinv : (g⁻¹).1 = Matrix.conjTranspose g.1 := rfl
    have hunit : Matrix.conjTranspose g.1 = g.1⁻¹ := by
      have hmul : g.1 * Matrix.conjTranspose g.1 = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp g.prop.1
      exact (Matrix.inv_eq_right_inv hmul).symm
    change g.1 * U.1 * (g⁻¹).1 = g.1 * U.1 * g.1⁻¹
    rw [hinv, hunit]
  rw [hmat]
  have hmul_inv : g.1⁻¹ * g.1 = 1 := by
    have hmul : Matrix.conjTranspose g.1 * g.1 = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp g.prop.1
    have hunit : Matrix.conjTranspose g.1 = g.1⁻¹ := by
      have hmul' : g.1 * Matrix.conjTranspose g.1 = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp g.prop.1
      exact (Matrix.inv_eq_right_inv hmul').symm
    simpa [hunit] using hmul
  have htr : (g.1 * U.1 * g.1⁻¹).trace = U.1.trace := by
    rw [Matrix.trace_mul_cycle g.1 U.1 g.1⁻¹, hmul_inv, Matrix.one_mul]
  rw [htr]

theorem su3_normalized_trace_abs_le_one (U : SU3Matrix) :
    |((U.1).trace).re / 3| ≤ 1 := by
  unfold Matrix.trace Matrix.diag
  simp only [Complex.re_sum]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num : (0 : ℝ) < 3)]
  calc |∑ i : Fin 3, (U.1 i i).re|
      ≤ ∑ i : Fin 3, |(U.1 i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [su3FrobeniusFeature] using su3_frobenius_feature_abs_le_one (i, i, false) U
    _ = 3 := by norm_num

theorem su3_class_cost_bounds (U : SU3Matrix) :
    0 ≤ su3ClassCost U ∧ su3ClassCost U ≤ 2 := by
  have h := abs_le.mp (su3_normalized_trace_abs_le_one U)
  unfold su3ClassCost
  constructor <;> linarith

theorem su3_class_cost_continuous : Continuous su3ClassCost := by
  unfold su3ClassCost Matrix.trace Matrix.diag
  refine continuous_const.sub ?_
  refine (Complex.continuous_re.comp ?_).div_const 3
  refine continuous_finset_sum Finset.univ fun i _ => ?_
  exact (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)

theorem su3_class_cost_measurable : Measurable su3ClassCost :=
  su3_class_cost_continuous.measurable

theorem su3_four_dimensional_class_action_measurable
    (L : ℕ) [NeZero L] (β : ℝ) :
    Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))) := by
  unfold fourDimensionalClassAction
  refine Real.continuous_exp.measurable.comp ?_
  refine Measurable.neg ?_
  refine measurable_const.mul ?_
  refine Finset.measurable_sum (fourDimensionalPlaquetteSet L) fun p _ => ?_
  refine su3_class_cost_measurable.comp ?_
  unfold fourDimensionalPlaquette
  have hlink : ∀ x μ, Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L => links x μ) :=
    fun x μ => (measurable_pi_apply μ).comp (measurable_pi_apply x)
  exact (((hlink p.1 p.2.1).mul (hlink (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
    (hlink (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul (hlink p.1 p.2.2).inv

theorem su3_wilson_weight_bounded
    (L : ℕ) [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    0 < Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) ∧
    Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (neg_nonpos.mpr
        (four_dimensional_class_action_bounds
          L su3ClassCost su3_class_cost_bounds links β hβ).1)

/--
Genuine normalized finite-volume `SU(3)` Wilson Gibbs probability measure on
`FourDimensionalGroupLinks SU3Matrix L` constructed as the exponential tilt of
`fourDimensionalNativeLinkHaar SU3Matrix L`, preserving normalization and all
`(L, β)` quantifiers.
-/
noncomputable def su3FiniteWilsonProbability
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    MeasureTheory.ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L) := by
  let haar := fourDimensionalNativeLinkHaar SU3Matrix L
  have hIntegrable :
      MeasureTheory.Integrable
        (fun links : FourDimensionalGroupLinks SU3Matrix L =>
          Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)))
        ((haar : MeasureTheory.ProbabilityMeasure
            (FourDimensionalGroupLinks SU3Matrix L)) :
          MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix L)) := by
    apply MeasureTheory.Integrable.of_bound
      (su3_four_dimensional_class_action_measurable L β).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro links
    rw [Real.norm_eq_abs, abs_of_pos (su3_wilson_weight_bounded L β hβ links).1]
    exact (su3_wilson_weight_bounded L β hβ links).2
  haveI : NeZero
      ((haar : MeasureTheory.ProbabilityMeasure
          (FourDimensionalGroupLinks SU3Matrix L)) :
        MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix L)) :=
    inferInstance
  exact ⟨(((haar : MeasureTheory.ProbabilityMeasure
      (FourDimensionalGroupLinks SU3Matrix L)) :
      MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix L)).tilted
      (fun links => -(fourDimensionalClassAction L su3ClassCost links β))),
    MeasureTheory.isProbabilityMeasure_tilted hIntegrable⟩

/-- First oriented two-link half-path around a 4D plaquette (all groups `G`). -/
def fourDimPlaquetteFirstHalfPath
    {G : Type*} [Group G] {L : ℕ}
    (links : FourDimensionalGroupLinks G L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) : G :=
  links x μ * links (fourDimensionalShift x μ) ν

/-- Second oriented two-link half-path around a 4D plaquette (all groups `G`). -/
def fourDimPlaquetteSecondHalfPath
    {G : Type*} [Group G] {L : ℕ}
    (links : FourDimensionalGroupLinks G L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) : G :=
  links x ν * links (fourDimensionalShift x ν) μ

/--
Exact literal-link identity for all groups `G`:
`fourDimensionalPlaquette = firstHalfPath * (secondHalfPath)⁻¹`.
-/
theorem four_dim_plaquette_eq_half_path_relative_holonomy
    {G : Type*} [Group G] {L : ℕ}
    (links : FourDimensionalGroupLinks G L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette links x μ ν =
      fourDimPlaquetteFirstHalfPath links x μ ν *
        (fourDimPlaquetteSecondHalfPath links x μ ν)⁻¹ := by
  unfold fourDimensionalPlaquette fourDimPlaquetteFirstHalfPath fourDimPlaquetteSecondHalfPath
  group

/--
Same-object identification of the literal `SU(3)` plaquette normalized trace with
`su3RelativeNormalizedTrace` and the 18-coordinate real Frobenius Gram.
-/
theorem su3_plaquette_trace_eq_frobenius_gram
    {L : ℕ}
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    ((fourDimensionalPlaquette links x μ ν).1.trace).re / 3 =
      su3RelativeNormalizedTrace
        (fourDimPlaquetteFirstHalfPath links x μ ν)
        (fourDimPlaquetteSecondHalfPath links x μ ν) := by
  rw [four_dim_plaquette_eq_half_path_relative_holonomy]
  rfl

theorem su3_plaquette_class_cost_eq_one_sub_frobenius_gram
    {L : ℕ}
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    su3ClassCost (fourDimensionalPlaquette links x μ ν) =
      1 - finiteCrossPlaneFeatures
        (Finset.univ : Finset SU3FrobeniusCoord)
        (fun _ => (1 / 3 : ℝ))
        su3FrobeniusFeature
        (fourDimPlaquetteFirstHalfPath links x μ ν)
        (fourDimPlaquetteSecondHalfPath links x μ ν) := by
  unfold su3ClassCost
  rw [su3_plaquette_trace_eq_frobenius_gram,
    su3_relative_normalized_trace_eq_frobenius_gram]

/--
Exact Wilson Boltzmann exponential on any finite plaquette set `S` in terms of
`su3RelativeNormalizedTrace` of the literal half-paths `(A_p, B_p)`.
-/
theorem su3_plaquette_subset_wilson_exp_eq_crossing_kernel
    {L : ℕ}
    (S : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (β : ℝ) :
    Real.exp (-(β * ∑ p ∈ S,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))) =
      Real.exp (-β * (S.card : ℝ)) *
        Real.exp (β * ∑ p ∈ S,
          su3RelativeNormalizedTrace
            (fourDimPlaquetteFirstHalfPath links p.1 p.2.1 p.2.2)
            (fourDimPlaquetteSecondHalfPath links p.1 p.2.1 p.2.2)) := by
  have hsum :
      -(β * ∑ p ∈ S,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) =
      (-β * (S.card : ℝ)) +
        (β * ∑ p ∈ S,
          su3RelativeNormalizedTrace
            (fourDimPlaquetteFirstHalfPath links p.1 p.2.1 p.2.2)
            (fourDimPlaquetteSecondHalfPath links p.1 p.2.1 p.2.2)) := by
    have hpt :
        (∑ p ∈ S, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) =
          (S.card : ℝ) - ∑ p ∈ S,
            su3RelativeNormalizedTrace
              (fourDimPlaquetteFirstHalfPath links p.1 p.2.1 p.2.2)
              (fourDimPlaquetteSecondHalfPath links p.1 p.2.1 p.2.2) := by
      have hterm : ∀ p ∈ S,
          su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) =
            1 - su3RelativeNormalizedTrace
              (fourDimPlaquetteFirstHalfPath links p.1 p.2.1 p.2.2)
              (fourDimPlaquetteSecondHalfPath links p.1 p.2.1 p.2.2) := by
        intro p _
        unfold su3ClassCost
        rw [su3_plaquette_trace_eq_frobenius_gram]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpt]
    ring
  rw [hsum, Real.exp_add]

/--
Exact Osterwalder--Seiler plaquette-partition factorization of the full literal
`SU(3)` Wilson Boltzmann weight on `FourDimensionalGroupLinks SU3Matrix (2 * n)`
into positive, negative, and crossing-slab factors, with the crossing slab
written directly in terms of `su3RelativeNormalizedTrace` of the literal half-paths.
-/
theorem su3_even_time_wilson_boltzmann_os_split
    (n : ℕ) [NeZero n]
    (links : FourDimensionalGroupLinks SU3Matrix (2 * n))
    (β : ℝ) :
    Real.exp (-(fourDimensionalClassAction (2 * n) su3ClassCost links β)) =
      Real.exp (-(β * ∑ p ∈ su2EvenTimePositivePlaquettes n,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))) *
      Real.exp (-(β * ∑ p ∈ su2EvenTimeNegativePlaquettes n,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))) *
      (Real.exp (-β * ((su2EvenTimeCrossingPlaquettes n).card : ℝ)) *
        Real.exp (β * ∑ p ∈ su2EvenTimeCrossingPlaquettes n,
          su3RelativeNormalizedTrace
            (fourDimPlaquetteFirstHalfPath links p.1 p.2.1 p.2.2)
            (fourDimPlaquetteSecondHalfPath links p.1 p.2.1 p.2.2))) := by
  have hdis := su2_even_time_cut_pairwise_disjoint n
  have hPN :
      Disjoint (su2EvenTimePositivePlaquettes n)
        (su2EvenTimeNegativePlaquettes n) := hdis.1
  have hUnionCross :
      Disjoint
        (su2EvenTimePositivePlaquettes n ∪ su2EvenTimeNegativePlaquettes n)
        (su2EvenTimeCrossingPlaquettes n) :=
    Finset.disjoint_union_left.mpr ⟨hdis.2.1, hdis.2.2⟩
  have hSetEq :
      fourDimensionalPlaquetteSet (2 * n) = su2FourDimensionalPlaquettes (2 * n) := rfl
  unfold fourDimensionalClassAction
  rw [hSetEq, ← su2_even_time_cut_partition n]
  rw [Finset.sum_union hUnionCross, Finset.sum_union hPN]
  rw [show -(β * ((∑ p ∈ su2EvenTimePositivePlaquettes n,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) +
      ∑ p ∈ su2EvenTimeNegativePlaquettes n,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) +
      ∑ p ∈ su2EvenTimeCrossingPlaquettes n,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))) =
      -(β * ∑ p ∈ su2EvenTimePositivePlaquettes n,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) +
      -(β * ∑ p ∈ su2EvenTimeNegativePlaquettes n,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) +
      -(β * ∑ p ∈ su2EvenTimeCrossingPlaquettes n,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) by ring]
  rw [Real.exp_add, Real.exp_add]
  rw [su3_plaquette_subset_wilson_exp_eq_crossing_kernel
    (su2EvenTimeCrossingPlaquettes n) links β]

end RequestProject.YangMills
