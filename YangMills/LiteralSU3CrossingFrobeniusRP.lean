import Mathlib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import YangMills.FourDimensionalNativeHaarReflectionTransport
import YangMills.FiniteCrossPlaneExponentialRP

/-!
# Literal SU(3) 18-Coordinate Frobenius Crossing Kernel and Haar Reflection Invariance

External source attribution:
* K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
  Annals of Physics 110 (1978), 440--471.
  DOI: 10.1016/0003-4916(78)90039-8.
* K. G. Wilson, "Confinement of Quarks",
  Physical Review D 10 (1974), 2445--2459.
  DOI: 10.1103/PhysRevD.10.2445.

DASHI formalization boundary:
1. Supplies the compact Hausdorff topological-group and Borel measurable-space
   instances on literal `SU(3) = Matrix.specialUnitaryGroup (Fin 3) ℂ` and
   instantiates `FourDimensionalNativeHaarReflectionInvariant` on `SU(3)` at
   every even 4-torus side `2 * n`.
2. Expresses the literal SU(3) crossing-plaquette trace factor
   `Re Tr(A B†) / 3` as an 18-coordinate real Frobenius Gram kernel
   `∑ i j, (1/3) * (Re(A_ij) Re(B_ij) + Im(A_ij) Im(B_ij))`
   with each coordinate bounded in absolute value by `1` from unitarity `A† A = 1`.
3. Feeds this 18-coordinate kernel directly into `finite_cross_plane_feature_exponential_rp`
   (finite-Gram RP) and proves the continuous-measure exponential integral RP theorem
   for arbitrary finite sums of SU(3) crossing plaquettes, together with the 1-step
   chessboard Cauchy--Schwarz inequality.
4. Keeps the full-torus Haar-ball partition lower bound explicit as an unproved
   predicate (`SU3FullTorusHaarBallPartitionLowerBound`); this module does NOT
   assume it or claim the full Peierls / Clay theorem.
-/

namespace RequestProject.YangMills

abbrev SU3Matrix := Matrix.specialUnitaryGroup (Fin 3) ℂ

noncomputable instance : MeasurableSpace SU3Matrix := borel SU3Matrix

instance : BorelSpace SU3Matrix := ⟨rfl⟩

instance : IsTopologicalGroup SU3Matrix where
  continuous_mul := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun p : SU3Matrix × SU3Matrix => p.1.1 * p.2.1)
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun A : SU3Matrix => (A⁻¹).1)
    have hinv : (fun A : SU3Matrix => (A⁻¹).1) =
        fun A : SU3Matrix => Matrix.conjTranspose A.1 := by
      funext A
      rfl
    rw [hinv]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_star.comp
      ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))

private lemma su3_entry_norm_sq_le_one (A : SU3Matrix) (i j : Fin 3) :
    (A.1 i j).re ^ 2 + (A.1 i j).im ^ 2 ≤ 1 := by
  have hmul : star A.1 * A.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp A.prop.1
  have hdiag : (star A.1 * A.1) j j = (1 : Matrix (Fin 3) (Fin 3) ℂ) j j :=
    congrArg (fun M => M j j) hmul
  have hsum : ∑ k : Fin 3, ((A.1 k j).re ^ 2 + (A.1 k j).im ^ 2) = 1 := by
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
    simpa [pow_two, sub_neg_eq_add] using hre
  have hle := Finset.single_le_sum
    (f := fun k : Fin 3 => (A.1 k j).re ^ 2 + (A.1 k j).im ^ 2)
    (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.mem_univ i)
  linarith

instance : CompactSpace SU3Matrix := by
  refine ⟨?_⟩
  have himage :
      IsCompact ((Subtype.val '' (Set.univ : Set SU3Matrix))) := by
    let K : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
    have hK : IsCompact K :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    have hsub : Subtype.val '' (Set.univ : Set SU3Matrix) ⊆ K := by
      rintro M ⟨A, -, rfl⟩ i _ j _
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖A.1 i j‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm]
        simpa [Complex.normSq_apply, pow_two] using su3_entry_norm_sq_le_one A i j
      nlinarith [norm_nonneg (A.1 i j)]
    have hclosed : IsClosed (Subtype.val '' (Set.univ : Set SU3Matrix)) := by
      have heq :
          Subtype.val '' (Set.univ : Set SU3Matrix) =
            {M : Matrix (Fin 3) (Fin 3) ℂ |
              (Matrix.conjTranspose M * M = 1 ∧ M * Matrix.conjTranspose M = 1) ∧ M.det = 1} := by
        ext M
        simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_setOf_eq]
        constructor
        · rintro ⟨A, rfl⟩
          exact ⟨⟨(Matrix.mem_unitaryGroup_iff').mp A.prop.1,
            (Matrix.mem_unitaryGroup_iff).mp A.prop.1⟩, A.prop.2⟩
        · rintro ⟨⟨h1, _⟩, hdet⟩
          exact ⟨⟨M, (Matrix.mem_unitaryGroup_iff').mpr h1, hdet⟩, rfl⟩
      rw [heq]
      have hc1 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => Matrix.conjTranspose M * M) := by
        have hconj : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => Matrix.conjTranspose M) :=
          continuous_pi fun i => continuous_pi fun j =>
            continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_id))
        exact hconj.mul continuous_id
      have hc2 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M * Matrix.conjTranspose M) := by
        have hconj : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => Matrix.conjTranspose M) :=
          continuous_pi fun i => continuous_pi fun j =>
            continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_id))
        exact continuous_id.mul hconj
      have hc3 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.det) :=
        Continuous.matrix_det continuous_id
      exact ((isClosed_singleton.preimage hc1).inter (isClosed_singleton.preimage hc2)).inter
        (isClosed_singleton.preimage hc3)
    exact hK.of_isClosed_subset hclosed hsub
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr himage

instance : SecondCountableTopology SU3Matrix :=
  letI : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

/--
Compact-group Haar reflection invariance specialized to literal `SU(3)`
at every even 4-torus side `2 * n`.
-/
theorem su3_four_dimensional_native_haar_reflection_invariant
    (n : ℕ) [NeZero n] :
    FourDimensionalNativeHaarReflectionInvariant SU3Matrix n :=
  four_dimensional_native_haar_reflection_invariant_closed SU3Matrix n

/-- 18 real matrix-entry coordinates for `SU(3)`: `(row, col, isImaginary)`. -/
abbrev SU3FrobeniusCoord := Fin 3 × Fin 3 × Bool

theorem su3_frobenius_coord_card :
    Fintype.card SU3FrobeniusCoord = 18 := by
  decide

/-- Single real Frobenius coordinate of an `SU(3)` matrix. -/
def su3FrobeniusFeature (c : SU3FrobeniusCoord) (A : SU3Matrix) : ℝ :=
  if c.2.2 then (A.1 c.1 c.2.1).im else (A.1 c.1 c.2.1).re

theorem su3_frobenius_feature_continuous (c : SU3FrobeniusCoord) :
    Continuous (su3FrobeniusFeature c) := by
  unfold su3FrobeniusFeature
  have hentry : Continuous (fun A : SU3Matrix => A.1 c.1 c.2.1) :=
    (continuous_apply c.2.1).comp ((continuous_apply c.1).comp continuous_subtype_val)
  cases hc : c.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Complex.continuous_re.comp hentry
  · simp only [↓reduceIte]
    exact Complex.continuous_im.comp hentry

theorem su3_frobenius_feature_measurable (c : SU3FrobeniusCoord) :
    Measurable (su3FrobeniusFeature c) :=
  (su3_frobenius_feature_continuous c).measurable

/--
Every real or imaginary matrix entry of `A ∈ SU(3)` has absolute value at most `1`,
derived directly from the unitary column-norm identity `(Aᴴ * A) j j = 1`.
-/
theorem su3_frobenius_feature_abs_le_one
    (c : SU3FrobeniusCoord) (A : SU3Matrix) :
    |su3FrobeniusFeature c A| ≤ 1 := by
  have hsq := su3_entry_norm_sq_le_one A c.1 c.2.1
  have hre_sq : (A.1 c.1 c.2.1).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (A.1 c.1 c.2.1).im]
  have him_sq : (A.1 c.1 c.2.1).im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (A.1 c.1 c.2.1).re]
  unfold su3FrobeniusFeature
  cases c.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · simp only [↓reduceIte]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Normalized literal `SU(3)` crossing factor `Re Tr(A B†) / 3`. -/
noncomputable def su3RelativeNormalizedTrace (A B : SU3Matrix) : ℝ :=
  ((A.1 * Matrix.conjTranspose B.1).trace).re / 3

/--
Exact 18-coordinate real Frobenius Gram decomposition of `Re Tr(A B†) / 3`.
-/
theorem su3_relative_normalized_trace_eq_frobenius_gram
    (A B : SU3Matrix) :
    su3RelativeNormalizedTrace A B =
      finiteCrossPlaneFeatures
        (Finset.univ : Finset SU3FrobeniusCoord)
        (fun _ => (1 / 3 : ℝ))
        su3FrobeniusFeature
        A B := by
  unfold su3RelativeNormalizedTrace finiteCrossPlaneFeatures
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_div]
  have hprod :
      (∑ x : SU3FrobeniusCoord,
        (1 / 3 : ℝ) * su3FrobeniusFeature x A * su3FrobeniusFeature x B) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((1 / 3 : ℝ) * (A.1 i j).re * (B.1 i j).re +
          (1 / 3 : ℝ) * (A.1 i j).im * (B.1 i j).im) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [su3FrobeniusFeature, add_comm]
  rw [hprod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/--
Finite-Gram exponential reflection positivity for an arbitrary finite sum of
literal `SU(3)` crossing-plaquette factors `exp(β * ∑ p ∈ P, Re Tr(A_p(x) A_p(y)†) / 3)`.
-/
theorem su3_crossing_plaquette_exponential_gram_rp
    {X ι : Type*} [DecidableEq ι]
    (sites : Finset X)
    (P : Finset ι)
    (A : ι → X → SU3Matrix)
    (β : ℝ) (hβ : 0 ≤ β)
    (test : X → ℝ) :
    0 ≤ finiteReflectionGram sites
      (fun x y =>
        Real.exp (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p x) (A p y)))
      test := by
  classical
  let terms : Finset (ι × SU3FrobeniusCoord) := P ×ˢ Finset.univ
  let weight : ι × SU3FrobeniusCoord → ℝ := fun _ => (1 / 3 : ℝ)
  let feature : ι × SU3FrobeniusCoord → X → ℝ :=
    fun pc x => su3FrobeniusFeature pc.2 (A pc.1 x)
  have hweight : ∀ pc ∈ terms, 0 ≤ weight pc := fun _ _ => by norm_num
  have hker :
      ∀ x y,
        (∑ p ∈ P, su3RelativeNormalizedTrace (A p x) (A p y)) =
          finiteCrossPlaneFeatures terms weight feature x y := by
    intro x y
    unfold finiteCrossPlaneFeatures
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [su3_relative_normalized_trace_eq_frobenius_gram (A p x) (A p y)]
    rfl
  simpa [hker] using
    finite_cross_plane_feature_exponential_rp sites terms weight feature hweight β hβ test

private lemma finite_cross_plane_features_measurable_right
    {X I : Type*} [MeasurableSpace X]
    (terms : Finset I)
    (weight : I → ℝ)
    (feature : I → X → ℝ)
    (hFeatureMeas : ∀ i ∈ terms, Measurable (feature i))
    (x : X) :
    Measurable (fun y => finiteCrossPlaneFeatures terms weight feature x y) := by
  classical
  unfold finiteCrossPlaneFeatures
  exact Finset.measurable_sum terms fun i hi =>
    measurable_const.mul (hFeatureMeas i hi)

private lemma finite_cross_plane_features_measurable_prod
    {X I : Type*} [MeasurableSpace X]
    (terms : Finset I)
    (weight : I → ℝ)
    (feature : I → X → ℝ)
    (hFeatureMeas : ∀ i ∈ terms, Measurable (feature i)) :
    Measurable (fun z : X × X => finiteCrossPlaneFeatures terms weight feature z.1 z.2) := by
  classical
  unfold finiteCrossPlaneFeatures
  exact Finset.measurable_sum terms fun i hi =>
    (measurable_const.mul ((hFeatureMeas i hi).comp measurable_fst)).mul
      ((hFeatureMeas i hi).comp measurable_snd)

private lemma finite_cross_plane_features_abs_le
    {X I : Type*}
    (terms : Finset I)
    (weight : I → ℝ)
    (feature : I → X → ℝ)
    (hweight : ∀ i ∈ terms, 0 ≤ weight i)
    (hFeatureBound : ∀ i ∈ terms, ∀ x, |feature i x| ≤ 1)
    (x y : X) :
    |finiteCrossPlaneFeatures terms weight feature x y| ≤ ∑ j ∈ terms, weight j := by
  unfold finiteCrossPlaneFeatures
  calc |∑ j ∈ terms, weight j * feature j x * feature j y|
      ≤ ∑ j ∈ terms, |weight j * feature j x * feature j y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ terms, weight j := by
        gcongr with j hj
        rw [abs_mul, abs_mul, abs_of_nonneg (hweight j hj)]
        have hmul : |feature j x| * |feature j y| ≤ 1 :=
          mul_le_one₀ (hFeatureBound j hj x) (abs_nonneg _) (hFeatureBound j hj y)
        calc weight j * |feature j x| * |feature j y|
            = weight j * (|feature j x| * |feature j y|) := by ring
          _ ≤ weight j * 1 := mul_le_mul_of_nonneg_left hmul (hweight j hj)
          _ = weight j := mul_one _

private lemma finite_cross_plane_features_pow_integral_rp
    {X I : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.SFinite μ]
    (terms : Finset I)
    (weight : I → ℝ)
    (feature : I → X → ℝ)
    (hweight : ∀ i ∈ terms, 0 ≤ weight i)
    (hFeatureMeas : ∀ i ∈ terms, Measurable (feature i))
    (hFeatureBound : ∀ i ∈ terms, ∀ x, |feature i x| ≤ 1)
    (n : ℕ)
    (f : X → ℝ)
    (hfMeas : Measurable f)
    (hfInt : MeasureTheory.Integrable f μ) :
    0 ≤ ∫ x, ∫ y,
      f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y ∂μ ∂μ := by
  classical
  induction n generalizing f with
  | zero =>
      have heq :
          (fun x => ∫ y, f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ 0 * f y ∂μ) =
            fun x => f x * (∫ y, f y ∂μ) := by
        funext x
        simp only [pow_zero, mul_one, MeasureTheory.integral_const_mul]
      rw [heq, MeasureTheory.integral_mul_const, ← sq]
      exact sq_nonneg _
  | succ n ih =>
      have hIntF : ∀ i ∈ terms,
          MeasureTheory.Integrable (fun x => f x * feature i x) μ := by
        intro i hi
        have hm := hFeatureMeas i hi
        have hb : ∀ᵐ x ∂μ, ‖feature i x‖ ≤ (1 : ℝ) :=
          Filter.Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using hFeatureBound i hi x
        simpa [mul_comm] using hfInt.bdd_mul hm.aestronglyMeasurable hb
      have hMeasF : ∀ i ∈ terms,
          Measurable (fun x => f x * feature i x) :=
        fun i hi => hfMeas.mul (hFeatureMeas i hi)
      have hpowBound : ∀ x y,
          |(finiteCrossPlaneFeatures terms weight feature x y) ^ n| ≤
            (∑ j ∈ terms, weight j) ^ n := by
        intro x y
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (finite_cross_plane_features_abs_le terms weight feature hweight hFeatureBound x y) n
      have hInner : ∀ x,
          (∫ y, f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ (n + 1) * f y ∂μ) =
            ∑ i ∈ terms, weight i *
              ∫ y, (f x * feature i x) *
                (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                (f y * feature i y) ∂μ := by
        intro x
        have hstep :
            (fun y => f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ (n + 1) * f y) =
              fun y => ∑ i ∈ terms,
                weight i * ((f x * feature i x) *
                  (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                  (f y * feature i y)) := by
          funext y
          rw [pow_succ']
          simp only [finiteCrossPlaneFeatures, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hstep, MeasureTheory.integral_finset_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [MeasureTheory.integral_const_mul]
        · intro i hi
          have hmeas : Measurable (fun y =>
              (finiteCrossPlaneFeatures terms weight feature x y) ^ n) :=
            (finite_cross_plane_features_measurable_right terms weight feature hFeatureMeas x).pow_const n
          have hbdd : ∀ᵐ y ∂μ,
              ‖(finiteCrossPlaneFeatures terms weight feature x y) ^ n‖ ≤
                (∑ j ∈ terms, weight j) ^ n :=
            Filter.Eventually.of_forall fun y => by
              simpa [Real.norm_eq_abs] using hpowBound x y
          have hfy := (hIntF i hi).bdd_mul hmeas.aestronglyMeasurable hbdd
          have hconst := hfy.const_mul (weight i * (f x * feature i x))
          exact hconst.congr (Filter.Eventually.of_forall fun y => by ring)
      have hOuter :
          (∫ x, ∫ y, f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ (n + 1) * f y ∂μ ∂μ) =
            ∑ i ∈ terms, weight i *
              ∫ x, ∫ y, (f x * feature i x) *
                (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                (f y * feature i y) ∂μ ∂μ := by
        simp_rw [hInner]
        rw [MeasureTheory.integral_finset_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [MeasureTheory.integral_const_mul]
        · intro i hi
          have hIntProd : MeasureTheory.Integrable (fun x =>
              (f x * feature i x) *
                ∫ y, (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                  (f y * feature i y) ∂μ) μ := by
            have hbound : ∀ x,
                |∫ y, (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                  (f y * feature i y) ∂μ| ≤
                  (∑ j ∈ terms, weight j) ^ n * ∫ y, |f y * feature i y| ∂μ := by
              intro x
              calc |∫ y, (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                      (f y * feature i y) ∂μ|
                  ≤ ∫ y, |(finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                      (f y * feature i y)| ∂μ := by
                    simpa [Real.norm_eq_abs] using
                      MeasureTheory.norm_integral_le_integral_norm
                        (fun y => (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                          (f y * feature i y))
                _ ≤ ∫ y, (∑ j ∈ terms, weight j) ^ n * |f y * feature i y| ∂μ := by
                    have hNormInt : MeasureTheory.Integrable
                        (fun y => (∑ j ∈ terms, weight j) ^ n * |f y * feature i y|) μ := by
                      simpa [Real.norm_eq_abs] using
                        ((hIntF i hi).norm.const_mul ((∑ j ∈ terms, weight j) ^ n))
                    apply MeasureTheory.integral_mono_of_nonneg
                    · exact Filter.Eventually.of_forall fun y => abs_nonneg _
                    · exact hNormInt
                    · exact Filter.Eventually.of_forall fun y => by
                        dsimp only
                        rw [abs_mul]
                        exact mul_le_mul_of_nonneg_right (hpowBound x y) (abs_nonneg _)
                _ = (∑ j ∈ terms, weight j) ^ n * ∫ y, |f y * feature i y| ∂μ :=
                    MeasureTheory.integral_const_mul _ _
            have hmeasPair : Measurable (fun z : X × X =>
                (finiteCrossPlaneFeatures terms weight feature z.1 z.2) ^ n *
                  (f z.2 * feature i z.2)) :=
              ((finite_cross_plane_features_measurable_prod terms weight feature hFeatureMeas).pow_const n).mul
                ((hMeasF i hi).comp measurable_snd)
            have hmeasOuter : Measurable (fun x =>
                ∫ y, (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                  (f y * feature i y) ∂μ) :=
              hmeasPair.stronglyMeasurable.integral_prod_right.measurable
            have hle : ∀ᵐ x ∂μ,
                ‖∫ y, (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                  (f y * feature i y) ∂μ‖ ≤
                  (∑ j ∈ terms, weight j) ^ n * ∫ y, |f y * feature i y| ∂μ :=
              Filter.Eventually.of_forall fun x => by
                simpa [Real.norm_eq_abs] using hbound x
            have := (hIntF i hi).bdd_mul hmeasOuter.aestronglyMeasurable hle
            exact this.congr (Filter.Eventually.of_forall fun x => by ring)
          have heq : (fun x => weight i * ∫ y, (f x * feature i x) *
              (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
              (f y * feature i y) ∂μ) =
              fun x => weight i * ((f x * feature i x) *
                ∫ y, (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                  (f y * feature i y) ∂μ) := by
            funext x
            have hinner : (fun y => (f x * feature i x) *
                (finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                (f y * feature i y)) =
                fun y => (f x * feature i x) *
                  ((finiteCrossPlaneFeatures terms weight feature x y) ^ n *
                    (f y * feature i y)) := by
              funext y; ring
            rw [hinner, MeasureTheory.integral_const_mul]
          rw [heq]
          exact hIntProd.const_mul (weight i)
      rw [hOuter]
      exact Finset.sum_nonneg fun i hi =>
        mul_nonneg (hweight i hi)
          (ih (fun x => f x * feature i x) (hMeasF i hi) (hIntF i hi))

/--
Continuous-measure reflection positivity for an arbitrary finite sum of literal
`SU(3)` crossing-plaquette factors `exp(β * ∑ p ∈ P, Re Tr(A_p(x) A_p(y)†) / 3)`.
-/
theorem su3_crossing_plaquette_exponential_integral_rp
    {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    (μ : MeasureTheory.Measure X) [MeasureTheory.SFinite μ]
    (P : Finset ι)
    (A : ι → X → SU3Matrix)
    (hA : ∀ p ∈ P, Measurable (A p))
    (β : ℝ) (hβ : 0 ≤ β)
    (f : X → ℝ)
    (hfMeas : Measurable f)
    (hfInt : MeasureTheory.Integrable f μ) :
    0 ≤ ∫ x, ∫ y,
      f x * Real.exp
        (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p x) (A p y)) * f y ∂μ ∂μ := by
  classical
  let terms : Finset (ι × SU3FrobeniusCoord) := P ×ˢ Finset.univ
  let weight : ι × SU3FrobeniusCoord → ℝ := fun _ => (1 / 3 : ℝ)
  let feature : ι × SU3FrobeniusCoord → X → ℝ :=
    fun pc x => su3FrobeniusFeature pc.2 (A pc.1 x)
  have hweight : ∀ pc ∈ terms, 0 ≤ weight pc := fun _ _ => by norm_num
  have hFmeas : ∀ pc ∈ terms, Measurable (feature pc) := by
    intro pc hpc
    have hp : pc.1 ∈ P := (Finset.mem_product.mp hpc).1
    exact (su3_frobenius_feature_measurable pc.2).comp (hA pc.1 hp)
  have hFbound : ∀ pc ∈ terms, ∀ x, |feature pc x| ≤ 1 :=
    fun pc _ x => su3_frobenius_feature_abs_le_one pc.2 (A pc.1 x)
  let B : ℝ := ∑ pc ∈ terms, weight pc
  have hB : 0 ≤ B := Finset.sum_nonneg fun pc hpc => hweight pc hpc
  have hKbound : ∀ x y, |finiteCrossPlaneFeatures terms weight feature x y| ≤ B :=
    finite_cross_plane_features_abs_le terms weight feature hweight hFbound
  let F : ℕ → X × X → ℝ := fun N z =>
    f z.1 *
      finiteFeatureExponentialTaylorKernel terms weight feature β N z.1 z.2 *
      f z.2
  let G : X × X → ℝ := fun z =>
    f z.1 * Real.exp
      (β * finiteCrossPlaneFeatures terms weight feature z.1 z.2) * f z.2
  let D : X × X → ℝ := fun z =>
    Real.exp (β * B) * |f z.1| * |f z.2|
  have hDint : MeasureTheory.Integrable D (μ.prod μ) := by
    have hp := hfInt.norm.mul_prod hfInt.norm
    simpa [D, mul_assoc] using hp.const_mul (Real.exp (β * B))
  have hKprodMeas :
      Measurable (fun z : X × X => finiteCrossPlaneFeatures terms weight feature z.1 z.2) :=
    finite_cross_plane_features_measurable_prod terms weight feature hFmeas
  have hFmeasProd : ∀ N, MeasureTheory.AEStronglyMeasurable (F N) (μ.prod μ) := by
    intro N
    have hFNmeas : Measurable (F N) := by
      dsimp [F, finiteFeatureExponentialTaylorKernel]
      refine ((hfMeas.comp measurable_fst).mul ?_).mul (hfMeas.comp measurable_snd)
      exact Finset.measurable_sum (Finset.range N) fun n _ =>
        measurable_const.mul (hKprodMeas.pow_const n)
    exact hFNmeas.aestronglyMeasurable
  have hbound : ∀ N, ∀ᵐ z ∂(μ.prod μ), ‖F N z‖ ≤ D z := by
    intro N
    exact Filter.Eventually.of_forall fun z => by
      dsimp [F, D]
      rw [abs_mul, abs_mul]
      have ht : |finiteFeatureExponentialTaylorKernel terms weight feature β N z.1 z.2| ≤
          Real.exp (β * B) := by
        unfold finiteFeatureExponentialTaylorKernel
        calc |∑ n ∈ Finset.range N, β ^ n / (n.factorial : ℝ) *
                (finiteCrossPlaneFeatures terms weight feature z.1 z.2) ^ n|
            ≤ ∑ n ∈ Finset.range N, |β ^ n / (n.factorial : ℝ) *
                (finiteCrossPlaneFeatures terms weight feature z.1 z.2) ^ n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.range N, (β * B) ^ n / (n.factorial : ℝ) := by
              gcongr with n _
              rw [abs_mul, abs_div, abs_pow, abs_pow,
                abs_of_nonneg hβ, abs_of_nonneg (Nat.cast_nonneg _)]
              have hp := pow_le_pow_left₀ (abs_nonneg _) (hKbound z.1 z.2) n
              rw [mul_pow, div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp (pow_nonneg hβ n)) (Nat.cast_nonneg _)
          _ ≤ Real.exp (β * B) :=
              Real.sum_le_exp_of_nonneg (mul_nonneg hβ hB) N
      have hmul1 :
          |f z.1| * |finiteFeatureExponentialTaylorKernel terms weight feature β N z.1 z.2| ≤
            |f z.1| * Real.exp (β * B) :=
        mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      calc |f z.1| * |finiteFeatureExponentialTaylorKernel terms weight feature β N z.1 z.2| * |f z.2|
          ≤ (|f z.1| * Real.exp (β * B)) * |f z.2| :=
            mul_le_mul_of_nonneg_right hmul1 (abs_nonneg _)
        _ = Real.exp (β * B) * |f z.1| * |f z.2| := by ring
  have hlim : ∀ᵐ z ∂(μ.prod μ),
      Filter.Tendsto (fun N => F N z) Filter.atTop (nhds (G z)) :=
    Filter.Eventually.of_forall fun z => by
      dsimp [F, G]
      exact ((finite_feature_exponential_taylor_tendsto
        terms weight feature β z.1 z.2).const_mul (f z.1)).mul_const (f z.2)
  have hconv := MeasureTheory.tendsto_integral_of_dominated_convergence
    D hFmeasProd hDint hbound hlim
  have hnonneg : ∀ N, 0 ≤ ∫ z, F N z ∂(μ.prod μ) := by
    intro N
    have hFNint : MeasureTheory.Integrable (F N) (μ.prod μ) :=
      MeasureTheory.Integrable.mono hDint (hFmeasProd N)
        ((hbound N).mono fun z hz => hz.trans (le_abs_self (D z)))
    rw [MeasureTheory.integral_prod (F N) hFNint]
    have hsum :
        (∫ x, ∫ y, F N (x, y) ∂μ ∂μ) =
          ∑ n ∈ Finset.range N, (β ^ n / (n.factorial : ℝ)) *
            ∫ x, ∫ y,
              f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y ∂μ ∂μ := by
      have hInner : ∀ x,
          (∫ y, F N (x, y) ∂μ) =
            ∑ n ∈ Finset.range N, (β ^ n / (n.factorial : ℝ)) *
              ∫ y, f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y ∂μ := by
        intro x
        have heq : (fun y => F N (x, y)) = fun y => ∑ n ∈ Finset.range N,
            (β ^ n / (n.factorial : ℝ)) *
              (f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y) := by
          funext y
          dsimp [F, finiteFeatureExponentialTaylorKernel]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
        rw [heq, MeasureTheory.integral_finset_sum]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [MeasureTheory.integral_const_mul]
        · intro n _
          have hpowBound : ∀ y, |(finiteCrossPlaneFeatures terms weight feature x y) ^ n| ≤ B ^ n := by
            intro y
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hKbound x y) n
          have hmeas : Measurable (fun y =>
              (finiteCrossPlaneFeatures terms weight feature x y) ^ n) :=
            (finite_cross_plane_features_measurable_right terms weight feature hFmeas x).pow_const n
          have hbdd : ∀ᵐ y ∂μ,
              ‖(finiteCrossPlaneFeatures terms weight feature x y) ^ n‖ ≤ B ^ n :=
            Filter.Eventually.of_forall fun y => by
              simpa [Real.norm_eq_abs] using hpowBound y
          have hfy := hfInt.bdd_mul hmeas.aestronglyMeasurable hbdd
          have hconst := hfy.const_mul ((β ^ n / (n.factorial : ℝ)) * f x)
          exact hconst.congr (Filter.Eventually.of_forall fun y => by ring)
      simp_rw [hInner]
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [MeasureTheory.integral_const_mul]
      · intro n _
        have hboundOuter : ∀ x,
            |∫ y, f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y ∂μ| ≤
              B ^ n * |f x| * ∫ y, |f y| ∂μ := by
          intro x
          calc |∫ y, f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y ∂μ|
              ≤ ∫ y, |f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y| ∂μ := by
                simpa [Real.norm_eq_abs] using
                  MeasureTheory.norm_integral_le_integral_norm
                    (fun y => f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y)
            _ ≤ ∫ y, (B ^ n * |f x|) * |f y| ∂μ := by
                apply MeasureTheory.integral_mono_of_nonneg
                · exact Filter.Eventually.of_forall fun y => abs_nonneg _
                · exact hfInt.abs.const_mul (B ^ n * |f x|)
                · exact Filter.Eventually.of_forall fun y => by
                    dsimp only
                    rw [abs_mul, abs_mul, abs_pow]
                    have hp := pow_le_pow_left₀ (abs_nonneg _) (hKbound x y) n
                    have hmul : |f x| * |finiteCrossPlaneFeatures terms weight feature x y| ^ n ≤
                        |f x| * B ^ n := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
                    calc |f x| * |finiteCrossPlaneFeatures terms weight feature x y| ^ n * |f y|
                        ≤ (|f x| * B ^ n) * |f y| :=
                          mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
                      _ = (B ^ n * |f x|) * |f y| := by ring
            _ = B ^ n * |f x| * ∫ y, |f y| ∂μ := by
                rw [MeasureTheory.integral_const_mul, mul_assoc]
        have hdom : MeasureTheory.Integrable (fun x =>
            (β ^ n / (n.factorial : ℝ)) * (B ^ n * |f x| * ∫ y, |f y| ∂μ)) μ := by
          have h1 := (hfInt.abs.const_mul ((β ^ n / (n.factorial : ℝ)) * B ^ n)).mul_const
            (∫ y, |f y| ∂μ)
          exact h1.congr (Filter.Eventually.of_forall fun x => by ring)
        have hmeasPair : Measurable (fun z : X × X =>
            f z.1 * (finiteCrossPlaneFeatures terms weight feature z.1 z.2) ^ n * f z.2) :=
          ((hfMeas.comp measurable_fst).mul (hKprodMeas.pow_const n)).mul
            (hfMeas.comp measurable_snd)
        have hmeas : Measurable (fun x => (β ^ n / (n.factorial : ℝ)) *
            ∫ y, f x * (finiteCrossPlaneFeatures terms weight feature x y) ^ n * f y ∂μ) :=
          measurable_const.mul hmeasPair.stronglyMeasurable.integral_prod_right.measurable
        refine MeasureTheory.Integrable.mono hdom hmeas.aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (div_nonneg (pow_nonneg hβ n) (by positivity))]
          have hrhs_nonneg :
              0 ≤ (β ^ n / (n.factorial : ℝ)) * (B ^ n * |f x| * ∫ y, |f y| ∂μ) :=
            mul_nonneg (div_nonneg (pow_nonneg hβ n) (by positivity))
              (mul_nonneg (mul_nonneg (pow_nonneg hB n) (abs_nonneg _))
                (MeasureTheory.integral_nonneg fun y => abs_nonneg _))
          rw [Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg]
          exact mul_le_mul_of_nonneg_left (hboundOuter x)
            (div_nonneg (pow_nonneg hβ n) (by positivity))
    rw [hsum]
    exact Finset.sum_nonneg fun n _ =>
      mul_nonneg (div_nonneg (pow_nonneg hβ n) (by positivity))
        (finite_cross_plane_features_pow_integral_rp
          μ terms weight feature hweight hFmeas hFbound n f hfMeas hfInt)
  have hGnonneg : 0 ≤ ∫ z, G z ∂(μ.prod μ) :=
    ge_of_tendsto hconv (Filter.Eventually.of_forall hnonneg)
  have hGmeas : Measurable G :=
    ((hfMeas.comp measurable_fst).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hKprodMeas))).mul
      (hfMeas.comp measurable_snd)
  have hGint : MeasureTheory.Integrable G (μ.prod μ) := by
    apply MeasureTheory.Integrable.mono hDint hGmeas.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [G, D]
    have hD_nonneg : 0 ≤ Real.exp (β * B) * |f z.1| * |f z.2| :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg _)
    rw [abs_of_nonneg hD_nonneg, abs_mul, abs_mul, Real.abs_exp]
    have hexp :
        Real.exp (β * finiteCrossPlaneFeatures terms weight feature z.1 z.2) ≤
          Real.exp (β * B) := by
      apply Real.exp_le_exp.mpr
      have hle : finiteCrossPlaneFeatures terms weight feature z.1 z.2 ≤ B :=
        (le_abs_self _).trans (hKbound z.1 z.2)
      exact mul_le_mul_of_nonneg_left hle hβ
    have hmul1 :
        |f z.1| * Real.exp (β * finiteCrossPlaneFeatures terms weight feature z.1 z.2) ≤
          |f z.1| * Real.exp (β * B) :=
      mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    calc |f z.1| * Real.exp (β * finiteCrossPlaneFeatures terms weight feature z.1 z.2) * |f z.2|
        ≤ (|f z.1| * Real.exp (β * B)) * |f z.2| :=
          mul_le_mul_of_nonneg_right hmul1 (abs_nonneg _)
      _ = Real.exp (β * B) * |f z.1| * |f z.2| := by ring
  have hker :
      ∀ x y,
        (∑ p ∈ P, su3RelativeNormalizedTrace (A p x) (A p y)) =
          finiteCrossPlaneFeatures terms weight feature x y := by
    intro x y
    unfold finiteCrossPlaneFeatures
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [su3_relative_normalized_trace_eq_frobenius_gram (A p x) (A p y)]
    rfl
  simp_rw [hker]
  rw [← MeasureTheory.integral_prod G hGint]
  exact hGnonneg

/--
1-step chessboard Cauchy--Schwarz inequality for any symmetric reflection-positive
bilinear integral `Q(f, g) = ∫ x, ∫ y, f x * K x y * g y ∂μ ∂μ`.
-/
theorem reflection_positive_kernel_cauchy_schwarz
    {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X)
    (K : X → X → ℝ)
    (hInt : ∀ u v : X → ℝ,
      MeasureTheory.Integrable u μ → MeasureTheory.Integrable v μ →
      MeasureTheory.Integrable (fun x => ∫ y, u x * K x y * v y ∂μ) μ)
    (hRowInt : ∀ u v : X → ℝ,
      MeasureTheory.Integrable u μ → MeasureTheory.Integrable v μ →
      ∀ x, MeasureTheory.Integrable (fun y => u x * K x y * v y) μ)
    (hSym : ∀ (f g : X → ℝ),
      MeasureTheory.Integrable f μ → MeasureTheory.Integrable g μ →
      (∫ x, ∫ y, f x * K x y * g y ∂μ ∂μ) =
        ∫ x, ∫ y, g x * K x y * f y ∂μ ∂μ)
    (hRP : ∀ h : X → ℝ,
      Measurable h → MeasureTheory.Integrable h μ →
      0 ≤ ∫ x, ∫ y, h x * K x y * h y ∂μ ∂μ)
    (f g : X → ℝ)
    (hfMeas : Measurable f) (hfInt : MeasureTheory.Integrable f μ)
    (hgMeas : Measurable g) (hgInt : MeasureTheory.Integrable g μ) :
    (∫ x, ∫ y, f x * K x y * g y ∂μ ∂μ) ^ 2 ≤
      (∫ x, ∫ y, f x * K x y * f y ∂μ ∂μ) *
        (∫ x, ∫ y, g x * K x y * g y ∂μ ∂μ) := by
  let Q : (X → ℝ) → (X → ℝ) → ℝ :=
    fun u v => ∫ x, ∫ y, u x * K x y * v y ∂μ ∂μ
  have hQ_add_left : ∀ u₁ u₂ v : X → ℝ,
      MeasureTheory.Integrable u₁ μ → MeasureTheory.Integrable u₂ μ →
      MeasureTheory.Integrable v μ →
      Q (fun x => u₁ x + u₂ x) v = Q u₁ v + Q u₂ v := by
    intro u₁ u₂ v hu₁ hu₂ hv
    dsimp [Q]
    have hinner : ∀ x,
        (∫ y, (u₁ x + u₂ x) * K x y * v y ∂μ) =
          (∫ y, u₁ x * K x y * v y ∂μ) + (∫ y, u₂ x * K x y * v y ∂μ) := by
      intro x
      have heq : (fun y => (u₁ x + u₂ x) * K x y * v y) =
          fun y => u₁ x * K x y * v y + u₂ x * K x y * v y := by
        funext y; ring
      rw [heq]
      exact MeasureTheory.integral_add (hRowInt u₁ v hu₁ hv x) (hRowInt u₂ v hu₂ hv x)
    simp_rw [hinner]
    exact MeasureTheory.integral_add (hInt u₁ v hu₁ hv) (hInt u₂ v hu₂ hv)
  have hQ_add_right : ∀ u v₁ v₂ : X → ℝ,
      MeasureTheory.Integrable u μ →
      MeasureTheory.Integrable v₁ μ → MeasureTheory.Integrable v₂ μ →
      Q u (fun y => v₁ y + v₂ y) = Q u v₁ + Q u v₂ := by
    intro u v₁ v₂ hu hv₁ hv₂
    dsimp [Q]
    have hinner : ∀ x,
        (∫ y, u x * K x y * (v₁ y + v₂ y) ∂μ) =
          (∫ y, u x * K x y * v₁ y ∂μ) + (∫ y, u x * K x y * v₂ y ∂μ) := by
      intro x
      have heq : (fun y => u x * K x y * (v₁ y + v₂ y)) =
          fun y => u x * K x y * v₁ y + u x * K x y * v₂ y := by
        funext y; ring
      rw [heq]
      exact MeasureTheory.integral_add (hRowInt u v₁ hu hv₁ x) (hRowInt u v₂ hu hv₂ x)
    simp_rw [hinner]
    exact MeasureTheory.integral_add (hInt u v₁ hu hv₁) (hInt u v₂ hu hv₂)
  have hQ_smul_left : ∀ (t : ℝ) (u v : X → ℝ),
      Q (fun x => t * u x) v = t * Q u v := by
    intro t u v
    dsimp [Q]
    have hinner : ∀ x,
        (∫ y, (t * u x) * K x y * v y ∂μ) =
          t * (∫ y, u x * K x y * v y ∂μ) := by
      intro x
      have heq : (fun y => (t * u x) * K x y * v y) =
          fun y => t * (u x * K x y * v y) := by
        funext y; ring
      rw [heq, MeasureTheory.integral_const_mul]
    simp_rw [hinner, MeasureTheory.integral_const_mul]
  have hQ_smul_right : ∀ (t : ℝ) (u v : X → ℝ),
      Q u (fun y => t * v y) = t * Q u v := by
    intro t u v
    dsimp [Q]
    have hinner : ∀ x,
        (∫ y, u x * K x y * (t * v y) ∂μ) =
          t * (∫ y, u x * K x y * v y ∂μ) := by
      intro x
      have heq : (fun y => u x * K x y * (t * v y)) =
          fun y => t * (u x * K x y * v y) := by
        funext y; ring
      rw [heq, MeasureTheory.integral_const_mul]
    simp_rw [hinner, MeasureTheory.integral_const_mul]
  have hquad : ∀ t : ℝ, 0 ≤ Q f f + 2 * t * Q f g + t ^ 2 * Q g g := by
    intro t
    have htMeas : Measurable (fun x => f x + t * g x) :=
      hfMeas.add (measurable_const.mul hgMeas)
    have htInt : MeasureTheory.Integrable (fun x => f x + t * g x) μ :=
      hfInt.add (hgInt.const_mul t)
    have hnonneg := hRP (fun x => f x + t * g x) htMeas htInt
    have hexpand :
        Q (fun x => f x + t * g x) (fun x => f x + t * g x) =
          Q f f + 2 * t * Q f g + t ^ 2 * Q g g := by
      rw [hQ_add_left f (fun x => t * g x) (fun x => f x + t * g x)
            hfInt (hgInt.const_mul t) htInt]
      rw [hQ_add_right f f (fun x => t * g x) hfInt hfInt (hgInt.const_mul t)]
      rw [hQ_add_right (fun x => t * g x) f (fun x => t * g x)
            (hgInt.const_mul t) hfInt (hgInt.const_mul t)]
      rw [hQ_smul_left, hQ_smul_right, hQ_smul_left, hQ_smul_right]
      rw [show Q g f = Q f g from hSym g f hgInt hfInt]
      ring
    linarith
  have ha : 0 ≤ Q f f := hRP f hfMeas hfInt
  have hc : 0 ≤ Q g g := hRP g hgMeas hgInt
  by_cases hc0 : Q g g = 0
  · by_cases hb0 : Q f g = 0
    · simp [Q, hb0, hc0]
    · have hbad := hquad (-(Q f f + 1) / (2 * Q f g))
      have h2b : 2 * Q f g ≠ 0 := mul_ne_zero (by norm_num) hb0
      have hsimp :
          Q f f + 2 * (-(Q f f + 1) / (2 * Q f g)) * Q f g +
            (-(Q f f + 1) / (2 * Q f g)) ^ 2 * Q g g = -1 := by
        rw [hc0, mul_zero, add_zero]
        field_simp [h2b]
        ring
      linarith
  · have hcpos : 0 < Q g g := lt_of_le_of_ne hc (Ne.symm hc0)
    have hspec := hquad (-(Q f g) / Q g g)
    have hsimp :
        Q f f + 2 * (-(Q f g) / Q g g) * Q f g +
          (-(Q f g) / Q g g) ^ 2 * Q g g =
          Q f f - (Q f g) ^ 2 / Q g g := by
      field_simp [hc0]
      ring
    rw [hsimp] at hspec
    have hle : (Q f g) ^ 2 / Q g g ≤ Q f f := sub_nonneg.mp hspec
    exact (div_le_iff₀ hcpos).mp hle

/--
Explicitly open full-torus Haar-ball partition lower bound predicate:
kept unproved and unassumed here.
-/
def SU3FullTorusHaarBallPartitionLowerBound
    (β : ℕ → ℝ) (ε : ℝ) (ballMass : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < ballMass k ∧
    ∃ C : ℝ, 0 < C ∧ C * Real.exp (-β k * ε) ≤ ballMass k

end RequestProject.YangMills
