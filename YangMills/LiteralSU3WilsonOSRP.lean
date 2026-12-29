import Mathlib
import Mathlib.MeasureTheory.Constructions.Pi
import YangMills.FourDimensionalCompactGroupLinks
import YangMills.FourDimensionalCompactGroupHaar
import YangMills.FourDimensionalNativeHaarProductWeld
import YangMills.FourDimensionalNativeHaarReflectionMaxCut
import YangMills.FourDimensionalNativeHaarReflectionTransport
import YangMills.LiteralSU2EvenTimeReflectionGeometry
import YangMills.LiteralSU2PlaquetteIndexReflection
import YangMills.LiteralSU2HalfIndexBijection
import YangMills.LiteralSU2LinkSectorProductSplit
import YangMills.LiteralSU3CrossingFrobeniusRP
import YangMills.LiteralSU3WilsonCrossingBridge

/-!
# Finite-Lattice SU(3) Wilson Action Reflection, Three-Sector Haar Split, and OS Crossing Boundary

External source attribution:
* K. G. Wilson, "Confinement of Quarks",
  Physical Review D 10 (1974), 2445--2459.
  DOI: 10.1103/PhysRevD.10.2445.
* K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
  Annals of Physics 110 (1978), 440--471.
  DOI: 10.1016/0003-4916(78)90039-8.

DASHI formalization boundary:
1. Proves the exact negative/positive `SU(3)` Wilson action reflection identity
   under `fourDimensionalEvenTimeReflectLinks` on `FourDimensionalGroupLinks SU3Matrix (2 * n)`,
   yielding the reflected OS Boltzmann factorization
   `exp(-S(U)) = H_+(U) * H_+(Θ U) * K_cross(U)`.
2. Proves the exact three-sector link-index Haar Fubini split of
   `fourDimensionalNativeLinkHaar SU3Matrix (2 * n)` into
   `su3PositiveInteriorHaar n`, `su3BoundaryTemporalHaar n`, and
   `su3NegativeInteriorHaar n` via `su2LinkSectorSumEquiv`,
   `four_dimensional_native_haar_eq_product_haar_closed`, and
   `four_dimensional_flat_product_link_haar_map_unflatten`.
3. Proves the `SU(3)` crossing boundary-gauge absorption identity
   `Re Tr((b₀ * R) (L * b₁)†) / 3 = Re Tr(R (b₀⁻¹ * L * b₁)†) / 3`
   and applies `su3_crossing_plaquette_exponential_integral_rp` to the
   unit-boundary / symmetric-half crossing kernel against `su3PositiveInteriorHaar n`.
4. Exact integration mismatch (not hidden or postulated away):
   for the link-bisecting cut `t ↦ 2n - 1 - t`, at an arbitrary fixed temporal
   boundary `bdry = (b₀, b₁)`, the crossing factor pairs `b₀ * R` with `L * b₁`
   (a `bdry`-twisted gauge transform `b₀⁻¹ * L * b₁`), rather than a single
   function `A_p(x)` vs `A_p(y)`. Full finite-lattice Gibbs OS-RP therefore
   requires either boundary-Haar averaging/projection over `bdry` or a
   site-hyperplane reflection (`t = 0, n`).
   `SU3FullTorusHaarBallPartitionLowerBound` is untouched.
-/

namespace RequestProject.YangMills

------------------------------------------------------------------------
-- 1. Negative / Positive SU(3) Action Reflection Identity
------------------------------------------------------------------------

theorem su3_class_cost_inv (U : SU3Matrix) :
    su3ClassCost (U⁻¹) = su3ClassCost U := by
  unfold su3ClassCost
  have hinv : (U⁻¹).1 = Matrix.conjTranspose U.1 := rfl
  rw [hinv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem four_dim_even_time_reflect_spatial_plaquette
    {G : Type*} [Group G] {n : ℕ}
    (links : FourDimensionalGroupLinks G (2 * n))
    (x : FourDimensionalTorusSite (2 * n))
    (μ ν : Fin 4)
    (hμ : μ ≠ su2TimeDirection)
    (hν : ν ≠ su2TimeDirection) :
    fourDimensionalPlaquette (fourDimensionalEvenTimeReflectLinks links) x μ ν =
      fourDimensionalPlaquette links (su2EvenTimeReflectSite x) μ ν := by
  dsimp [fourDimensionalPlaquette]
  rw [four_dimensional_even_time_reflect_links_spatial _ _ _ hμ]
  rw [four_dimensional_even_time_reflect_links_spatial _ _ _ hν]
  rw [four_dimensional_even_time_reflect_links_spatial _ _ _ hμ]
  rw [four_dimensional_even_time_reflect_links_spatial _ _ _ hν]
  change (links (su2EvenTimeReflectSite x) μ *
      links (su2EvenTimeReflectSite (su2Shift x μ)) ν *
      (links (su2EvenTimeReflectSite (su2Shift x ν)) μ)⁻¹ *
      (links (su2EvenTimeReflectSite x) ν)⁻¹) =
    links (su2EvenTimeReflectSite x) μ *
      links (su2Shift (su2EvenTimeReflectSite x) μ) ν *
      (links (su2Shift (su2EvenTimeReflectSite x) ν) μ)⁻¹ *
      (links (su2EvenTimeReflectSite x) ν)⁻¹
  rw [su2_even_time_reflect_spatial_shift _ μ hμ]
  rw [su2_even_time_reflect_spatial_shift _ ν hν]

theorem four_dim_even_time_reflect_temporal_plaquette_conjugate_inverse
    {G : Type*} [Group G] {n : ℕ}
    (links : FourDimensionalGroupLinks G (2 * n))
    (x : FourDimensionalTorusSite (2 * n))
    (ν : Fin 4)
    (hν : ν ≠ su2TimeDirection) :
    let y := su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection
    fourDimensionalPlaquette (fourDimensionalEvenTimeReflectLinks links) x su2TimeDirection ν =
      (links y su2TimeDirection)⁻¹ *
        (fourDimensionalPlaquette links y su2TimeDirection ν)⁻¹ *
        links y su2TimeDirection := by
  dsimp
  rw [fourDimensionalPlaquette]
  rw [four_dimensional_even_time_reflect_links_temporal]
  rw [four_dimensional_even_time_reflect_links_spatial _ _ _ hν]
  rw [four_dimensional_even_time_reflect_links_temporal]
  rw [four_dimensional_even_time_reflect_links_spatial _ _ _ hν]
  change (links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) su2TimeDirection)⁻¹ *
      links (su2EvenTimeReflectSite (su2Shift x su2TimeDirection)) ν *
      ((links (su2ShiftBackward (su2EvenTimeReflectSite (su2Shift x ν)) su2TimeDirection)
        su2TimeDirection)⁻¹)⁻¹ *
      (links (su2EvenTimeReflectSite x) ν)⁻¹ =
    (links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) su2TimeDirection)⁻¹ *
      (fourDimensionalPlaquette links
        (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) su2TimeDirection ν)⁻¹ *
      links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) su2TimeDirection
  rw [su2_even_time_reflect_forward_time_shift]
  rw [su2_even_time_reflect_spatial_shift _ ν hν]
  rw [su2_shift_backward_time_spatial_commute _ ν hν]
  have hsite :
      su2Shift
          (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection)
          su2TimeDirection = su2EvenTimeReflectSite x :=
    su2_shift_forward_backward_cancel (su2EvenTimeReflectSite x) su2TimeDirection
  dsimp [fourDimensionalPlaquette]
  change (links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) su2TimeDirection)⁻¹ *
      links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) ν *
      ((links (su2Shift (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) ν)
        su2TimeDirection)⁻¹)⁻¹ *
      (links (su2EvenTimeReflectSite x) ν)⁻¹ =
    (links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) su2TimeDirection)⁻¹ *
      (links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) su2TimeDirection *
        links (su2Shift (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection)
          su2TimeDirection) ν *
        (links (su2Shift (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) ν)
          su2TimeDirection)⁻¹ *
        (links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) ν)⁻¹)⁻¹ *
      links (su2ShiftBackward (su2EvenTimeReflectSite x) su2TimeDirection) su2TimeDirection
  simp only [hsite]
  group

theorem su3_reflected_link_plaquette_cost_eq_index_reflection
    {n : ℕ} [NeZero n]
    (links : FourDimensionalGroupLinks SU3Matrix (2 * n))
    (p : FourDimensionalTorusSite (2 * n) × Fin 4 × Fin 4)
    (hp : p ∈ fourDimensionalPlaquetteSet (2 * n)) :
    su3ClassCost
      (fourDimensionalPlaquette (fourDimensionalEvenTimeReflectLinks links) p.1 p.2.1 p.2.2) =
    su3ClassCost
      (fourDimensionalPlaquette links
        (su2EvenTimeReflectPlaquetteIndex p).1
        (su2EvenTimeReflectPlaquetteIndex p).2.1
        (su2EvenTimeReflectPlaquetteIndex p).2.2) := by
  by_cases hμ : p.2.1 = su2TimeDirection
  · have hν : p.2.2 ≠ su2TimeDirection := by
      intro hν
      have hp' := hp
      simp only [fourDimensionalPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      rw [hμ, hν] at hp'
      exact lt_irrefl _ hp'
    rw [show su2EvenTimeReflectPlaquetteIndex p =
        (su2ShiftBackward (su2EvenTimeReflectSite p.1) su2TimeDirection, p.2.1, p.2.2) by
      simp [su2EvenTimeReflectPlaquetteIndex, hμ]]
    dsimp only
    rw [hμ]
    rw [four_dim_even_time_reflect_temporal_plaquette_conjugate_inverse links p.1 p.2.2 hν]
    have hconj := su3_class_cost_conj_invariant
      ((links (su2ShiftBackward (su2EvenTimeReflectSite p.1) su2TimeDirection) su2TimeDirection)⁻¹)
      ((fourDimensionalPlaquette links
        (su2ShiftBackward (su2EvenTimeReflectSite p.1) su2TimeDirection)
        su2TimeDirection p.2.2)⁻¹)
    simp only [inv_inv] at hconj
    rw [hconj, su3_class_cost_inv]
  · have hν : p.2.2 ≠ su2TimeDirection := by
      intro hν
      have ht := su2_temporal_plaquette_first_direction hp (Or.inr hν)
      exact hμ ht
    rw [show su2EvenTimeReflectPlaquetteIndex p = (su2EvenTimeReflectSite p.1, p.2.1, p.2.2) by
      simp [su2EvenTimeReflectPlaquetteIndex, hμ]]
    dsimp only
    rw [four_dim_even_time_reflect_spatial_plaquette links p.1 p.2.1 p.2.2 hμ hν]

/--
Exact negative/positive `SU(3)` Wilson action reflection identity under
`fourDimensionalEvenTimeReflectLinks`: the positive-half action on reflected links
equals the negative-half action on the original links.
-/
theorem su3_negative_half_action_eq_reflected_positive_half
    (n : ℕ) [NeZero n]
    (links : FourDimensionalGroupLinks SU3Matrix (2 * n)) :
    (∑ p ∈ su2EvenTimePositivePlaquettes n,
      su3ClassCost
        (fourDimensionalPlaquette (fourDimensionalEvenTimeReflectLinks links) p.1 p.2.1 p.2.2)) =
    ∑ p ∈ su2EvenTimeNegativePlaquettes n,
      su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) := by
  classical
  have himg :
      (su2EvenTimePositivePlaquettes n).image su2EvenTimeReflectPlaquetteIndex =
        su2EvenTimeNegativePlaquettes n :=
    su2_even_time_positive_image_eq_negative n
  rw [← himg, Finset.sum_image (@su2_even_time_reflect_plaquette_index_injective n).injOn]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpPhys : p ∈ fourDimensionalPlaquetteSet (2 * n) := (Finset.mem_filter.mp hp).1
  exact su3_reflected_link_plaquette_cost_eq_index_reflection links p hpPhys

noncomputable def su3EvenTimePositiveWilsonHalf
    (n : ℕ) [NeZero n]
    (links : FourDimensionalGroupLinks SU3Matrix (2 * n))
    (β : ℝ) : ℝ :=
  Real.exp (-(β * ∑ p ∈ su2EvenTimePositivePlaquettes n,
    su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)))

/--
Exact Osterwalder--Schrader Boltzmann-weight factorization for literal `SU(3)`:
`exp(-S(U)) = H_+(U) * H_+(Θ U) * K_cross(U)`.
-/
theorem su3_even_time_wilson_os_reflected_factorization
    (n : ℕ) [NeZero n]
    (links : FourDimensionalGroupLinks SU3Matrix (2 * n))
    (β : ℝ) :
    Real.exp (-(fourDimensionalClassAction (2 * n) su3ClassCost links β)) =
      su3EvenTimePositiveWilsonHalf n links β *
      su3EvenTimePositiveWilsonHalf n (fourDimensionalEvenTimeReflectLinks links) β *
      (Real.exp (-β * ((su2EvenTimeCrossingPlaquettes n).card : ℝ)) *
        Real.exp (β * ∑ p ∈ su2EvenTimeCrossingPlaquettes n,
          su3RelativeNormalizedTrace
            (fourDimPlaquetteFirstHalfPath links p.1 p.2.1 p.2.2)
            (fourDimPlaquetteSecondHalfPath links p.1 p.2.1 p.2.2))) := by
  rw [su3_even_time_wilson_boltzmann_os_split n links β]
  unfold su3EvenTimePositiveWilsonHalf
  rw [su3_negative_half_action_eq_reflected_positive_half n links]

------------------------------------------------------------------------
-- 2. Three-Sector Link-Index Haar Fubini Split for SU(3)
------------------------------------------------------------------------

abbrev SU3PositiveInteriorLinks (n : ℕ) [NeZero n] :=
  SU2PositiveInteriorLinkIndex n → SU3Matrix

abbrev SU3BoundaryTemporalLinks (n : ℕ) [NeZero n] :=
  SU2BoundaryTemporalLinkIndex n → SU3Matrix

abbrev SU3NegativeInteriorLinks (n : ℕ) [NeZero n] :=
  SU2NegativeInteriorLinkIndex n → SU3Matrix

abbrev SU3LinkSectorFields (n : ℕ) [NeZero n] :=
  SU3PositiveInteriorLinks n × (SU3BoundaryTemporalLinks n × SU3NegativeInteriorLinks n)

private noncomputable def su3OneLinkHaarMeasure : MeasureTheory.Measure SU3Matrix :=
  ((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
    MeasureTheory.Measure SU3Matrix)

noncomputable def su3PositiveInteriorHaar (n : ℕ) [NeZero n] :
    MeasureTheory.Measure (SU3PositiveInteriorLinks n) :=
  letI : Fintype (SU2PositiveInteriorLinkIndex n) := Fintype.ofFinite _
  MeasureTheory.Measure.pi (fun _ : SU2PositiveInteriorLinkIndex n => su3OneLinkHaarMeasure)

noncomputable def su3BoundaryTemporalHaar (n : ℕ) [NeZero n] :
    MeasureTheory.Measure (SU3BoundaryTemporalLinks n) :=
  letI : Fintype (SU2BoundaryTemporalLinkIndex n) := Fintype.ofFinite _
  MeasureTheory.Measure.pi (fun _ : SU2BoundaryTemporalLinkIndex n => su3OneLinkHaarMeasure)

noncomputable def su3NegativeInteriorHaar (n : ℕ) [NeZero n] :
    MeasureTheory.Measure (SU3NegativeInteriorLinks n) :=
  letI : Fintype (SU2NegativeInteriorLinkIndex n) := Fintype.ofFinite _
  MeasureTheory.Measure.pi (fun _ : SU2NegativeInteriorLinkIndex n => su3OneLinkHaarMeasure)

/-- Genuine three-sector reference Haar law on `SU(3)` link sectors. -/
noncomputable def su3LinkSectorHaar (n : ℕ) [NeZero n] :
    MeasureTheory.Measure (SU3LinkSectorFields n) :=
  (su3PositiveInteriorHaar n).prod
    ((su3BoundaryTemporalHaar n).prod (su3NegativeInteriorHaar n))

/-- Assemble the three `SU(3)` OS link sectors back into a flat physical link field. -/
noncomputable def su3LiteralSectorAssemble (n : ℕ) [NeZero n] :
    SU3LinkSectorFields n → (FourDimensionalLinkIndex (2 * n) → SU3Matrix) :=
  fun fields p =>
    match (su2LinkSectorSumEquiv n).symm p with
    | Sum.inl q => fields.1 q
    | Sum.inr (Sum.inl q) => fields.2.1 q
    | Sum.inr (Sum.inr q) => fields.2.2 q

theorem su3_literal_sector_assemble_measurable (n : ℕ) [NeZero n] :
    Measurable (su3LiteralSectorAssemble n) := by
  apply measurable_pi_lambda
  intro p
  let s := (su2LinkSectorSumEquiv n).symm p
  generalize hs : (su2LinkSectorSumEquiv n).symm p = s
  rcases s with q | q
  · simp [su3LiteralSectorAssemble, hs]
    fun_prop
  · rcases q with q | q
    · simp [su3LiteralSectorAssemble, hs]
      fun_prop
    · simp [su3LiteralSectorAssemble, hs]
      fun_prop

/--
The three-sector `SU(3)` Haar law maps to the flat product Haar on
`FourDimensionalLinkIndex (2 * n) → SU3Matrix`.
-/
theorem su3_link_sector_haar_split (n : ℕ) [NeZero n] :
    MeasureTheory.Measure.map
        (su3LiteralSectorAssemble n) (su3LinkSectorHaar n) =
      ((fourDimensionalFlatProductLinkHaar SU3Matrix (2 * n) :
        MeasureTheory.ProbabilityMeasure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) :
        MeasureTheory.Measure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) := by
  letI : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne n)⟩
  let μ : MeasureTheory.Measure SU3Matrix := su3OneLinkHaarMeasure
  letI : MeasureTheory.IsFiniteMeasure μ := by
    dsimp [μ, su3OneLinkHaarMeasure]
    infer_instance
  let P := SU2PositiveInteriorLinkIndex n
  let B := SU2BoundaryTemporalLinkIndex n
  let N := SU2NegativeInteriorLinkIndex n
  letI : Fintype P := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  letI : Fintype N := Fintype.ofFinite _
  letI : Fintype (P ⊕ B ⊕ N) := inferInstance
  letI : Fintype (B ⊕ N) := inferInstance
  letI : MeasureTheory.IsFiniteMeasure (su3PositiveInteriorHaar n) := by
    dsimp [su3PositiveInteriorHaar]
    infer_instance
  letI : MeasureTheory.IsFiniteMeasure (su3BoundaryTemporalHaar n) := by
    dsimp [su3BoundaryTemporalHaar]
    infer_instance
  letI : MeasureTheory.IsFiniteMeasure (su3NegativeInteriorHaar n) := by
    dsimp [su3NegativeInteriorHaar]
    infer_instance
  let inner :
      (B → SU3Matrix) × (N → SU3Matrix) ≃ᵐ ((B ⊕ N) → SU3Matrix) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : B ⊕ N => SU3Matrix)).symm
  let outer :
      (P → SU3Matrix) × ((B ⊕ N) → SU3Matrix) ≃ᵐ ((P ⊕ (B ⊕ N)) → SU3Matrix) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : P ⊕ (B ⊕ N) => SU3Matrix)).symm
  let reindex :
      ((P ⊕ (B ⊕ N)) → SU3Matrix) ≃ᵐ (FourDimensionalLinkIndex (2 * n) → SU3Matrix) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : FourDimensionalLinkIndex (2 * n) => SU3Matrix)
      (su2LinkSectorSumEquiv n)
  have hInner : MeasureTheory.MeasurePreserving inner
      ((su3BoundaryTemporalHaar n).prod (su3NegativeInteriorHaar n))
      (MeasureTheory.Measure.pi (fun _ : B ⊕ N => μ)) := by
    simpa [inner, B, N, μ, su3BoundaryTemporalHaar, su3NegativeInteriorHaar, su3OneLinkHaarMeasure]
      using (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : B ⊕ N => μ))
  have hPosInner : MeasureTheory.MeasurePreserving
      (fun fields : SU3LinkSectorFields n => (fields.1, inner fields.2))
      (su3LinkSectorHaar n)
      ((su3PositiveInteriorHaar n).prod (MeasureTheory.Measure.pi (fun _ : B ⊕ N => μ))) :=
    MeasureTheory.MeasurePreserving.prod
      (MeasureTheory.MeasurePreserving.id (su3PositiveInteriorHaar n))
      hInner
  have hOuter : MeasureTheory.MeasurePreserving outer
      ((su3PositiveInteriorHaar n).prod (MeasureTheory.Measure.pi (fun _ : B ⊕ N => μ)))
      (MeasureTheory.Measure.pi (fun _ : P ⊕ (B ⊕ N) => μ)) := by
    simpa [outer, P, B, N, μ, su3PositiveInteriorHaar, su3OneLinkHaarMeasure]
      using (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : P ⊕ (B ⊕ N) => μ))
  have hReindex : MeasureTheory.MeasurePreserving reindex
      (MeasureTheory.Measure.pi (fun _ : P ⊕ (B ⊕ N) => μ))
      (MeasureTheory.Measure.pi (fun _ : FourDimensionalLinkIndex (2 * n) => μ)) := by
    simpa [reindex, P, B, N] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : FourDimensionalLinkIndex (2 * n) => μ) (su2LinkSectorSumEquiv n))
  have hAll := hReindex.comp (hOuter.comp hPosInner)
  have hfun :
      (fun fields : SU3LinkSectorFields n => reindex (outer (fields.1, inner fields.2))) =
        su3LiteralSectorAssemble n := by
    classical
    funext fields p
    by_cases hp : su2PositiveInteriorLink n p
    · have he : su2LinkSectorSumEquiv n (Sum.inl ⟨p, hp⟩) = p := rfl
      simpa [reindex, outer, inner, su3LiteralSectorAssemble, su2LinkSectorSumEquiv, hp, he]
        using (Equiv.piCongrLeft_sumInl
          (fun _ : FourDimensionalLinkIndex (2 * n) => SU3Matrix)
          (su2LinkSectorSumEquiv n) fields.1
          ((Equiv.sumPiEquivProdPi (fun _ : B ⊕ N => SU3Matrix)).symm fields.2)
          ⟨p, hp⟩)
    · by_cases hb : su2ReflectionBoundaryTemporalLink n p
      · have he : su2LinkSectorSumEquiv n (Sum.inr (Sum.inl ⟨p, hb⟩)) = p := rfl
        simpa [reindex, outer, inner, su3LiteralSectorAssemble, su2LinkSectorSumEquiv, hp, hb, he]
          using (Equiv.piCongrLeft_sumInr
            (fun _ : FourDimensionalLinkIndex (2 * n) => SU3Matrix)
            (su2LinkSectorSumEquiv n) fields.1
            ((Equiv.sumPiEquivProdPi (fun _ : B ⊕ N => SU3Matrix)).symm fields.2)
            (Sum.inl ⟨p, hb⟩))
      · have hneg : su2NegativeInteriorLink n p := by
          rcases su2_even_time_link_cut_exhaustive n p with hpos | hneg | hboundary
          · exact False.elim (hp hpos)
          · exact hneg
          · exact False.elim (hb hboundary)
        have he : su2LinkSectorSumEquiv n (Sum.inr (Sum.inr ⟨p, hneg⟩)) = p := rfl
        simpa [reindex, outer, inner, su3LiteralSectorAssemble, su2LinkSectorSumEquiv, hp, hb, he]
          using (Equiv.piCongrLeft_sumInr
            (fun _ : FourDimensionalLinkIndex (2 * n) => SU3Matrix)
            (su2LinkSectorSumEquiv n) fields.1
            ((Equiv.sumPiEquivProdPi (fun _ : B ⊕ N => SU3Matrix)).symm fields.2)
            (Sum.inr ⟨p, hneg⟩))
  rw [← hfun]
  calc
    MeasureTheory.Measure.map
        (fun fields : SU3LinkSectorFields n => reindex (outer (fields.1, inner fields.2)))
        (su3LinkSectorHaar n) =
        MeasureTheory.Measure.pi (fun _ : FourDimensionalLinkIndex (2 * n) => μ) := hAll.map_eq
    _ = ((fourDimensionalFlatProductLinkHaar SU3Matrix (2 * n) :
        MeasureTheory.ProbabilityMeasure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) :
        MeasureTheory.Measure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) := by
      simp [fourDimensionalFlatProductLinkHaar, μ, su3OneLinkHaarMeasure]

/--
Same-object identification of `fourDimensionalNativeLinkHaar SU3Matrix (2 * n)` with
the pushforward of the three-sector Haar measure `su3LinkSectorHaar n`.
-/
theorem su3_native_link_haar_eq_sector_map (n : ℕ) [NeZero n] :
    MeasureTheory.Measure.map
        (fun fields : SU3LinkSectorFields n =>
          fourDimensionalUnflattenLinks (su3LiteralSectorAssemble n fields))
        (su3LinkSectorHaar n) =
      ((fourDimensionalNativeLinkHaar SU3Matrix (2 * n) :
        MeasureTheory.ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * n))) :
        MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix (2 * n))) := by
  letI : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne n)⟩
  have hmeasUnflatten :
      Measurable (@fourDimensionalUnflattenLinks SU3Matrix _ (2 * n)) := by
    apply measurable_pi_lambda
    intro x
    apply measurable_pi_lambda
    intro μ
    exact measurable_pi_apply (x, μ)
  calc
    MeasureTheory.Measure.map
        (fun fields : SU3LinkSectorFields n =>
          fourDimensionalUnflattenLinks (su3LiteralSectorAssemble n fields))
        (su3LinkSectorHaar n)
      = MeasureTheory.Measure.map
          (@fourDimensionalUnflattenLinks SU3Matrix _ (2 * n))
          (MeasureTheory.Measure.map (su3LiteralSectorAssemble n) (su3LinkSectorHaar n)) := by
        rw [MeasureTheory.Measure.map_map hmeasUnflatten (su3_literal_sector_assemble_measurable n)]
        rfl
    _ = MeasureTheory.Measure.map
          (@fourDimensionalUnflattenLinks SU3Matrix _ (2 * n))
          ((fourDimensionalFlatProductLinkHaar SU3Matrix (2 * n) :
            MeasureTheory.ProbabilityMeasure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) :
            MeasureTheory.Measure (FourDimensionalLinkIndex (2 * n) → SU3Matrix)) := by
        rw [su3_link_sector_haar_split n]
    _ = ((fourDimensionalProductLinkHaar SU3Matrix (2 * n) :
          MeasureTheory.ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * n))) :
          MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix (2 * n))) :=
        four_dimensional_flat_product_link_haar_map_unflatten SU3Matrix (2 * n)
    _ = ((fourDimensionalNativeLinkHaar SU3Matrix (2 * n) :
          MeasureTheory.ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * n))) :
          MeasureTheory.Measure (FourDimensionalGroupLinks SU3Matrix (2 * n))) :=
        (four_dimensional_native_haar_eq_product_haar_closed SU3Matrix (2 * n)).symm

------------------------------------------------------------------------
-- 3. Crossing Boundary-Gauge Absorption & Unit-Boundary OS-RP
------------------------------------------------------------------------

/--
Exact `SU(3)` crossing boundary-gauge absorption identity:
`Re Tr((b₀ * R) (L * b₁)†) / 3 = Re Tr(R (b₀⁻¹ * L * b₁)†) / 3`.
-/
theorem su3_relative_normalized_trace_absorb_endpoint_gauge
    (b₀ b₁ L R : SU3Matrix) :
    su3RelativeNormalizedTrace (b₀ * R) (L * b₁) =
      su3RelativeNormalizedTrace R (b₀⁻¹ * L * b₁) := by
  unfold su3RelativeNormalizedTrace
  have hmat1 : ((b₀ * R).1 * Matrix.conjTranspose (L * b₁).1) =
      b₀.1 * R.1 * Matrix.conjTranspose b₁.1 * Matrix.conjTranspose L.1 := by
    change (b₀.1 * R.1) * Matrix.conjTranspose (L.1 * b₁.1) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have hinv : (b₀⁻¹).1 = Matrix.conjTranspose b₀.1 := rfl
  have hmat2 : (R.1 * Matrix.conjTranspose (b₀⁻¹ * L * b₁).1) =
      R.1 * Matrix.conjTranspose b₁.1 * Matrix.conjTranspose L.1 * b₀.1 := by
    change R.1 * Matrix.conjTranspose (b₀⁻¹.1 * L.1 * b₁.1) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hinv, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hmat1, hmat2]
  rw [show b₀.1 * R.1 * Matrix.conjTranspose b₁.1 * Matrix.conjTranspose L.1 =
      b₀.1 * (R.1 * Matrix.conjTranspose b₁.1 * Matrix.conjTranspose L.1) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm b₀.1 (R.1 * Matrix.conjTranspose b₁.1 * Matrix.conjTranspose L.1)]

/--
At unit temporal boundary (`b₀ = b₁ = 1`), the `SU(3)` crossing-plaquette
exponential kernel integrates nonnegatively against `su3PositiveInteriorHaar n`
for every measurable `L¹` positive-half functional `F`.
-/
theorem su3_unit_boundary_crossing_integral_rp
    (n : ℕ) [NeZero n]
    {ι : Type*} [DecidableEq ι]
    (P : Finset ι)
    (A : ι → SU3PositiveInteriorLinks n → SU3Matrix)
    (hA : ∀ p ∈ P, Measurable (A p))
    (β : ℝ) (hβ : 0 ≤ β)
    (F : SU3PositiveInteriorLinks n → ℝ)
    (hFMeas : Measurable F)
    (hFInt : MeasureTheory.Integrable F (su3PositiveInteriorHaar n)) :
    0 ≤ ∫ uPos, ∫ uNeg,
      F uPos *
        (Real.exp (-β * (P.card : ℝ)) *
          Real.exp (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p uPos) (A p uNeg))) *
        F uNeg ∂(su3PositiveInteriorHaar n) ∂(su3PositiveInteriorHaar n) := by
  letI : Fintype (SU2PositiveInteriorLinkIndex n) := Fintype.ofFinite _
  letI : MeasureTheory.IsFiniteMeasure (su3PositiveInteriorHaar n) := by
    dsimp [su3PositiveInteriorHaar]
    letI : MeasureTheory.IsFiniteMeasure su3OneLinkHaarMeasure := by
      dsimp [su3OneLinkHaarMeasure]
      infer_instance
    infer_instance
  have hExp := su3_crossing_plaquette_exponential_integral_rp
    (su3PositiveInteriorHaar n) P A hA β hβ F hFMeas hFInt
  have heq :
      (∫ uPos, ∫ uNeg,
        F uPos *
          (Real.exp (-β * (P.card : ℝ)) *
            Real.exp (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p uPos) (A p uNeg))) *
          F uNeg ∂(su3PositiveInteriorHaar n) ∂(su3PositiveInteriorHaar n)) =
      Real.exp (-β * (P.card : ℝ)) *
        (∫ uPos, ∫ uNeg,
          F uPos *
            Real.exp (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p uPos) (A p uNeg)) *
            F uNeg ∂(su3PositiveInteriorHaar n) ∂(su3PositiveInteriorHaar n)) := by
    have hinner : ∀ uPos,
        (∫ uNeg,
          F uPos *
            (Real.exp (-β * (P.card : ℝ)) *
              Real.exp (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p uPos) (A p uNeg))) *
            F uNeg ∂(su3PositiveInteriorHaar n)) =
        Real.exp (-β * (P.card : ℝ)) *
          ∫ uNeg,
            F uPos *
              Real.exp (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p uPos) (A p uNeg)) *
              F uNeg ∂(su3PositiveInteriorHaar n) := by
      intro uPos
      have hfn :
          (fun uNeg =>
            F uPos *
              (Real.exp (-β * (P.card : ℝ)) *
                Real.exp (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p uPos) (A p uNeg))) *
              F uNeg) =
          fun uNeg =>
            Real.exp (-β * (P.card : ℝ)) *
              (F uPos *
                Real.exp (β * ∑ p ∈ P, su3RelativeNormalizedTrace (A p uPos) (A p uNeg)) *
                F uNeg) := by
        funext uNeg
        ring
      rw [hfn, MeasureTheory.integral_const_mul]
    simp_rw [hinner, MeasureTheory.integral_const_mul]
  rw [heq]
  exact mul_nonneg (Real.exp_pos _).le hExp

end RequestProject.YangMills
