import YangMills.LiteralSU3CollarConditionalCancellation

noncomputable section

namespace RequestProject.YangMills

open scoped BigOperators
open MeasureTheory

/-- Full Gibbs-to-collar Fubini identity for a bounded measurable observable of
the gauge-fixed full link field. The observable may depend on collar and
exterior variables. -/
theorem su3_collar_gibbs_fubini_identity
    (L : ℕ) [NeZero L] {R : ℕ} (hRL : R + 3 ≤ L)
    (x₀ : FourDimensionalTorusSite L) {β : ℝ} (hβ : 0 ≤ β)
    (G : FourDimensionalGroupLinks SU3Matrix L → ℝ)
    (hG_meas : Measurable G) {M : ℝ}
    (hG_bnd : ∀ links, |G links| ≤ M) :
    (∫ links, G (su3CubeTreeGaugeLinks x₀ (R + 2) links)
        ∂((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L))) =
      (1 / su3WilsonPartition L β) *
        ∫ q : (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
            (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix),
          (∫ u_in, G (su3CollarInsertOnes x₀ R u_in q.1 q.2) *
              Real.exp (-(fourDimensionalClassAction L su3ClassCost
                (su3CollarInsertOnes x₀ R u_in q.1 q.2) β))
              ∂(su3CollarInternalHaar L x₀ R))
          ∂((su3CollarBoundaryHaar L x₀ R).prod
            (su3CollarExternalHaar L x₀ R)) := by
  let haarL : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    ((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
  have hg_meas : Measurable (su3CubeTreeGaugeLinks (L := L) x₀ (R + 2)) :=
    su3_cube_tree_gauge_transform_measurable L x₀ (R + 2)
  change (∫ links, G (su3CubeTreeGaugeLinks x₀ (R + 2) links)
      ∂(haarL.tilted (fun links =>
        -(fourDimensionalClassAction L su3ClassCost links β)))) = _
  rw [MeasureTheory.integral_tilted]
  have hZ :
      (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
        ∂haarL) = su3WilsonPartition L β := rfl
  simp_rw [smul_eq_mul, hZ]
  have hpt :
      (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        (Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) /
          su3WilsonPartition L β) *
          G (su3CubeTreeGaugeLinks x₀ (R + 2) links)) =
      (fun links => (1 / su3WilsonPartition L β) *
        (G (su3CubeTreeGaugeLinks x₀ (R + 2) links) *
          Real.exp (-(fourDimensionalClassAction L su3ClassCost
            (su3CubeTreeGaugeLinks x₀ (R + 2) links) β)))) := by
    funext links
    have hinv := four_dimensional_class_action_gauge_invariant L su3ClassCost
      su3_class_cost_conj_invariant (su3CubeTreeGauge x₀ (R + 2) links) links β
    change _ = (1 / su3WilsonPartition L β) *
      (G (su3CubeTreeGaugeLinks x₀ (R + 2) links) *
        Real.exp (-(fourDimensionalClassAction L su3ClassCost
          (fourDimensionalGaugeTransform (su3CubeTreeGauge x₀ (R + 2) links)
            links) β)))
    rw [hinv]
    ring
  rw [hpt, integral_const_mul]
  congr 1
  let G_weight : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => G links *
      Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
  have hG_weight_meas : Measurable G_weight :=
    hG_meas.mul (su3_four_dimensional_class_action_measurable L β)
  have hRL' : (R + 2) + 1 ≤ L := by omega
  rw [← integral_map hg_meas.aemeasurable
      hG_weight_meas.aestronglyMeasurable,
    su3_cube_tree_gauge_links_haar_factorization L hRL' x₀,
    integral_map (su3_cube_tree_gauge_insertOnes_measurable L x₀ (R + 2)).aemeasurable
      hG_weight_meas.aestronglyMeasurable,
    su3_collar_nonTree_haar_eq_map_split L x₀ R]
  let split_fn :
      (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) ×
      (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
      (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) →
      (SU3CubeNonTreeIndex L x₀ (R + 2) → SU3Matrix) :=
    fun p => su3CollarSplitCombine x₀ R p.1 p.2.1 p.2.2
  have hsplit_meas : Measurable split_fn := by
    classical
    refine measurable_pi_lambda _ fun e => ?_
    dsimp [split_fn, su3CollarSplitCombine]
    by_cases h_in : IsCollarInternalCubeLink x₀ R e.1.1 e.1.2
    · simp only [dif_pos h_in]
      exact (measurable_pi_apply
        (⟨e, h_in⟩ : SU3CollarInternalNonTreeIndex L x₀ R)).comp measurable_fst
    · simp only [dif_neg h_in]
      by_cases h_cube : IsCubeLink x₀ (R + 2) e.1.1 e.1.2
      · simp only [dif_pos h_cube]
        exact (measurable_pi_apply
          (⟨e, h_cube, h_in⟩ : SU3CollarBoundaryNonTreeIndex L x₀ R)).comp
          (measurable_fst.comp measurable_snd)
      · simp only [dif_neg h_cube]
        exact (measurable_pi_apply
          (⟨e, h_cube⟩ : SU3CollarExternalNonTreeIndex L x₀ R)).comp
          (measurable_snd.comp measurable_snd)
  change (∫ y, (G_weight ∘ su3CubeTreeGaugeInsertOnes x₀ (R + 2)) y ∂Measure.map split_fn
    ((su3CollarInternalHaar L x₀ R).prod
      ((su3CollarBoundaryHaar L x₀ R).prod (su3CollarExternalHaar L x₀ R)))) = _
  rw [integral_map hsplit_meas.aemeasurable
    (hG_weight_meas.comp
      (su3_cube_tree_gauge_insertOnes_measurable L x₀ (R + 2))).aestronglyMeasurable]
  haveI : IsProbabilityMeasure (su3CollarInternalHaar L x₀ R) := by
    dsimp [su3CollarInternalHaar]; infer_instance
  haveI : IsProbabilityMeasure (su3CollarBoundaryHaar L x₀ R) := by
    dsimp [su3CollarBoundaryHaar]; infer_instance
  haveI : IsProbabilityMeasure (su3CollarExternalHaar L x₀ R) := by
    dsimp [su3CollarExternalHaar]; infer_instance
  have hG_prod_int :
      Integrable
        (fun p :
          (SU3CollarInternalNonTreeIndex L x₀ R → SU3Matrix) ×
          (SU3CollarBoundaryNonTreeIndex L x₀ R → SU3Matrix) ×
          (SU3CollarExternalNonTreeIndex L x₀ R → SU3Matrix) =>
          G_weight (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2))
        ((su3CollarInternalHaar L x₀ R).prod
          ((su3CollarBoundaryHaar L x₀ R).prod
            (su3CollarExternalHaar L x₀ R))) := by
    refine Integrable.of_bound
      ((hG_weight_meas.comp
        (su3_collar_insertOnes_measurable L x₀ R)).aestronglyMeasurable)
      (max M 0) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp [G_weight]
    rw [abs_mul,
      abs_of_pos (su3_wilson_weight_bounded L β hβ _).1]
    have hG1 :
        |G (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2)| ≤ max M 0 :=
      (hG_bnd _).trans (le_max_left M 0)
    have hW1 := (su3_wilson_weight_bounded L β hβ
      (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2)).2
    nlinarith [abs_nonneg
      (G (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2)),
      (su3_wilson_weight_bounded L β hβ
        (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2)).1]
  change
    (∫ p, G_weight (su3CollarInsertOnes x₀ R p.1 p.2.1 p.2.2)
      ∂((su3CollarInternalHaar L x₀ R).prod
        ((su3CollarBoundaryHaar L x₀ R).prod
          (su3CollarExternalHaar L x₀ R)))) = _
  rw [MeasureTheory.integral_prod_symm _ hG_prod_int]

end RequestProject.YangMills
