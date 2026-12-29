import YangMills.LiteralSU3SiteHyperplaneOSRP

/-!
# Literal SU(3) Site-Hyperplane OS-RP Concrete Consumer Test

## Source Attribution
- **External sources (physics / lattice gauge theory):**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (finite-lattice reflection positivity for Wilson gauge theory).
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (Wilson plaquette action and plaquette cost).
- **Attribution boundary:**
  - Osterwalder–Seiler (1978) and Wilson (1974) provide the external
    reflection-positivity and lattice-action principles.
  - This file is a DASHI formal consumer/test instantiating
    `RequestProject.YangMills.su3_wilson_site_hyperplane_reflection_positivity`
    on concrete measurable bounded observables over
    `FourDimensionalGroupLinks SU3Matrix (2 * M)` and checking foundational axioms.
-/

namespace RequestProject.YangMills

open MeasureTheory

#print axioms RequestProject.YangMills.su3_wilson_site_hyperplane_reflection_positivity

section ConcreteObservables

variable (M : ℕ) [NeZero M]

/-- Concrete positive-half plaquette observable on literal `SU(3)` link fields:
the `su3ClassCost` of the temporal-spatial plaquette at site `0` in directions `(0, 1)`. -/
noncomputable def su3OriginTemporalPlaquetteCost
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  su3ClassCost (fourDimensionalPlaquette links 0 0 1)

omit [NeZero M] in
theorem su3OriginTemporalPlaquetteCost_measurable :
    Measurable (su3OriginTemporalPlaquetteCost M) := by
  unfold su3OriginTemporalPlaquetteCost
  refine su3_class_cost_measurable.comp ?_
  unfold fourDimensionalPlaquette
  have hlink (x : FourDimensionalTorusSite (2 * M)) (μ : Fin 4) :
      Measurable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) => links x μ) :=
    (measurable_pi_apply μ).comp (measurable_pi_apply x)
  exact ((((hlink _ _).mul (hlink _ _)).mul (continuous_inv.measurable.comp (hlink _ _))).mul
    (continuous_inv.measurable.comp (hlink _ _)))

omit [NeZero M] in
theorem su3OriginTemporalPlaquetteCost_bounded :
    ∀ links : FourDimensionalGroupLinks SU3Matrix (2 * M),
      |su3OriginTemporalPlaquetteCost M links| ≤ 2 := by
  intro links
  unfold su3OriginTemporalPlaquetteCost
  have hb := su3_class_cost_bounds (fourDimensionalPlaquette links 0 0 1)
  rw [abs_of_nonneg hb.1]
  exact hb.2

theorem su3OriginTemporalPlaquetteCost_posOrBdry_supported :
    ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
      (∀ q, isSU3PosOrBdryCoord M q → l₁ q.1 q.2 = l₂ q.1 q.2) →
      su3OriginTemporalPlaquetteCost M l₁ = su3OriginTemporalPlaquetteCost M l₂ := by
  intro l₁ l₂ hEq
  unfold su3OriginTemporalPlaquetteCost
  have hlt : (0 : Fin 4) < 1 := by decide
  have hpos : isSU3PosPlaquette M ((0 : FourDimensionalTorusSite (2 * M)), (0 : Fin 4), (1 : Fin 4)) := by
    refine Or.inl ⟨rfl, ?_⟩
    have h0 : ((0 : FourDimensionalTorusSite (2 * M)) 0) = (0 : ZMod (2 * M)) := rfl
    dsimp only
    rw [h0, ZMod.val_zero]
    exact NeZero.pos M
  exact congrArg su3ClassCost
    (su3_plaquette_pos_depends_on_posOrBdry M hEq
      (p := ((0 : FourDimensionalTorusSite (2 * M)), (0 : Fin 4), (1 : Fin 4))) hlt hpos)

/-- Concrete finite-lattice OS reflection positivity for the origin temporal plaquette cost
under the literal `SU(3)` Wilson Gibbs measure `su3FiniteWilsonProbability (2 * M) β hβ`. -/
theorem su3_origin_temporal_plaquette_os_rp
    (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ ∫ links,
      su3OriginTemporalPlaquetteCost M links *
        su3OriginTemporalPlaquetteCost M (su3SiteTimeReflectLinks (2 * M) links)
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :=
  su3_wilson_site_hyperplane_reflection_positivity M β hβ
    (su3OriginTemporalPlaquetteCost M)
    (su3OriginTemporalPlaquetteCost_measurable M)
    ⟨2, su3OriginTemporalPlaquetteCost_bounded M⟩
    (su3OriginTemporalPlaquetteCost_posOrBdry_supported M)

/-- Concrete finite-lattice OS reflection positivity for the positive-half Wilson
Boltzmann factor `su3SiteWeightPos M β` itself. -/
theorem su3_site_weight_pos_os_rp
    (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ ∫ links,
      su3SiteWeightPos M β links *
        su3SiteWeightPos M β (su3SiteTimeReflectLinks (2 * M) links)
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) := by
  refine su3_wilson_site_hyperplane_reflection_positivity M β hβ
    (su3SiteWeightPos M β) ?_ ⟨1, ?_⟩ ?_
  · unfold su3SiteWeightPos
    refine Real.measurable_exp.comp (Measurable.neg (Measurable.const_mul ?_ β))
    refine Finset.measurable_sum _ fun p _ => su3_class_cost_measurable.comp ?_
    unfold fourDimensionalPlaquette
    have hlink (x : FourDimensionalTorusSite (2 * M)) (μ : Fin 4) :
        Measurable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) => links x μ) :=
      (measurable_pi_apply μ).comp (measurable_pi_apply x)
    exact ((((hlink _ _).mul (hlink _ _)).mul (continuous_inv.measurable.comp (hlink _ _))).mul
      (continuous_inv.measurable.comp (hlink _ _)))
  · intro links
    have hnn : 0 ≤ su3SiteWeightPos M β links := (Real.exp_pos _).le
    have hle : su3SiteWeightPos M β links ≤ 1 := by
      unfold su3SiteWeightPos
      refine Real.exp_le_one_iff.mpr ?_
      have hsum_nn : 0 ≤ ∑ p ∈ su3PosPlaquetteSet M,
          su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) :=
        Finset.sum_nonneg fun p _ => (su3_class_cost_bounds _).1
      nlinarith [hβ, hsum_nn]
    rw [abs_of_nonneg hnn]
    exact hle
  · intro l₁ l₂ hEq
    exact su3SiteWeightPos_depends_on_posOrBdry M β hEq

/-- Finite-lattice OS quadratic-form positivity for any real linear combination
`a * F₁ + b * F₂` of bounded measurable positive-half-plus-boundary observables. -/
theorem su3_os_linear_combination_nonneg
    (β : ℝ) (hβ : 0 ≤ β)
    (F₁ F₂ : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ)
    (hF₁meas : Measurable F₁) (hF₂meas : Measurable F₂)
    (hF₁bound : ∃ C₁ : ℝ, ∀ links, |F₁ links| ≤ C₁)
    (hF₂bound : ∃ C₂ : ℝ, ∀ links, |F₂ links| ≤ C₂)
    (hF₁supp : ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
      (∀ q, isSU3PosOrBdryCoord M q → l₁ q.1 q.2 = l₂ q.1 q.2) → F₁ l₁ = F₁ l₂)
    (hF₂supp : ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
      (∀ q, isSU3PosOrBdryCoord M q → l₁ q.1 q.2 = l₂ q.1 q.2) → F₂ l₁ = F₂ l₂)
    (a b : ℝ) :
    0 ≤ ∫ links,
      (a * F₁ links + b * F₂ links) *
        (a * F₁ (su3SiteTimeReflectLinks (2 * M) links) +
         b * F₂ (su3SiteTimeReflectLinks (2 * M) links))
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) := by
  let F : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ :=
    fun links => a * F₁ links + b * F₂ links
  refine su3_wilson_site_hyperplane_reflection_positivity M β hβ F ?_ ?_ ?_
  · exact (measurable_const.mul hF₁meas).add (measurable_const.mul hF₂meas)
  · rcases hF₁bound with ⟨C₁, hC₁⟩
    rcases hF₂bound with ⟨C₂, hC₂⟩
    refine ⟨|a| * C₁ + |b| * C₂, fun links => ?_⟩
    dsimp [F]
    calc |a * F₁ links + b * F₂ links|
        ≤ |a * F₁ links| + |b * F₂ links| := abs_add_le _ _
      _ = |a| * |F₁ links| + |b| * |F₂ links| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * C₁ + |b| * C₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (hC₁ links) (abs_nonneg _))
                     (mul_le_mul_of_nonneg_left (hC₂ links) (abs_nonneg _))
  · intro l₁ l₂ hEq
    dsimp [F]
    rw [hF₁supp l₁ l₂ hEq, hF₂supp l₁ l₂ hEq]

end ConcreteObservables

end RequestProject.YangMills
