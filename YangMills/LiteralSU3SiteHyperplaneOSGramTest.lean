import YangMills.LiteralSU3SiteHyperplaneOSGram
import YangMills.LiteralSU3SiteHyperplaneOSRPTest

/-!
# Literal SU(3) Site-Hyperplane OS-Gram Concrete Consumer Test

## Source Attribution
- **External sources:**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`.
  - K. Osterwalder and R. Schrader, "Axioms for Euclidean Green's Functions",
    *Communications in Mathematical Physics* 31 (1973), 83–112,
    DOI `10.1007/BF01645738`.
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`.
- **Attribution boundary:**
  - This file is a DASHI formal consumer/test instantiating
    `su3SiteHyperplaneOSGramData` and `su3_site_hyperplane_os_gram_cauchy_schwarz`
    on concrete observables (`su3OriginTemporalPlaquetteCost`, `su3SiteWeightPos`),
    checking foundational axioms only, without claiming continuum limits,
    time-translation invariance, transfer-matrix positivity, spectral gap,
    or Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

#print axioms RequestProject.YangMills.su3SiteHyperplaneOSGramData
#print axioms RequestProject.YangMills.su3_site_hyperplane_os_gram_cauchy_schwarz

section ConcreteOSGramTests

variable (M : ℕ) [NeZero M]

/-- Concrete `SU3PosHalfObservable` packaging `su3OriginTemporalPlaquetteCost M`. -/
noncomputable def su3OriginTemporalPlaquetteObs : SU3PosHalfObservable M where
  toFun := su3OriginTemporalPlaquetteCost M
  measurable := su3OriginTemporalPlaquetteCost_measurable M
  bounded := ⟨2, su3OriginTemporalPlaquetteCost_bounded M⟩
  supported := su3OriginTemporalPlaquetteCost_posOrBdry_supported M

/-- Concrete `SU3PosHalfObservable` packaging `su3SiteWeightPos M β`. -/
noncomputable def su3SiteWeightPosObs (β : ℝ) (hβ : 0 ≤ β) : SU3PosHalfObservable M where
  toFun := su3SiteWeightPos M β
  measurable := by
    unfold su3SiteWeightPos
    refine Real.measurable_exp.comp (Measurable.neg (Measurable.const_mul ?_ β))
    refine Finset.measurable_sum _ fun p _ => su3_class_cost_measurable.comp ?_
    unfold fourDimensionalPlaquette
    have hlink (x : FourDimensionalTorusSite (2 * M)) (μ : Fin 4) :
        Measurable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) => links x μ) :=
      (measurable_pi_apply μ).comp (measurable_pi_apply x)
    exact ((((hlink _ _).mul (hlink _ _)).mul (continuous_inv.measurable.comp (hlink _ _))).mul
      (continuous_inv.measurable.comp (hlink _ _)))
  bounded := by
    refine ⟨1, fun links => ?_⟩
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
  supported := fun _ _ hEq => su3SiteWeightPos_depends_on_posOrBdry M β hEq

/-- Concrete OS-Gram nonnegativity for `su3OriginTemporalPlaquetteObs M`. -/
theorem su3_origin_temporal_plaquette_os_gram_nonneg
    (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ (su3SiteHyperplaneOSGramData M β hβ).gram
      (su3OriginTemporalPlaquetteObs M) (su3OriginTemporalPlaquetteObs M) :=
  (su3SiteHyperplaneOSGramData M β hβ).positive (su3OriginTemporalPlaquetteObs M)

/-- Concrete OS-Gram symmetry between `su3OriginTemporalPlaquetteObs M` and
`su3SiteWeightPosObs M β hβ`. -/
theorem su3_origin_plaquette_weight_os_gram_symm
    (β : ℝ) (hβ : 0 ≤ β) :
    (su3SiteHyperplaneOSGramData M β hβ).gram
        (su3OriginTemporalPlaquetteObs M) (su3SiteWeightPosObs M β hβ) =
      (su3SiteHyperplaneOSGramData M β hβ).gram
        (su3SiteWeightPosObs M β hβ) (su3OriginTemporalPlaquetteObs M) :=
  (su3SiteHyperplaneOSGramData M β hβ).symmetric.eq _ _

/-- Concrete OS Cauchy–Schwarz inequality on `su3SiteHyperplaneOSPreHilbert M β hβ`
for `su3OriginTemporalPlaquetteObs M` and `su3SiteWeightPosObs M β hβ`. -/
theorem su3_origin_plaquette_weight_os_cauchy_schwarz
    (β : ℝ) (hβ : 0 ≤ β) :
    let data := su3SiteHyperplaneOSGramData M β hβ
    letI : InnerProductSpace ℝ data.PreHilbert := data.preHilbertInnerProductSpace
    |@inner ℝ data.PreHilbert _
        (Submodule.Quotient.mk (su3OriginTemporalPlaquetteObs M))
        (Submodule.Quotient.mk (su3SiteWeightPosObs M β hβ))| ≤
      ‖(Submodule.Quotient.mk (su3OriginTemporalPlaquetteObs M) : data.PreHilbert)‖ *
        ‖(Submodule.Quotient.mk (su3SiteWeightPosObs M β hβ) : data.PreHilbert)‖ :=
  su3_site_hyperplane_os_gram_cauchy_schwarz M β hβ
    (su3OriginTemporalPlaquetteObs M) (su3SiteWeightPosObs M β hβ)

/-- Canonical image of `su3OriginTemporalPlaquetteObs M` in the completed
finite-lattice OS Hilbert space `su3SiteHyperplaneOSHilbert M β hβ`. -/
noncomputable def su3OriginTemporalPlaquetteHilbertVec
    (β : ℝ) (hβ : 0 ≤ β) :
    su3SiteHyperplaneOSHilbert M β hβ :=
  (su3SiteHyperplaneOSGramData M β hβ).toHilbert
    (Submodule.Quotient.mk (su3OriginTemporalPlaquetteObs M))

end ConcreteOSGramTests

end RequestProject.YangMills
