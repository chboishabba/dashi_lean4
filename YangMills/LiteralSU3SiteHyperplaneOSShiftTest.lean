import YangMills.LiteralSU3SiteHyperplaneOSShift
import YangMills.LiteralSU3SiteHyperplaneOSRPTest

/-!
# Literal SU(3) Site-Hyperplane Interior-Margin Time Shift Test

## Source Attribution
- **External sources:**
  - K. Osterwalder and E. Seiler, *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`.
  - K. Osterwalder and R. Schrader, *Communications in Mathematical Physics* 31 (1973),
    83–112, DOI `10.1007/BF01645738`.
  - K. G. Wilson, *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`.
- **Attribution boundary:**
  - Concrete consumer test instantiating `SU3MarginObservable M 1`,
    `su3MarginTimeShift M 0`, `su3_wilson_gibbs_timeShift_expectation_invariant`,
    and `su3SiteHyperplaneOSGramData` for `2 ≤ M`, checking foundational axioms
    only, with no infinite-volume, continuum, clustering, spectral-gap,
    transfer-matrix, or Clay-promotion claims.
-/

namespace RequestProject.YangMills

open MeasureTheory

#print axioms RequestProject.YangMills.su3_wilson_gibbs_timeShift_expectation_invariant
#print axioms RequestProject.YangMills.su3MarginTimeShift
#print axioms RequestProject.YangMills.su3SiteHyperplaneQuotientTranslation

section ConcreteMarginShiftTest

variable (M : ℕ) [NeZero M]

/-- For `2 ≤ M`, `su3OriginTemporalPlaquetteCost M` has interior time-margin `1`
(all four links of the plaquette at `0` in directions `(0, 1)` lie in `isSU3MarginCoord M 1`). -/
noncomputable def su3OriginTemporalPlaquetteMarginObs (hM : 2 ≤ M) :
    SU3MarginObservable M 1 where
  toFun := su3OriginTemporalPlaquetteCost M
  measurable := su3OriginTemporalPlaquetteCost_measurable M
  bounded := ⟨2, su3OriginTemporalPlaquetteCost_bounded M⟩
  supported := fun l₁ l₂ hEq => by
    unfold su3OriginTemporalPlaquetteCost fourDimensionalPlaquette
    have h0_val : ((0 : FourDimensionalTorusSite (2 * M)) 0).val = 0 := ZMod.val_zero
    have h1_val : (fourDimensionalShift (0 : FourDimensionalTorusSite (2 * M)) 0 0).val = 1 := by
      have hlt2 : 1 < 2 * M := by omega
      have hcast : ((1 : ℕ) : ZMod (2 * M)) = (0 : ZMod (2 * M)) + 1 := by
        push_cast; simp
      simp only [fourDimensionalShift, Function.update_self, Pi.zero_apply]
      rw [← hcast, ZMod.val_natCast_of_lt hlt2]
    have h01_val : (fourDimensionalShift (0 : FourDimensionalTorusSite (2 * M)) 1 0).val = 0 := by
      simp [fourDimensionalShift]
    have h1 : l₁ 0 0 = l₂ 0 0 := by
      refine hEq (0, 0) (Or.inl ⟨rfl, ?_⟩)
      rw [h0_val]
      omega
    have h2 : l₁ (fourDimensionalShift 0 0) 1 = l₂ (fourDimensionalShift 0 0) 1 := by
      refine hEq (fourDimensionalShift 0 0, 1) (Or.inr ⟨(by decide : (1 : Fin 4) ≠ 0), ?_⟩)
      rw [h1_val]
      omega
    have h3 : l₁ (fourDimensionalShift 0 1) 0 = l₂ (fourDimensionalShift 0 1) 0 := by
      refine hEq (fourDimensionalShift 0 1, 0) (Or.inl ⟨rfl, ?_⟩)
      rw [h01_val]
      omega
    have h4 : l₁ 0 1 = l₂ 0 1 := by
      refine hEq (0, 1) (Or.inr ⟨(by decide : (1 : Fin 4) ≠ 0), ?_⟩)
      rw [h0_val]
      omega
    rw [h1, h2, h3, h4]

/-- One-step shifted origin temporal plaquette observable (margin `0`, staying in
`isSU3PosOrBdryCoord M` without wrapping `t = M` into the negative half). -/
noncomputable def su3ShiftedOriginPlaquetteObs (hM : 2 ≤ M) :
    SU3PosHalfObservable M :=
  SU3MarginObservable.toPosHalf 0
    (su3MarginTimeShift M 0 (su3OriginTemporalPlaquetteMarginObs M hM))

/-- The shifted origin plaquette observable satisfies finite-lattice OS-Gram
nonnegativity under `su3SiteHyperplaneOSGramData M β hβ`. -/
theorem su3_shifted_origin_plaquette_os_gram_nonneg
    (hM : 2 ≤ M) (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ (su3SiteHyperplaneOSGramData M β hβ).gram
      (su3ShiftedOriginPlaquetteObs M hM)
      (su3ShiftedOriginPlaquetteObs M hM) :=
  (su3SiteHyperplaneOSGramData M β hβ).positive (su3ShiftedOriginPlaquetteObs M hM)

/-- The shifted origin plaquette observable has the exact same finite-torus Gibbs
expectation as the unshifted origin plaquette observable. -/
theorem su3_shifted_origin_plaquette_expectation_eq
    (hM : 2 ≤ M) (β : ℝ) (hβ : 0 ≤ β) :
    (∫ links, (su3ShiftedOriginPlaquetteObs M hM).toFun links
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))) =
    ∫ links, su3OriginTemporalPlaquetteCost M links
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) := by
  change (∫ links, su3OriginTemporalPlaquetteCost M (su3TimeShiftLinks (2 * M) links)
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))) = _
  exact su3_wilson_gibbs_timeShift_expectation_invariant (2 * M) β hβ
    (su3OriginTemporalPlaquetteCost M)

end ConcreteMarginShiftTest

end RequestProject.YangMills
