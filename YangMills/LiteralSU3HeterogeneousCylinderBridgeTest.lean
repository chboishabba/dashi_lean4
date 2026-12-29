import YangMills.LiteralSU3HeterogeneousCylinderBridge
import YangMills.LiteralSU3SiteHyperplaneOSShiftTest

/-!
# Literal SU(3) Heterogeneous-Cylinder Bridge Test

## Source Attribution
- **External sources:**
  - K. Osterwalder and E. Seiler, *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`.
  - K. Osterwalder and R. Schrader, *Communications in Mathematical Physics* 31 (1973),
    83–112, DOI `10.1007/BF01645738`.
  - K. G. Wilson, *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`.
- **Attribution boundary:**
  - Concrete consumer test instantiating `su3HeterogeneousCylinderOSAdapter`
    and `su3_heterogeneous_cutoff_os2` on
    `su3OriginTemporalPlaquetteMarginObs (k + 2) (by omega)` (`M = k + 2 ≥ 2`,
    `L = 2 * M > 1`), checking foundational axioms only, with no continuum-limit,
    Gram-contraction, transfer-matrix, clustering, spectral-gap, or Clay-promotion
    claims.
-/

namespace RequestProject.YangMills

open MeasureTheory

#print axioms RequestProject.YangMills.su3_heterogeneous_cutoff_os2
#print axioms RequestProject.YangMills.su3HeterogeneousCylinderOSAdapter

section ConcreteBridgeTest

/-- Concrete margin-1 family of `SU(3)` positive-half observables for every cutoff
`k : ℕ` (`M = k + 2 ≥ 2`, `L = 2 * (k + 2) > 1`). -/
noncomputable def su3ConcreteMarginRawFamily :
    ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2) :=
  fun k _ =>
    SU3MarginObservable.toPosHalf 1
      (su3OriginTemporalPlaquetteMarginObs (k + 2) (by omega))

/-- Concrete E1 intermediate adapter for the literal `SU(3)` margin-1 origin
temporal plaquette family. -/
noncomputable def su3ConcreteHeterogeneousCylinderAdapter
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) :
    SU3HeterogeneousCylinderOSAdapter :=
  su3HeterogeneousCylinderOSAdapter β hβ su3ConcreteMarginRawFamily

/-- Concrete finite-cutoff OS2 positivity check at any cutoff `k`. -/
theorem su3_concrete_heterogeneous_cutoff_os2
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (m r : ℕ) (tests : Fin r → SU3PositivePrefixTest) (coeff : Fin r → ℝ) (k : ℕ) :
    0 ≤ ∫ x,
      (∑ i : Fin r, ∑ j : Fin r,
        (coeff i * coeff j) •
          (su3ConcreteHeterogeneousCylinderAdapter β hβ).reflectedProduct m
            (tests i) (tests j)) x
      ∂((((su3ConcreteHeterogeneousCylinderAdapter β hβ).prefixMarginal m k :
        ProbabilityMeasure (Fin m → ℝ)) : Measure (Fin m → ℝ))) :=
  (su3ConcreteHeterogeneousCylinderAdapter β hβ).cutoffPhysicalOS2 m r tests coeff k

#print axioms RequestProject.YangMills.su3_concrete_heterogeneous_cutoff_os2

end ConcreteBridgeTest

end RequestProject.YangMills
