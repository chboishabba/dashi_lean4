import Integration.EisensteinJZeroHasseEulerConvergenceWeldExact
import Integration.EisensteinJZeroHeckeIdealCharacterExact
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic

/-!
# Original E36 Hecke terminal: integral ideal fractions and convergent Euler product

Reuse the actual main-owned ideal character and original complex local factors.
The quotient presentation below uses pairs of existing conductor-coprime
integral ideals and equality of cross products, not a new ideal type.
It is not yet an equivalence with Mathlib's fractional-ideal group or an
idèle character. The Euler theorem is on the literal rational-prime indexed
product in Re(s)>3/2, not an analytic continuation or GRH theorem.
Source-written; native acceptance pending.
-/

namespace Integration.EisensteinJZeroOriginalHeckeTerminalExact

open scoped BigOperators
open Dashi.EisensteinQuadraticAlgebraExact
open Integration.EisensteinJZeroHeckeConductorExact
open Integration.EisensteinJZeroHeckeIdealNormalizationExact
open Integration.EisensteinJZeroHeckeIdealCharacterExact
open Integration.EisensteinJZeroHeckeResidueUnitsExact
open Integration.EisensteinJZeroIntegralJacobiExact
open Integration.EisensteinJZeroFiniteEulerProductExact
open Integration.EisensteinJZeroConditionalAnalyticEulerExact
open Integration.EisensteinJZeroHasseEulerConvergenceWeldExact

abbrev CoprimeIdeal := ↥HeckeCoprimeIdealSubmonoid

theorem idealCharacter_ne_zero (I : CoprimeIdeal) :
    finiteIdealHeckeCharacter I ≠ 0 := by
  intro h
  have hc := normalizedIdealGenerator_congruent_one I.1 I.2
  change CongruentModHeckeConductor (finiteIdealHeckeCharacter I) 1 at hc
  rw [h] at hc
  unfold CongruentModHeckeConductor at hc
  have hd := (heckeConductor_dvd_iff_coordinates
    ((0 : EisensteinQA) - 1)).mp hc
  norm_num at hd

noncomputable def complexIdealCharacter : CoprimeIdeal →* ℂ :=
  eisensteinToComplex.toMonoidHom.comp finiteIdealHeckeCharacter

theorem complexIdealCharacter_ne_zero (I : CoprimeIdeal) :
    complexIdealCharacter I ≠ 0 := by
  intro h
  apply idealCharacter_ne_zero I
  apply eisensteinToComplex_injective
  simpa [complexIdealCharacter] using h

/-- A principal generator already satisfying the ray condition is its own
character value, on the actual original ideal carrier. -/
theorem character_principal_ray_one (I : CoprimeIdeal) (z : EisensteinQA)
    (hz : Ideal.span ({z} : Set EisensteinQA) = I.1)
    (hray : CongruentModHeckeConductor z 1) :
    finiteIdealHeckeCharacter I = z :=
  (normalizedIdealGenerator_unique I.1 I.2 z hz hray).symm

/-- Ratio of actual ideal-character values, not an independently selected
representative. -/
noncomputable def fractionalValue (I J : CoprimeIdeal) : ℂ :=
  complexIdealCharacter I / complexIdealCharacter J

theorem fractionalValue_crossProduct (I J K L : CoprimeIdeal)
    (h : I * L = K * J) :
    fractionalValue I J = fractionalValue K L := by
  apply (div_eq_div_iff (complexIdealCharacter_ne_zero J)
    (complexIdealCharacter_ne_zero L)).2
  simpa only [map_mul] using congrArg complexIdealCharacter h

/-- The complex ratio also separates actual cross-product ideal classes.
This is stronger than well-definedness and excludes hidden loss of ideals. -/
theorem fractionalValue_eq_iff_crossProduct (I J K L : CoprimeIdeal) :
    fractionalValue I J = fractionalValue K L ↔ I * L = K * J := by
  constructor
  · intro h
    have hc := (div_eq_div_iff (complexIdealCharacter_ne_zero J)
      (complexIdealCharacter_ne_zero L)).1 h
    have hc' : complexIdealCharacter (I * L) =
        complexIdealCharacter (K * J) := by
      simpa only [map_mul] using hc
    have he : finiteIdealHeckeCharacter (I * L) =
        finiteIdealHeckeCharacter (K * J) :=
      eisensteinToComplex_injective (by simpa [complexIdealCharacter] using hc')
    apply Subtype.ext
    have hs := congrArg (fun z : EisensteinQA =>
      Ideal.span ({z} : Set EisensteinQA)) he
    exact (normalizedIdealGenerator_spans (I * L).1 (I * L).2).symm.trans
      (hs.trans (normalizedIdealGenerator_spans (K * J).1 (K * J).2))
  · exact fractionalValue_crossProduct I J K L

theorem fractionalValue_mul (I J K L : CoprimeIdeal) :
    fractionalValue (I * K) (J * L) =
      fractionalValue I J * fractionalValue K L := by
  simp only [fractionalValue, map_mul]
  field_simp [complexIdealCharacter_ne_zero J, complexIdealCharacter_ne_zero L] <;> ring

theorem fractionalValue_self (I : CoprimeIdeal) :
    fractionalValue I I = 1 :=
  div_self (complexIdealCharacter_ne_zero I)

theorem fractionalValue_swap (I J : CoprimeIdeal) :
    fractionalValue J I = (fractionalValue I J)⁻¹ := by
  simp [fractionalValue, inv_div]

/-- Inverting the actual nonzero limit, rather than assuming convergence
of reciprocal factors or applying the topological-group inversion law at 0. -/
theorem ellipticReciprocal_hasProd {s : ℂ} (hs : (3 : ℝ)/2 < s.re) :
    HasProd (fun p : RationalPrime => ellipticEulerTerm p s)
      ((∏' p : RationalPrime, ellipticComplexLocalDenominator p s)⁻¹) := by
  have h := (jZeroOriginalEulerDenominators_multipliable hs).hasProd
  have hn := jZeroOriginalEulerDenominatorProduct_ne_zero hs
  unfold HasProd at h ⊢
  simpa only [ellipticEulerTerm, Finset.prod_inv_distrib] using h.inv₀ hn

theorem heckeReciprocal_hasProd {s : ℂ} (hs : (3 : ℝ)/2 < s.re) :
    HasProd (fun p : RationalPrime => heckeEulerTerm p s)
      ((∏' p : RationalPrime, ellipticComplexLocalDenominator p s)⁻¹) := by
  simpa only [elliptic_hecke_EulerTerm_agreement] using ellipticReciprocal_hasProd hs

/-- Unconditional on the original convergence half-plane: both products
converge to the same nonzero complex number. -/
theorem originalEulerTerminal {s : ℂ} (hs : (3 : ℝ)/2 < s.re) :
    Multipliable (fun p : RationalPrime => ellipticEulerTerm p s) ∧
    Multipliable (fun p : RationalPrime => heckeEulerTerm p s) ∧
    (∏' p : RationalPrime, ellipticEulerTerm p s) =
      (∏' p : RationalPrime, heckeEulerTerm p s) ∧
    (∏' p : RationalPrime, ellipticEulerTerm p s) ≠ 0 := by
  have he := ellipticReciprocal_hasProd hs
  have hh := heckeReciprocal_hasProd hs
  refine ⟨he.multipliable, hh.multipliable, he.tprod_eq.trans hh.tprod_eq.symm, ?_⟩
  rw [he.tprod_eq]
  exact inv_ne_zero (jZeroOriginalEulerDenominatorProduct_ne_zero hs)

#print axioms idealCharacter_ne_zero
#print axioms fractionalValue_eq_iff_crossProduct
#print axioms fractionalValue_mul
#print axioms character_principal_ray_one
#print axioms ellipticReciprocal_hasProd
#print axioms originalEulerTerminal

end Integration.EisensteinJZeroOriginalHeckeTerminalExact
