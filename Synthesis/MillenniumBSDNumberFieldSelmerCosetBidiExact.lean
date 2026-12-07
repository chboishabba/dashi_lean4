import Synthesis.MillenniumBSDNumberFieldSelmerShaOriginalWeldExact
import Synthesis.MillenniumBSDGeneralKummerCosetExact

/-!
Source-native rational doubles, number-field two-Selmer inclusion,
and original Sha kernel have the SAME K-curve and actual completions.
No generic substitute field, square-class quotient or extra half data.
-/
namespace BSDCohomology
open WeierstrassCurve
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- Original rational double-coset BIDI at the selected original
number-field Selmer source. This uses actual rational, not geometric,
halves on the right. -/
theorem numberFieldKummerSelmer_sameCoset
    (P R : BasePoint W) :
    numberFieldKummerToSelmer W P =
      numberFieldKummerToSelmer W R ↔
      ∃ S : BasePoint W, (2 : ℕ) • S = P - R := by
  constructor
  · intro h
    apply (general_rationalKummer_sameCoset W P R).mp
    exact congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    exact (general_rationalKummer_sameCoset W P R).mpr h

/-- Image of original rational point group equals kernel of the
original number-field Selmer-to-point-Sha map. The quotient is
already provided by numberFieldSelmerQuotientEquivShaTwo. -/
theorem numberFieldSelmerSha_zero_iff_globalKummer
    (z : numberFieldSelmerTwo W) :
    selmerToShaTwo W
      (general_geometric_doubling_onto W)
      (fun v => general_geometric_doubling_onto (localCurve W v)) z = 0 ↔
      ∃ P : BasePoint W, numberFieldKummerToSelmer W P = z := by
  change z ∈
    (selmerToShaTwo W
      (general_geometric_doubling_onto W)
      (fun v => general_geometric_doubling_onto (localCurve W v))).ker ↔ _
  rw [numberField_selmerToSha_kernel W]
  change (∃ P : BasePoint W, numberFieldKummerToSelmer W P = z) ↔ _
  rfl

/-- The entire fibre over a point-Sha class is a translate of the
original global Kummer image. This is the reverse solution on the
actual all-place Selmer object, not a cardinality or rank argument. -/
theorem numberFieldSelmerSha_sameFibre
    (x y : numberFieldSelmerTwo W) :
    selmerToShaTwo W
      (general_geometric_doubling_onto W)
      (fun v => general_geometric_doubling_onto (localCurve W v)) x =
    selmerToShaTwo W
      (general_geometric_doubling_onto W)
      (fun v => general_geometric_doubling_onto (localCurve W v)) y ↔
      ∃ P : BasePoint W, numberFieldKummerToSelmer W P = x - y := by
  rw [← numberFieldSelmerSha_zero_iff_globalKummer W (x - y), map_sub,
    sub_eq_zero]

/-- An arbitrary Selmer class can be repaired to another class over
the same point-Sha value using an actual rational point. -/
theorem numberFieldSelmerSha_sameFibre_translate
    (x y : numberFieldSelmerTwo W) :
    selmerToShaTwo W
      (general_geometric_doubling_onto W)
      (fun v => general_geometric_doubling_onto (localCurve W v)) x =
    selmerToShaTwo W
      (general_geometric_doubling_onto W)
      (fun v => general_geometric_doubling_onto (localCurve W v)) y ↔
      ∃ P : BasePoint W, x = numberFieldKummerToSelmer W P + y := by
  rw [numberFieldSelmerSha_sameFibre]
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨P,?_⟩
    rw [hP,sub_add_cancel]
  · rintro ⟨P,hP⟩
    refine ⟨P,?_⟩
    rw [hP,add_sub_cancel_right]

/-- Pay the leftmost kernel on the actual number-field Selmer carrier,
not merely on torsion-valued H1. -/
theorem numberFieldKummerToSelmer_ker :
    (numberFieldKummerToSelmer W).ker = rationalDoubles W := by
  ext P
  change numberFieldKummerToSelmer W P = 0 ↔
    ∃ R : BasePoint W, (2 : ℕ) • R = P
  constructor
  · intro h
    apply (general_rationalKummer_zero_iff_double W P).mp
    exact congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    exact (general_rationalKummer_zero_iff_double W P).mpr h

/-- The genuine left arrow of the Selmer exact sequence. -/
def numberFieldKummerQuotientToSelmer :
    (BasePoint W ⧸ rationalDoubles W) →+ numberFieldSelmerTwo W :=
  QuotientAddGroup.lift (rationalDoubles W) (numberFieldKummerToSelmer W)
    (by rw [numberFieldKummerToSelmer_ker])

theorem numberFieldKummerQuotientToSelmer_injective :
    Function.Injective (numberFieldKummerQuotientToSelmer W) := by
  intro a b
  refine Quotient.inductionOn₂' a b ?_
  intro P R h
  change numberFieldKummerToSelmer W P = numberFieldKummerToSelmer W R at h
  apply Quotient.sound'
  rw [QuotientAddGroup.leftRel_apply, ← numberFieldKummerToSelmer_ker W]
  change numberFieldKummerToSelmer W (-P + R) = 0
  rw [map_add, map_neg, h, neg_add_cancel]

theorem numberFieldKummerQuotientToSelmer_range :
    (numberFieldKummerQuotientToSelmer W).range =
      (numberFieldKummerToSelmer W).range := by
  ext z
  change (∃ q, numberFieldKummerQuotientToSelmer W q = z) ↔
    ∃ P, numberFieldKummerToSelmer W P = z
  constructor
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn' with
    | _ P =>
      exact ⟨P,hq⟩
  · rintro ⟨P,hP⟩
    exact ⟨QuotientAddGroup.mk P,hP⟩

/-- Full short exact sequence, stated on the actual rational quotient,
actual Selmer and actual point-coefficient Sha[2]. No finiteness or
analytic rank assumption is used. -/
theorem numberFieldSelmerShortExact :
    Function.Injective (numberFieldKummerQuotientToSelmer W) ∧
    (selmerToShaTwo W
      (general_geometric_doubling_onto W)
      (fun v => general_geometric_doubling_onto (localCurve W v))).ker =
        (numberFieldKummerQuotientToSelmer W).range ∧
    Function.Surjective (selmerToShaTwo W
      (general_geometric_doubling_onto W)
      (fun v => general_geometric_doubling_onto (localCurve W v))) := by
  refine ⟨numberFieldKummerQuotientToSelmer_injective W,?_,
    numberField_selmerToSha_surjective W⟩
  rw [numberFieldKummerQuotientToSelmer_range, numberField_selmerToSha_kernel]

end
end BSDCohomology
