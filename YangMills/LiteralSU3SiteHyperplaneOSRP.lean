import YangMills.FourDimensionalCompactGroupLinks
import YangMills.FourDimensionalCompactGroupHaar
import YangMills.FourDimensionalNativeHaarProductWeld
import YangMills.LiteralSU3CrossingFrobeniusRP
import YangMills.LiteralSU3WilsonCrossingBridge
import YangMills.LiteralSU3WilsonOSRP

/-!
# Literal SU(3) Site-Hyperplane Osterwalder–Seiler Reflection Positivity

## Source Attribution
- **External sources (physics / lattice gauge theory):**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (site-hyperplane time reflection `t ↦ -t` on spatial links, `t ↦ -t - 1`
    with inversion on temporal links, zero crossing plaquettes, and finite-lattice
    Gibbs reflection positivity).
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (lattice Wilson plaquette action).
- **DASHI prior art reused / modeled on:**
  - `YangMills.NativeSU2WilsonTimeReflection` and
    `YangMills.NativeSU2WilsonReflectionPositivity` in `dashi_lean4`
    (site-hyperplane coordinate partition, plaquette partition, and 3-sector
    product-Haar Fubini reflection positivity for `SU(2)`).
  - `YangMills.FourDimensionalCompactGroupLinks`,
    `YangMills.FourDimensionalCompactGroupHaar`,
    `YangMills.FourDimensionalNativeHaarProductWeld`,
    `YangMills.LiteralSU3CrossingFrobeniusRP`,
    `YangMills.LiteralSU3WilsonCrossingBridge`, and
    `YangMills.LiteralSU3WilsonOSRP`.
- **Attribution boundary:**
  - The site-hyperplane reflection positivity principle is due to
    Osterwalder–Seiler (1978) for Wilson's (1974) lattice action.
  - This file is a DASHI formalization on the literal `SU(3)` carrier
    `SU3Matrix := Matrix.specialUnitaryGroup (Fin 3) ℂ` and the literal
    finite-torus Wilson Gibbs probability measure `su3FiniteWilsonProbability (2 * M) β hβ`,
    proving exact action factorization (with zero crossing plaquettes), 3-sector
    product-Haar Fubini decomposition, and finite-lattice Gibbs OS reflection positivity.
-/

namespace RequestProject.YangMills

open MeasureTheory

section SiteTimeReflection

/-- Site-hyperplane time reflection on 4D torus sites `ZMod L`:
flips the Euclidean time coordinate `x 0 ↦ -x 0` and leaves spatial
coordinates `μ ≠ 0` unchanged. -/
def su3SiteTimeReflectSite (L : ℕ) (x : FourDimensionalTorusSite L) :
    FourDimensionalTorusSite L :=
  Function.update x 0 (-x 0)

theorem su3SiteTimeReflectSite_involutive (L : ℕ) :
    Function.Involutive (su3SiteTimeReflectSite L) := by
  intro x
  ext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp [su3SiteTimeReflectSite]
  · simp [su3SiteTimeReflectSite, hμ]

/-- Site-hyperplane time reflection on 4D `SU(3)` link fields:
- spatial links (`μ ≠ 0`): `links (t ↦ -t) μ`
- temporal links (`μ = 0`): `(links (t ↦ -t - 1) 0)⁻¹` -/
def su3SiteTimeReflectLinks (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L) :
    FourDimensionalGroupLinks SU3Matrix L :=
  fun x μ =>
    if μ = 0 then
      (links (Function.update x 0 (-x 0 - 1)) 0)⁻¹
    else
      links (su3SiteTimeReflectSite L x) μ

theorem su3SiteTimeReflectLinks_involutive (L : ℕ) :
    Function.Involutive (su3SiteTimeReflectLinks L) := by
  intro links
  ext x μ
  by_cases hμ : μ = 0
  · subst hμ
    have hsite :
        Function.update (Function.update x 0 (-x 0 - 1)) 0
          (-(Function.update x 0 (-x 0 - 1) 0) - 1) = x := by
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ
        simp only [Function.update_self]
        ring
      · simp [hρ]
    simp only [su3SiteTimeReflectLinks, ↓reduceIte, hsite, inv_inv]
  · simp only [su3SiteTimeReflectLinks, hμ, ↓reduceIte,
      su3SiteTimeReflectSite_involutive L x]

/-- Temporal plaquette cost invariance under `su3SiteTimeReflectLinks`. -/
theorem su3_plaquette_cost_timeReflect_temporal
    (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) {ν : Fin 4} (hν : ν ≠ 0) :
    su3ClassCost (fourDimensionalPlaquette (su3SiteTimeReflectLinks L links) x 0 ν) =
      su3ClassCost
        (fourDimensionalPlaquette links (Function.update x 0 (-x 0 - 1)) 0 ν) := by
  let x' : FourDimensionalTorusSite L := Function.update x 0 (-x 0 - 1)
  let g : SU3Matrix := links x' 0
  have h1 : su3SiteTimeReflectLinks L links x 0 = g⁻¹ := by
    simp [su3SiteTimeReflectLinks, x', g]
  have h2 :
      su3SiteTimeReflectLinks L links (fourDimensionalShift x 0) ν =
        links x' ν := by
    have hsite : su3SiteTimeReflectSite L (fourDimensionalShift x 0) = x' := by
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ
        simp [su3SiteTimeReflectSite, fourDimensionalShift, x']
        ring
      · simp [su3SiteTimeReflectSite, fourDimensionalShift, x', hρ]
    simp only [su3SiteTimeReflectLinks, hν, ↓reduceIte, hsite]
  have h3 :
      (su3SiteTimeReflectLinks L links (fourDimensionalShift x ν) 0)⁻¹ =
        links (fourDimensionalShift x' ν) 0 := by
    have hsite :
        Function.update (fourDimensionalShift x ν) 0
            (-(fourDimensionalShift x ν 0) - 1) =
          fourDimensionalShift x' ν := by
      ext ρ
      by_cases hρ0 : ρ = 0
      · subst hρ0
        simp [fourDimensionalShift, x', hν.symm]
      · by_cases hρν : ρ = ν
        · subst hρν
          simp [fourDimensionalShift, x', hν]
        · simp [fourDimensionalShift, x', hρ0, hρν]
    simp only [su3SiteTimeReflectLinks, ↓reduceIte, hsite, inv_inv]
  have h4 :
      (su3SiteTimeReflectLinks L links x ν)⁻¹ =
        (links (fourDimensionalShift x' 0) ν)⁻¹ := by
    have hsite : su3SiteTimeReflectSite L x = fourDimensionalShift x' 0 := by
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ
        simp [su3SiteTimeReflectSite, fourDimensionalShift, x']
      · simp [su3SiteTimeReflectSite, fourDimensionalShift, x', hρ]
    simp only [su3SiteTimeReflectLinks, hν, ↓reduceIte, hsite]
  have hplaq :
      fourDimensionalPlaquette (su3SiteTimeReflectLinks L links) x 0 ν =
        g⁻¹ * (fourDimensionalPlaquette links x' 0 ν)⁻¹ * g := by
    unfold fourDimensionalPlaquette
    rw [h1, h2, h3, h4]
    change g⁻¹ * links x' ν * links (fourDimensionalShift x' ν) 0 *
        (links (fourDimensionalShift x' 0) ν)⁻¹ =
      g⁻¹ *
        (links x' 0 * links (fourDimensionalShift x' 0) ν *
          (links (fourDimensionalShift x' ν) 0)⁻¹ * (links x' ν)⁻¹)⁻¹ * g
    have hg : g = links x' 0 := rfl
    rw [← hg]
    group
  rw [hplaq]
  have hconj := su3_class_cost_conj_invariant g⁻¹ (fourDimensionalPlaquette links x' 0 ν)⁻¹
  rw [inv_inv] at hconj
  rw [hconj, su3_class_cost_inv]

/-- Spatial plaquette cost invariance under `su3SiteTimeReflectLinks`. -/
theorem su3_plaquette_cost_timeReflect_spatial
    (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    su3ClassCost (fourDimensionalPlaquette (su3SiteTimeReflectLinks L links) x μ ν) =
      su3ClassCost
        (fourDimensionalPlaquette links (su3SiteTimeReflectSite L x) μ ν) := by
  have h1 : su3SiteTimeReflectLinks L links x μ =
      links (su3SiteTimeReflectSite L x) μ := by
    simp [su3SiteTimeReflectLinks, hμ]
  have h2 :
      su3SiteTimeReflectLinks L links (fourDimensionalShift x μ) ν =
        links (fourDimensionalShift (su3SiteTimeReflectSite L x) μ) ν := by
    have hsite :
        su3SiteTimeReflectSite L (fourDimensionalShift x μ) =
          fourDimensionalShift (su3SiteTimeReflectSite L x) μ := by
      ext ρ
      by_cases hρ0 : ρ = 0
      · subst hρ0
        simp [su3SiteTimeReflectSite, fourDimensionalShift, hμ.symm]
      · by_cases hρμ : ρ = μ
        · subst hρμ
          simp [su3SiteTimeReflectSite, fourDimensionalShift, hμ]
        · simp [su3SiteTimeReflectSite, fourDimensionalShift, hρ0, hρμ]
    simp [su3SiteTimeReflectLinks, hν, hsite]
  have h3 :
      su3SiteTimeReflectLinks L links (fourDimensionalShift x ν) μ =
        links (fourDimensionalShift (su3SiteTimeReflectSite L x) ν) μ := by
    have hsite :
        su3SiteTimeReflectSite L (fourDimensionalShift x ν) =
          fourDimensionalShift (su3SiteTimeReflectSite L x) ν := by
      ext ρ
      by_cases hρ0 : ρ = 0
      · subst hρ0
        simp [su3SiteTimeReflectSite, fourDimensionalShift, hν.symm]
      · by_cases hρν : ρ = ν
        · subst hρν
          simp [su3SiteTimeReflectSite, fourDimensionalShift, hν]
        · simp [su3SiteTimeReflectSite, fourDimensionalShift, hρ0, hρν]
    simp [su3SiteTimeReflectLinks, hμ, hsite]
  have h4 : su3SiteTimeReflectLinks L links x ν =
      links (su3SiteTimeReflectSite L x) ν := by
    simp [su3SiteTimeReflectLinks, hν]
  have hplaq :
      fourDimensionalPlaquette (su3SiteTimeReflectLinks L links) x μ ν =
        fourDimensionalPlaquette links (su3SiteTimeReflectSite L x) μ ν := by
    unfold fourDimensionalPlaquette
    rw [h1, h2, h3, h4]
  rw [hplaq]

/-- Plaquette index reflection bijection on `FourDimensionalTorusSite L × Fin 4 × Fin 4`. -/
def su3SiteTimeReflectPlaquetteEquiv (L : ℕ) :
    (FourDimensionalTorusSite L × Fin 4 × Fin 4) ≃
      (FourDimensionalTorusSite L × Fin 4 × Fin 4) where
  toFun p :=
    if p.2.1 = 0 then
      (Function.update p.1 0 (-p.1 0 - 1), 0, p.2.2)
    else
      (su3SiteTimeReflectSite L p.1, p.2.1, p.2.2)
  invFun p :=
    if p.2.1 = 0 then
      (Function.update p.1 0 (-p.1 0 - 1), 0, p.2.2)
    else
      (su3SiteTimeReflectSite L p.1, p.2.1, p.2.2)
  left_inv p := by
    by_cases hμ : p.2.1 = 0
    · simp only [hμ, ↓reduceIte]
      refine Prod.ext ?_ (Prod.ext hμ.symm rfl)
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ; simp only [Function.update_self]; ring
      · simp [hρ]
    · simp [hμ, su3SiteTimeReflectSite_involutive L p.1]
  right_inv p := by
    by_cases hμ : p.2.1 = 0
    · simp only [hμ, ↓reduceIte]
      refine Prod.ext ?_ (Prod.ext hμ.symm rfl)
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ; simp only [Function.update_self]; ring
      · simp [hρ]
    · simp [hμ, su3SiteTimeReflectSite_involutive L p.1]

end SiteTimeReflection

section CoordinateAndPlaquettePartition

variable (M : ℕ) [NeZero M]

/-- Boundary link coordinates: spatial links (`μ ≠ 0`) lying on the
`t = 0` or `t = M` reflection hyperplanes. -/
def isSU3BdryCoord (p : FourDimensionalTorusSite (2 * M) × Fin 4) : Prop :=
  p.2 ≠ 0 ∧ (p.1 0 = 0 ∨ p.1 0 = (M : ZMod (2 * M)))

/-- Positive interior link coordinates: temporal links with `0 ≤ t < M`,
or spatial links with `0 < t < M`. -/
def isSU3PosIntCoord (p : FourDimensionalTorusSite (2 * M) × Fin 4) : Prop :=
  (p.2 = 0 ∧ (p.1 0).val < M) ∨
  (p.2 ≠ 0 ∧ 0 < (p.1 0).val ∧ (p.1 0).val < M)

/-- Negative interior link coordinates: temporal links with `M ≤ t < 2*M`,
or spatial links with `M < t < 2*M`. -/
def isSU3NegIntCoord (p : FourDimensionalTorusSite (2 * M) × Fin 4) : Prop :=
  (p.2 = 0 ∧ M ≤ (p.1 0).val) ∨
  (p.2 ≠ 0 ∧ M < (p.1 0).val)

/-- Positive-half plus boundary link coordinates (support of OS-RP observables). -/
def isSU3PosOrBdryCoord (p : FourDimensionalTorusSite (2 * M) × Fin 4) : Prop :=
  isSU3PosIntCoord M p ∨ isSU3BdryCoord M p

private lemma zmod_eq_zero_iff (a : ZMod (2 * M)) : a = 0 ↔ a.val = 0 := by
  constructor
  · intro h; rw [h]; exact ZMod.val_zero
  · intro h; exact ZMod.val_injective (2 * M) (h.trans ZMod.val_zero.symm)

private lemma zmod_eq_M_iff (a : ZMod (2 * M)) : a = (M : ZMod (2 * M)) ↔ a.val = M := by
  have hM : M < 2 * M := by have := NeZero.pos M; omega
  constructor
  · intro h; rw [h]; exact ZMod.val_natCast_of_lt hM
  · intro h; exact ZMod.val_injective (2 * M) (h.trans (ZMod.val_natCast_of_lt hM).symm)

private lemma zmod_add_one_val_of_lt {a : ZMod (2 * M)} (ha : a.val < M) :
    (a + 1).val = a.val + 1 := by
  have hM : M < 2 * M := by have := NeZero.pos M; omega
  have hlt : a.val + 1 < 2 * M := by omega
  have hcast : ((a.val + 1 : ℕ) : ZMod (2 * M)) = a + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma zmod_neg_sub_one_val (a : ZMod (2 * M)) :
    (-a - 1).val = 2 * M - 1 - a.val := by
  have ha := ZMod.val_lt a
  have hlt : 2 * M - 1 - a.val < 2 * M := by omega
  have heq : (-a - 1) = ((2 * M - 1 - a.val : ℕ) : ZMod (2 * M)) := by
    apply eq_of_sub_eq_zero
    have hsum : ((2 * M - 1 - a.val : ℕ) : ZMod (2 * M)) + a + 1 = 0 := by
      have hnat : (2 * M - 1 - a.val) + a.val + 1 = 2 * M := by omega
      have ha_cast : (a.val : ZMod (2 * M)) = a := ZMod.natCast_zmod_val a
      calc ((2 * M - 1 - a.val : ℕ) : ZMod (2 * M)) + a + 1
          = ((2 * M - 1 - a.val : ℕ) : ZMod (2 * M)) + (a.val : ZMod (2 * M)) + 1 := by rw [ha_cast]
        _ = (((2 * M - 1 - a.val) + a.val + 1 : ℕ) : ZMod (2 * M)) := by push_cast; ring
        _ = ((2 * M : ℕ) : ZMod (2 * M)) := by rw [hnat]
        _ = 0 := ZMod.natCast_self (2 * M)
    linear_combination -hsum
  rw [heq, ZMod.val_natCast_of_lt hlt]

private lemma zmod_neg_val (a : ZMod (2 * M)) :
    (-a).val = if a.val = 0 then 0 else 2 * M - a.val := by
  have ha := ZMod.val_lt a
  split_ifs with ha0
  · have h0 : a = 0 := (zmod_eq_zero_iff M a).mpr ha0
    rw [h0, neg_zero, ZMod.val_zero]
  · have hle : 2 * M - a.val < 2 * M := by omega
    have heq : -a = ((2 * M - a.val : ℕ) : ZMod (2 * M)) := by
      apply eq_of_sub_eq_zero
      have hsum : ((2 * M - a.val : ℕ) : ZMod (2 * M)) + a = 0 := by
        have ha_cast : (a.val : ZMod (2 * M)) = a := ZMod.natCast_zmod_val a
        have hnat : (2 * M - a.val) + a.val = 2 * M := by omega
        calc ((2 * M - a.val : ℕ) : ZMod (2 * M)) + a
            = ((2 * M - a.val : ℕ) : ZMod (2 * M)) + (a.val : ZMod (2 * M)) := by rw [ha_cast]
          _ = (((2 * M - a.val) + a.val : ℕ) : ZMod (2 * M)) := by push_cast; ring
          _ = ((2 * M : ℕ) : ZMod (2 * M)) := by rw [hnat]
          _ = 0 := ZMod.natCast_self (2 * M)
      linear_combination -hsum
    rw [heq, ZMod.val_natCast_of_lt hle]

theorem su3_coord_partition (p : FourDimensionalTorusSite (2 * M) × Fin 4) :
    (isSU3BdryCoord M p ∨ isSU3PosIntCoord M p ∨ isSU3NegIntCoord M p) ∧
    ¬(isSU3BdryCoord M p ∧ isSU3PosIntCoord M p) ∧
    ¬(isSU3BdryCoord M p ∧ isSU3NegIntCoord M p) ∧
    ¬(isSU3PosIntCoord M p ∧ isSU3NegIntCoord M p) := by
  have hval := ZMod.val_lt (p.1 0)
  have h0 : p.1 0 = 0 ↔ (p.1 0).val = 0 := zmod_eq_zero_iff M (p.1 0)
  have hM : p.1 0 = (M : ZMod (2 * M)) ↔ (p.1 0).val = M := zmod_eq_M_iff M (p.1 0)
  unfold isSU3BdryCoord isSU3PosIntCoord isSU3NegIntCoord
  by_cases hμ : p.2 = 0
  · simp [hμ]
    omega
  · simp [hμ]
    rw [h0, hM]
    omega

omit [NeZero M] in
theorem su3_bdryCoord_fixed (links : FourDimensionalGroupLinks SU3Matrix (2 * M))
    {q : FourDimensionalTorusSite (2 * M) × Fin 4} (hq : isSU3BdryCoord M q) :
    su3SiteTimeReflectLinks (2 * M) links q.1 q.2 = links q.1 q.2 := by
  rcases hq with ⟨hμ, h0 | hM⟩
  · have hsite : su3SiteTimeReflectSite (2 * M) q.1 = q.1 := by
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ; simp [su3SiteTimeReflectSite, h0]
      · simp [su3SiteTimeReflectSite, hρ]
    simp [su3SiteTimeReflectLinks, hμ, hsite]
  · have hnegM : -(M : ZMod (2 * M)) = (M : ZMod (2 * M)) := by
      apply eq_of_sub_eq_zero
      have h2 : (- (M : ZMod (2 * M))) - (M : ZMod (2 * M)) = -((2 * M : ℕ) : ZMod (2 * M)) := by
        push_cast; ring
      rw [h2, ZMod.natCast_self, neg_zero]
    have hsite : su3SiteTimeReflectSite (2 * M) q.1 = q.1 := by
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ; simp [su3SiteTimeReflectSite, hM, hnegM]
      · simp [su3SiteTimeReflectSite, hρ]
    simp [su3SiteTimeReflectLinks, hμ, hsite]

/-- Boundary plaquettes: spatial-spatial plaquettes (`μ ≠ 0`) lying on `t = 0` or `t = M`. -/
def isSU3BdryPlaquette (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) : Prop :=
  p.2.1 ≠ 0 ∧ (p.1 0 = 0 ∨ p.1 0 = (M : ZMod (2 * M)))

/-- Positive-half plaquettes (all links lie in `isSU3PosOrBdryCoord`). -/
def isSU3PosPlaquette (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) : Prop :=
  (p.2.1 = 0 ∧ (p.1 0).val < M) ∨
  (p.2.1 ≠ 0 ∧ 0 < (p.1 0).val ∧ (p.1 0).val < M)

/-- Negative-half plaquettes (image of `isSU3PosPlaquette` under time reflection). -/
def isSU3NegPlaquette (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) : Prop :=
  (p.2.1 = 0 ∧ M ≤ (p.1 0).val) ∨
  (p.2.1 ≠ 0 ∧ M < (p.1 0).val)

theorem su3_plaquette_pos_depends_on_posOrBdry
    {links₁ links₂ : FourDimensionalGroupLinks SU3Matrix (2 * M)}
    (hEq : ∀ q, isSU3PosOrBdryCoord M q → links₁ q.1 q.2 = links₂ q.1 q.2)
    {p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4}
    (hlt : p.2.1 < p.2.2) (hp : isSU3PosPlaquette M p) :
    fourDimensionalPlaquette links₁ p.1 p.2.1 p.2.2 =
      fourDimensionalPlaquette links₂ p.1 p.2.1 p.2.2 := by
  unfold fourDimensionalPlaquette fourDimensionalShift
  have hν0 : p.2.2 ≠ 0 := by
    intro hz
    rw [hz] at hlt
    exact (Fin.not_lt_zero _ hlt).elim
  rcases hp with ⟨hμ0, hx⟩ | ⟨hμ0, hx0, hxM⟩
  · rw [hμ0]
    have h1 : links₁ p.1 0 = links₂ p.1 0 :=
      hEq (p.1, 0) (Or.inl (Or.inl ⟨rfl, hx⟩))
    have h2 : links₁ (Function.update p.1 0 (p.1 0 + 1)) p.2.2 =
        links₂ (Function.update p.1 0 (p.1 0 + 1)) p.2.2 := by
      refine hEq (Function.update p.1 0 (p.1 0 + 1), p.2.2) ?_
      have hval : (Function.update p.1 0 (p.1 0 + 1) 0).val = (p.1 0).val + 1 := by
        simp [zmod_add_one_val_of_lt M hx]
      by_cases htop : (p.1 0).val + 1 = M
      · refine Or.inr ⟨hν0, Or.inr ?_⟩
        exact (zmod_eq_M_iff M _).mpr (by dsimp only; omega)
      · refine Or.inl (Or.inr ⟨hν0, by dsimp only; omega, by dsimp only; omega⟩)
    have h3 : links₁ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) 0 =
        links₂ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) 0 := by
      refine hEq (Function.update p.1 p.2.2 (p.1 p.2.2 + 1), 0) ?_
      refine Or.inl (Or.inl ⟨rfl, ?_⟩)
      simpa [hν0.symm] using hx
    have h4 : links₁ p.1 p.2.2 = links₂ p.1 p.2.2 := by
      refine hEq (p.1, p.2.2) ?_
      by_cases hx0 : (p.1 0).val = 0
      · exact Or.inr ⟨hν0, Or.inl ((zmod_eq_zero_iff M _).mpr hx0)⟩
      · exact Or.inl (Or.inr ⟨hν0, by dsimp only; omega, hx⟩)
    rw [h1, h2, h3, h4]
  · have h1 : links₁ p.1 p.2.1 = links₂ p.1 p.2.1 :=
      hEq (p.1, p.2.1) (Or.inl (Or.inr ⟨hμ0, hx0, hxM⟩))
    have h2 : links₁ (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2 =
        links₂ (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2 := by
      refine hEq (Function.update p.1 p.2.1 (p.1 p.2.1 + 1), p.2.2) ?_
      have hupd : Function.update p.1 p.2.1 (p.1 p.2.1 + 1) 0 = p.1 0 :=
        Function.update_of_ne hμ0.symm _ _
      exact Or.inl (Or.inr ⟨hν0, by dsimp only; rw [hupd]; exact hx0,
        by dsimp only; rw [hupd]; exact hxM⟩)
    have h3 : links₁ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1 =
        links₂ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1 := by
      refine hEq (Function.update p.1 p.2.2 (p.1 p.2.2 + 1), p.2.1) ?_
      have hupd : Function.update p.1 p.2.2 (p.1 p.2.2 + 1) 0 = p.1 0 :=
        Function.update_of_ne hν0.symm _ _
      exact Or.inl (Or.inr ⟨hμ0, by dsimp only; rw [hupd]; exact hx0,
        by dsimp only; rw [hupd]; exact hxM⟩)
    have h4 : links₁ p.1 p.2.2 = links₂ p.1 p.2.2 :=
      hEq (p.1, p.2.2) (Or.inl (Or.inr ⟨hν0, hx0, hxM⟩))
    rw [h1, h2, h3, h4]

omit [NeZero M] in
theorem su3_plaquette_bdry_depends_on_bdry
    {links₁ links₂ : FourDimensionalGroupLinks SU3Matrix (2 * M)}
    (hEq : ∀ q, isSU3BdryCoord M q → links₁ q.1 q.2 = links₂ q.1 q.2)
    {p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4}
    (hlt : p.2.1 < p.2.2) (hp : isSU3BdryPlaquette M p) :
    fourDimensionalPlaquette links₁ p.1 p.2.1 p.2.2 =
      fourDimensionalPlaquette links₂ p.1 p.2.1 p.2.2 := by
  unfold fourDimensionalPlaquette fourDimensionalShift
  have hν0 : p.2.2 ≠ 0 := by
    intro hz; rw [hz] at hlt; exact (Fin.not_lt_zero _ hlt).elim
  rcases hp with ⟨hμ0, hx⟩
  have h1 : links₁ p.1 p.2.1 = links₂ p.1 p.2.1 :=
    hEq (p.1, p.2.1) ⟨hμ0, hx⟩
  have h2 : links₁ (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2 =
      links₂ (Function.update p.1 p.2.1 (p.1 p.2.1 + 1)) p.2.2 := by
    refine hEq (Function.update p.1 p.2.1 (p.1 p.2.1 + 1), p.2.2) ⟨hν0, ?_⟩
    simpa [hμ0.symm] using hx
  have h3 : links₁ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1 =
      links₂ (Function.update p.1 p.2.2 (p.1 p.2.2 + 1)) p.2.1 := by
    refine hEq (Function.update p.1 p.2.2 (p.1 p.2.2 + 1), p.2.1) ⟨hμ0, ?_⟩
    simpa [hν0.symm] using hx
  have h4 : links₁ p.1 p.2.2 = links₂ p.1 p.2.2 :=
    hEq (p.1, p.2.2) ⟨hν0, hx⟩
  rw [h1, h2, h3, h4]

theorem su3_plaquette_partition (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :
    (isSU3BdryPlaquette M p ∨ isSU3PosPlaquette M p ∨ isSU3NegPlaquette M p) ∧
    ¬(isSU3BdryPlaquette M p ∧ isSU3PosPlaquette M p) ∧
    ¬(isSU3BdryPlaquette M p ∧ isSU3NegPlaquette M p) ∧
    ¬(isSU3PosPlaquette M p ∧ isSU3NegPlaquette M p) := by
  have hval := ZMod.val_lt (p.1 0)
  have h0 : p.1 0 = 0 ↔ (p.1 0).val = 0 := zmod_eq_zero_iff M (p.1 0)
  have hM : p.1 0 = (M : ZMod (2 * M)) ↔ (p.1 0).val = M := zmod_eq_M_iff M (p.1 0)
  unfold isSU3BdryPlaquette isSU3PosPlaquette isSU3NegPlaquette
  by_cases hμ : p.2.1 = 0
  · simp [hμ]
    omega
  · simp [hμ]
    rw [h0, hM]
    omega

theorem su3_reflectPlaquetteEquiv_pos_iff_neg
    (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :
    isSU3PosPlaquette M (su3SiteTimeReflectPlaquetteEquiv (2 * M) p) ↔
      isSU3NegPlaquette M p := by
  have hval := ZMod.val_lt (p.1 0)
  by_cases hμ : p.2.1 = 0
  · dsimp [su3SiteTimeReflectPlaquetteEquiv, isSU3PosPlaquette, isSU3NegPlaquette]
    simp only [hμ, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and,
      Function.update_self, zmod_neg_sub_one_val]
    omega
  · dsimp [su3SiteTimeReflectPlaquetteEquiv, isSU3PosPlaquette, isSU3NegPlaquette,
      su3SiteTimeReflectSite]
    simp only [hμ, ↓reduceIte, false_and, false_or, not_false_eq_true, true_and,
      Function.update_self, zmod_neg_val]
    split_ifs with h0
    · omega
    · omega

section PlaquetteSets

open Classical

noncomputable def su3BdryPlaquetteSet :
    Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :=
  (fourDimensionalPlaquetteSet (2 * M)).filter (isSU3BdryPlaquette M)

noncomputable def su3PosPlaquetteSet :
    Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :=
  (fourDimensionalPlaquetteSet (2 * M)).filter (isSU3PosPlaquette M)

noncomputable def su3NegPlaquetteSet :
    Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :=
  (fourDimensionalPlaquetteSet (2 * M)).filter (isSU3NegPlaquette M)

noncomputable def su3SiteWeightBdry (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  Real.exp (- (β * ∑ p ∈ su3BdryPlaquetteSet M,
    su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)))

noncomputable def su3SiteWeightPos (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  Real.exp (- (β * ∑ p ∈ su3PosPlaquetteSet M,
    su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)))

theorem su3SiteWeightBdry_nonneg (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    0 ≤ su3SiteWeightBdry M β links :=
  (Real.exp_pos _).le

theorem su3SiteWeightBdry_depends_on_bdry (β : ℝ)
    {links₁ links₂ : FourDimensionalGroupLinks SU3Matrix (2 * M)}
    (hEq : ∀ q, isSU3BdryCoord M q → links₁ q.1 q.2 = links₂ q.1 q.2) :
    su3SiteWeightBdry M β links₁ = su3SiteWeightBdry M β links₂ := by
  unfold su3SiteWeightBdry
  have hsum :
      ∑ p ∈ su3BdryPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links₁ p.1 p.2.1 p.2.2) =
      ∑ p ∈ su3BdryPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links₂ p.1 p.2.1 p.2.2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem := Finset.mem_filter.mp hp
    have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hmem.1).2
    exact congrArg su3ClassCost (su3_plaquette_bdry_depends_on_bdry M hEq hlt hmem.2)
  rw [hsum]

theorem su3SiteWeightPos_depends_on_posOrBdry (β : ℝ)
    {links₁ links₂ : FourDimensionalGroupLinks SU3Matrix (2 * M)}
    (hEq : ∀ q, isSU3PosOrBdryCoord M q → links₁ q.1 q.2 = links₂ q.1 q.2) :
    su3SiteWeightPos M β links₁ = su3SiteWeightPos M β links₂ := by
  unfold su3SiteWeightPos
  have hsum :
      ∑ p ∈ su3PosPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links₁ p.1 p.2.1 p.2.2) =
      ∑ p ∈ su3PosPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links₂ p.1 p.2.1 p.2.2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem := Finset.mem_filter.mp hp
    have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hmem.1).2
    exact congrArg su3ClassCost (su3_plaquette_pos_depends_on_posOrBdry M hEq hlt hmem.2)
  rw [hsum]

/-- Exact negative/positive plaquette sum reflection identity:
the negative-half `su3ClassCost` sum on `links` equals the positive-half
`su3ClassCost` sum on `su3SiteTimeReflectLinks (2 * M) links`. -/
theorem su3_neg_plaquette_sum_eq_pos_reflected
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    ∑ p ∈ su3NegPlaquetteSet M,
      su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) =
    ∑ p ∈ su3PosPlaquetteSet M,
      su3ClassCost
        (fourDimensionalPlaquette (su3SiteTimeReflectLinks (2 * M) links) p.1 p.2.1 p.2.2) := by
  refine Finset.sum_equiv (su3SiteTimeReflectPlaquetteEquiv (2 * M)) ?_ ?_
  · intro p
    simp only [su3NegPlaquetteSet, su3PosPlaquetteSet, Finset.mem_filter,
      fourDimensionalPlaquetteSet, su3_reflectPlaquetteEquiv_pos_iff_neg]
    have hlt_eq : (su3SiteTimeReflectPlaquetteEquiv (2 * M) p).2.1 <
        (su3SiteTimeReflectPlaquetteEquiv (2 * M) p).2.2 ↔ p.2.1 < p.2.2 := by
      by_cases hμ0 : p.2.1 = 0 <;> simp [su3SiteTimeReflectPlaquetteEquiv, hμ0]
    rw [hlt_eq]
    constructor <;> rintro ⟨⟨_, hlt⟩, hp⟩ <;> exact ⟨⟨Finset.mem_univ _, hlt⟩, hp⟩
  · intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hmem.1).2
    have hν0 : p.2.2 ≠ 0 := by
      intro hz; rw [hz] at hlt; exact (Fin.not_lt_zero _ hlt).elim
    by_cases hμ0 : p.2.1 = 0
    · dsimp [su3SiteTimeReflectPlaquetteEquiv]
      simp only [hμ0, ↓reduceIte]
      have htr := su3_plaquette_cost_timeReflect_temporal (2 * M)
        (su3SiteTimeReflectLinks (2 * M) links) p.1 hν0
      rw [su3SiteTimeReflectLinks_involutive] at htr
      simpa [hμ0] using htr
    · dsimp [su3SiteTimeReflectPlaquetteEquiv]
      simp only [hμ0, ↓reduceIte]
      have htr := su3_plaquette_cost_timeReflect_spatial (2 * M)
        (su3SiteTimeReflectLinks (2 * M) links) p.1 hμ0 hν0
      rw [su3SiteTimeReflectLinks_involutive] at htr
      exact htr

/-- Exact Wilson exponential factorization under site-hyperplane reflection,
with zero crossing plaquettes:
`exp (-S_{2M,β}(U)) = W_bdry(U) * W_pos(U) * W_pos(Θ U)`. -/
theorem su3_wilson_weight_site_timeReflect_factorization
    (β : ℝ) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) =
      su3SiteWeightBdry M β links *
      su3SiteWeightPos M β links *
      su3SiteWeightPos M β (su3SiteTimeReflectLinks (2 * M) links) := by
  have hsum_all :
      ∑ p ∈ fourDimensionalPlaquetteSet (2 * M),
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) =
      (∑ p ∈ su3BdryPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) +
      (∑ p ∈ su3PosPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) +
      (∑ p ∈ su3NegPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) := by
    have h1 : su3BdryPlaquetteSet M ∪ (su3PosPlaquetteSet M ∪ su3NegPlaquetteSet M) =
        fourDimensionalPlaquetteSet (2 * M) := by
      ext p
      simp only [su3BdryPlaquetteSet, su3PosPlaquetteSet, su3NegPlaquetteSet,
        Finset.mem_union, Finset.mem_filter]
      have hpart := (su3_plaquette_partition M p).1
      tauto
    have hd1 : Disjoint (su3BdryPlaquetteSet M)
        (su3PosPlaquetteSet M ∪ su3NegPlaquetteSet M) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [su3BdryPlaquetteSet, su3PosPlaquetteSet, su3NegPlaquetteSet,
        Finset.mem_union, Finset.mem_filter] at hp1 hp2
      have hpart := su3_plaquette_partition M p
      rcases hp2 with ⟨_, hpos⟩ | ⟨_, hneg⟩
      · exact hpart.2.1 ⟨hp1.2, hpos⟩
      · exact hpart.2.2.1 ⟨hp1.2, hneg⟩
    have hd2 : Disjoint (su3PosPlaquetteSet M) (su3NegPlaquetteSet M) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [su3PosPlaquetteSet, su3NegPlaquetteSet, Finset.mem_filter] at hp1 hp2
      exact (su3_plaquette_partition M p).2.2.2 ⟨hp1.2, hp2.2⟩
    rw [← h1, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
  unfold fourDimensionalClassAction su3SiteWeightBdry su3SiteWeightPos
  rw [hsum_all, su3_neg_plaquette_sum_eq_pos_reflected M links]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end PlaquetteSets

end CoordinateAndPlaquettePartition

section ReflectionPositivity

variable (M : ℕ) [NeZero M]

open Classical

private theorem su3_haar_isInvInvariant :
    Measure.IsInvInvariant (Measure.haar : Measure SU3Matrix) := by
  let μ : Measure SU3Matrix := Measure.haar
  have hRight : ∀ g : SU3Matrix, μ.map (· * g) = μ := by
    intro g
    haveI hLeft : (μ.map (· * g)).IsMulLeftInvariant := by
      constructor
      intro a
      rw [Measure.map_map (continuous_mul_left a).measurable (continuous_mul_right g).measurable]
      have hcomp : (fun x : SU3Matrix => a * x) ∘ (fun x : SU3Matrix => x * g) =
          (fun x : SU3Matrix => x * g) ∘ (fun x : SU3Matrix => a * x) := by
        funext x
        exact (mul_assoc a x g).symm
      rw [hcomp, ← Measure.map_map (continuous_mul_right g).measurable (continuous_mul_left a).measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self a]
    haveI hOpenPos : (μ.map (· * g)).IsOpenPosMeasure := by
      constructor
      intro U hUo hUne
      rw [Measure.map_apply (continuous_mul_right g).measurable hUo.measurableSet]
      refine (hUo.preimage (continuous_mul_right g)).measure_ne_zero μ ?_
      rcases hUne with ⟨y, hy⟩
      refine ⟨y * g⁻¹, ?_⟩
      change (y * g⁻¹) * g ∈ U
      rw [inv_mul_cancel_right]
      exact hy
    haveI hFin : IsFiniteMeasure (μ.map (· * g)) := Measure.isFiniteMeasure_map _ _
    haveI hHaar : (μ.map (· * g)).IsHaarMeasure := ⟨⟩
    let C : NNReal := Measure.haarScalarFactor (μ.map (· * g)) μ
    have hC : μ.map (· * g) = C • μ :=
      Measure.isMulLeftInvariant_eq_smul_of_regular (μ.map (· * g)) μ
    have hC1 : C = 1 := by
      have huniv : (C : ENNReal) * μ Set.univ = 1 * μ Set.univ := by
        rw [one_mul, ← Measure.coe_nnreal_smul_apply C μ Set.univ, ← hC,
          Measure.map_apply (continuous_mul_right g).measurable MeasurableSet.univ,
          Set.preimage_univ]
      have hpos : μ Set.univ ≠ 0 :=
        (IsOpen.measure_pos μ isOpen_univ Set.univ_nonempty).ne'
      have hne : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
      exact ENNReal.coe_injective ((ENNReal.mul_left_inj hpos hne).1 huniv)
    rw [hC, hC1, one_smul]
  constructor
  haveI hInvLeft : μ.inv.IsMulLeftInvariant := by
    constructor
    intro a
    rw [Measure.inv_def, Measure.map_map (continuous_mul_left a).measurable continuous_inv.measurable]
    have hcomp : (fun x : SU3Matrix => a * x) ∘ Inv.inv =
        Inv.inv ∘ (fun x : SU3Matrix => x * a⁻¹) := by
      funext x
      change a * x⁻¹ = (x * a⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_right a⁻¹).measurable,
      hRight a⁻¹]
  haveI hInvOpenPos : μ.inv.IsOpenPosMeasure := by
    constructor
    intro U hUo hUne
    rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable hUo.measurableSet]
    refine (hUo.preimage continuous_inv).measure_ne_zero μ ?_
    rcases hUne with ⟨y, hy⟩
    refine ⟨y⁻¹, ?_⟩
    change (y⁻¹)⁻¹ ∈ U
    rw [inv_inv]
    exact hy
  haveI hInvFin : IsFiniteMeasure μ.inv := by
    rw [Measure.inv_def]
    exact Measure.isFiniteMeasure_map _ _
  haveI hInvHaar : μ.inv.IsHaarMeasure := ⟨⟩
  let C : NNReal := Measure.haarScalarFactor μ.inv μ
  have hC : μ.inv = C • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have hC1 : C = 1 := by
    have huniv : (C : ENNReal) * μ Set.univ = 1 * μ Set.univ := by
      rw [one_mul, ← Measure.coe_nnreal_smul_apply C μ Set.univ, ← hC, Measure.inv_def,
        Measure.map_apply continuous_inv.measurable MeasurableSet.univ, Set.preimage_univ]
    have hpos : μ Set.univ ≠ 0 :=
      (IsOpen.measure_pos μ isOpen_univ Set.univ_nonempty).ne'
    have hne : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    exact ENNReal.coe_injective ((ENNReal.mul_left_inj hpos hne).1 huniv)
  rw [hC, hC1, one_smul]

private theorem su3OneLinkHaar_inv_measurePreserving :
    MeasurePreserving (Inv.inv : SU3Matrix → SU3Matrix)
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix)
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix) := by
  haveI : (Measure.haar : Measure SU3Matrix).IsInvInvariant := su3_haar_isInvInvariant
  have hInvHaar : MeasurePreserving (Inv.inv : SU3Matrix → SU3Matrix)
      (Measure.haar : Measure SU3Matrix) (Measure.haar : Measure SU3Matrix) :=
    Measure.measurePreserving_inv (μ := (Measure.haar : Measure SU3Matrix))
  let fm : FiniteMeasure SU3Matrix := ⟨Measure.haar, by infer_instance⟩
  have hmass : fm.mass ≠ 0 := by
    intro hz
    have hpos : 0 < (Measure.haar : Measure SU3Matrix) Set.univ :=
      IsOpen.measure_pos _ isOpen_univ Set.univ_nonempty
    have h0 : (Measure.haar : Measure SU3Matrix) Set.univ = 0 := by
      dsimp [fm, FiniteMeasure.mass] at hz
      rcases (ENNReal.toNNReal_eq_zero_iff
          (x := (Measure.haar : Measure SU3Matrix) Set.univ)).mp hz with hzero | htop
      · exact hzero
      · exact absurd htop (measure_ne_top (Measure.haar : Measure SU3Matrix) Set.univ)
    exact hpos.ne' h0
  have hEq :
      ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
        Measure SU3Matrix) =
      (fm.mass)⁻¹ • (Measure.haar : Measure SU3Matrix) := by
    dsimp [compactGroupNativeHaar, FiniteMeasure.normalize]
    rw [dif_neg hmass]
    rfl
  rw [hEq]
  exact hInvHaar.smul_measure _

private def su3ReflectCoord (p : FourDimensionalTorusSite (2 * M) × Fin 4) :
    FourDimensionalTorusSite (2 * M) × Fin 4 :=
  if p.2 = 0 then (Function.update p.1 0 (-p.1 0 - 1), 0)
  else (su3SiteTimeReflectSite (2 * M) p.1, p.2)

omit [NeZero M] in
private theorem su3ReflectCoord_involutive :
    Function.Involutive (su3ReflectCoord M) := by
  intro ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [su3ReflectCoord, ↓reduceIte]
    ext ρ
    · by_cases hρ : ρ = 0
      · subst hρ; simp
      · simp [hρ]
    · rfl
  · simp [su3ReflectCoord, hμ, su3SiteTimeReflectSite_involutive (2 * M) x]

private theorem su3ReflectCoord_pos_iff_neg
    (p : FourDimensionalTorusSite (2 * M) × Fin 4) :
    isSU3PosIntCoord M (su3ReflectCoord M p) ↔ isSU3NegIntCoord M p := by
  have hval := ZMod.val_lt (p.1 0)
  by_cases hμ : p.2 = 0
  · simp only [su3ReflectCoord, hμ, ↓reduceIte, isSU3PosIntCoord, isSU3NegIntCoord,
      true_and, Function.update_self, zmod_neg_sub_one_val]
    omega
  · simp only [su3ReflectCoord, hμ, ↓reduceIte, isSU3PosIntCoord, isSU3NegIntCoord,
      false_and, false_or, ne_eq, not_false_eq_true, true_and,
      su3SiteTimeReflectSite, Function.update_self, zmod_neg_val]
    split_ifs with h0
    · omega
    · omega

private def su3PosNegEquiv :
    {p : FourDimensionalTorusSite (2 * M) × Fin 4 // isSU3PosIntCoord M p} ≃
      {p : FourDimensionalTorusSite (2 * M) × Fin 4 // isSU3NegIntCoord M p} where
  toFun p := ⟨su3ReflectCoord M p.1, by
    have h := (su3ReflectCoord_pos_iff_neg M (su3ReflectCoord M p.1)).mp
    rw [su3ReflectCoord_involutive M p.1] at h
    exact h p.2⟩
  invFun p := ⟨su3ReflectCoord M p.1, (su3ReflectCoord_pos_iff_neg M p.1).mpr p.2⟩
  left_inv p := Subtype.ext (su3ReflectCoord_involutive M p.1)
  right_inv p := Subtype.ext (su3ReflectCoord_involutive M p.1)

private theorem su3_integral_prod_mul_symm_aux
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : ℝ) (g : α → ℝ) (e : β ≃ᵐ α) (he : MeasurePreserving e ν μ)
    (hg_int : Integrable g μ) :
    (∫ p : α × β, c * (g p.1 * g (e p.2)) ∂(μ.prod ν)) =
      c * (∫ a : α, g a ∂μ) ^ 2 := by
  have hprod :
      (∫ p : α × β, g p.1 * g (e p.2) ∂(μ.prod ν)) =
        (∫ a : α, g a ∂μ) * (∫ b : β, g (e b) ∂ν) := by
    have hge_int : Integrable (fun b : β => g (e b)) ν :=
      (he.integrable_comp_emb e.measurableEmbedding).mpr hg_int
    exact integral_prod_mul g (fun b => g (e b))
  have hconst :
      (∫ p : α × β, c * (g p.1 * g (e p.2)) ∂(μ.prod ν)) =
        c * ∫ p : α × β, g p.1 * g (e p.2) ∂(μ.prod ν) :=
    integral_const_mul c _
  have he_int : (∫ b : β, g (e b) ∂ν) = ∫ a : α, g a ∂μ :=
    he.integral_comp' g
  rw [hconst, hprod, he_int, sq]

/-- **Unnormalized finite-lattice Osterwalder–Seiler reflection positivity for literal `SU(3)`:**
under the literal 4D native link Haar measure `fourDimensionalNativeLinkHaar SU3Matrix (2 * M)`,
`0 ≤ ∫ links, F links * F (su3SiteTimeReflectLinks (2 * M) links) * exp (-S_{2M,β}(links)) ∂Haar`
for every bounded measurable observable `F` supported on `isSU3PosOrBdryCoord`. -/
theorem su3_wilson_site_hyperplane_reflection_positivity_unnormalized
    (β : ℝ) (hβ : 0 ≤ β)
    (F : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ)
    (hFmeas : Measurable F)
    (hFbound : ∃ C : ℝ, ∀ links, |F links| ≤ C)
    (hFsupp : ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
      (∀ q, isSU3PosOrBdryCoord M q → l₁ q.1 q.2 = l₂ q.1 q.2) → F l₁ = F l₂) :
    0 ≤ ∫ links, F links * F (su3SiteTimeReflectLinks (2 * M) links) *
        Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
      ∂((fourDimensionalNativeLinkHaar SU3Matrix (2 * M) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) := by
  -- Transport from native 4D link Haar to product Haar via closed weld theorem
  rw [four_dimensional_native_haar_eq_product_haar_closed SU3Matrix (2 * M)]
  let Coord := FourDimensionalTorusSite (2 * M) × Fin 4
  let Bdry := {p : Coord // isSU3BdryCoord M p}
  let PosInt := {p : Coord // isSU3PosIntCoord M p}
  let NegInt := {p : Coord // isSU3NegIntCoord M p}
  let h : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  haveI : IsProbabilityMeasure h := inferInstance
  let mB : Measure (Bdry → SU3Matrix) := Measure.pi (fun _ => h)
  let mP : Measure (PosInt → SU3Matrix) := Measure.pi (fun _ => h)
  let mN : Measure (NegInt → SU3Matrix) := Measure.pi (fun _ => h)
  haveI : IsProbabilityMeasure mB := inferInstance
  haveI : IsProbabilityMeasure mP := inferInstance
  haveI : IsProbabilityMeasure mN := inferInstance
  let eFlat : FourDimensionalGroupLinks SU3Matrix (2 * M) ≃ᵐ (Coord → SU3Matrix) :=
    (MeasurableEquiv.curry (FourDimensionalTorusSite (2 * M)) (Fin 4) SU3Matrix).symm
  have heFlat : MeasurePreserving eFlat
      ((fourDimensionalProductLinkHaar SU3Matrix (2 * M) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
      (Measure.pi (fun _ : Coord => h)) := by
    refine ⟨eFlat.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hprod_coe :
        ((fourDimensionalProductLinkHaar SU3Matrix (2 * M) :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
          Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) =
        Measure.pi (fun _ : FourDimensionalTorusSite (2 * M) => Measure.pi (fun _ : Fin 4 => h)) := by
      ext t ht
      simp [fourDimensionalProductLinkHaar, ProbabilityMeasure.pi, h]
    rw [hprod_coe, Measure.map_apply eFlat.measurable (MeasurableSet.univ_pi hs)]
    have hpre :
        eFlat ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun x : FourDimensionalTorusSite (2 * M) =>
            Set.univ.pi (fun μ : Fin 4 => s (x, μ))) := by
      ext links
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h x μ => h (x, μ), fun h ⟨x, μ⟩ => h x μ⟩
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ x : FourDimensionalTorusSite (2 * M),
        (Measure.pi (fun _ : Fin 4 => h)) (Set.univ.pi (fun μ : Fin 4 => s (x, μ))) =
          ∏ μ : Fin 4, h (s (x, μ)) := fun x => Measure.pi_pi _ _
    simp_rw [hinner]
    exact (Fintype.prod_prod_type' (fun x μ => h (s (x, μ)))).symm
  let eSplit1 : (Coord → SU3Matrix) ≃ᵐ
      ((Bdry → SU3Matrix) × ({p : Coord // ¬isSU3BdryCoord M p} → SU3Matrix)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coord => SU3Matrix) (isSU3BdryCoord M)
  have heSplit1 : MeasurePreserving eSplit1
      (Measure.pi (fun _ : Coord => h))
      (mB.prod (Measure.pi (fun _ : {p : Coord // ¬isSU3BdryCoord M p} => h))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Coord => h) (isSU3BdryCoord M)
  let eSplit2 : ({p : Coord // ¬isSU3BdryCoord M p} → SU3Matrix) ≃ᵐ
      (({q : {p : Coord // ¬isSU3BdryCoord M p} // isSU3PosIntCoord M q.1} → SU3Matrix) ×
       ({q : {p : Coord // ¬isSU3BdryCoord M p} // ¬isSU3PosIntCoord M q.1} → SU3Matrix)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SU3Matrix)
      (fun q : {p : Coord // ¬isSU3BdryCoord M p} => isSU3PosIntCoord M q.1)
  have heSplit2 : MeasurePreserving eSplit2
      (Measure.pi (fun _ : {p : Coord // ¬isSU3BdryCoord M p} => h))
      ((Measure.pi (fun _ : {q : {p : Coord // ¬isSU3BdryCoord M p} // isSU3PosIntCoord M q.1} => h)).prod
       (Measure.pi (fun _ : {q : {p : Coord // ¬isSU3BdryCoord M p} // ¬isSU3PosIntCoord M q.1} => h))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => h)
      (fun q : {p : Coord // ¬isSU3BdryCoord M p} => isSU3PosIntCoord M q.1)
  let equivPosSub :
      {q : {p : Coord // ¬isSU3BdryCoord M p} // isSU3PosIntCoord M q.1} ≃ PosInt :=
    { toFun := fun q => ⟨q.1.1, q.2⟩
      invFun := fun p => ⟨⟨p.1, fun hB => (su3_coord_partition M p.1).2.1 ⟨hB, p.2⟩⟩, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let equivNegSub :
      {q : {p : Coord // ¬isSU3BdryCoord M p} // ¬isSU3PosIntCoord M q.1} ≃ NegInt :=
    { toFun := fun q => ⟨q.1.1, by
        have hpart := (su3_coord_partition M q.1.1).1
        rcases hpart with hB | hP | hN
        · exact absurd hB q.1.2
        · exact absurd hP q.2
        · exact hN⟩
      invFun := fun p => ⟨⟨p.1, fun hB => (su3_coord_partition M p.1).2.2.1 ⟨hB, p.2⟩⟩,
        fun hP => (su3_coord_partition M p.1).2.2.2 ⟨hP, p.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ePosCongr :
      ({q : {p : Coord // ¬isSU3BdryCoord M p} // isSU3PosIntCoord M q.1} → SU3Matrix) ≃ᵐ
        (PosInt → SU3Matrix) :=
    MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix) equivPosSub
  let eNegCongr :
      ({q : {p : Coord // ¬isSU3BdryCoord M p} // ¬isSU3PosIntCoord M q.1} → SU3Matrix) ≃ᵐ
        (NegInt → SU3Matrix) :=
    MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix) equivNegSub
  have hePosCongr : MeasurePreserving ePosCongr
      (Measure.pi (fun _ => h)) mP :=
    measurePreserving_piCongrLeft (fun _ => h) equivPosSub
  have heNegCongr : MeasurePreserving eNegCongr
      (Measure.pi (fun _ => h)) mN :=
    measurePreserving_piCongrLeft (fun _ => h) equivNegSub
  let eFull : FourDimensionalGroupLinks SU3Matrix (2 * M) ≃ᵐ
      ((Bdry → SU3Matrix) × ((PosInt → SU3Matrix) × (NegInt → SU3Matrix))) :=
    eFlat.trans (eSplit1.trans ((MeasurableEquiv.refl _).prodCongr
      (eSplit2.trans (ePosCongr.prodCongr eNegCongr))))
  have heFull : MeasurePreserving eFull
      ((fourDimensionalProductLinkHaar SU3Matrix (2 * M) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
      (mB.prod (mP.prod mN)) := by
    have h2 : MeasurePreserving
        (eSplit2.trans (ePosCongr.prodCongr eNegCongr))
        (Measure.pi (fun _ : {p : Coord // ¬isSU3BdryCoord M p} => h))
        (mP.prod mN) :=
      (hePosCongr.prod heNegCongr).comp heSplit2
    have h1 : MeasurePreserving
        ((MeasurableEquiv.refl (Bdry → SU3Matrix)).prodCongr
          (eSplit2.trans (ePosCongr.prodCongr eNegCongr)))
        (mB.prod (Measure.pi (fun _ : {p : Coord // ¬isSU3BdryCoord M p} => h)))
        (mB.prod (mP.prod mN)) :=
      (MeasurePreserving.id mB).prod h2
    exact (h1.comp heSplit1).comp heFlat
  let eNP : (NegInt → SU3Matrix) ≃ᵐ (PosInt → SU3Matrix) :=
    { toFun := fun v p => v (su3PosNegEquiv M p)
      invFun := fun u q => u ((su3PosNegEquiv M).symm q)
      left_inv := fun v => by funext q; simp
      right_inv := fun u => by funext p; simp
      measurable_toFun := measurable_pi_lambda _ fun p => measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun q => measurable_pi_apply _ }
  let invPEquiv : (PosInt → SU3Matrix) ≃ (PosInt → SU3Matrix) :=
    { toFun := fun u p => if p.1.2 = 0 then (u p)⁻¹ else u p
      invFun := fun u p => if p.1.2 = 0 then (u p)⁻¹ else u p
      left_inv := fun u => by
        funext p
        by_cases hp : p.1.2 = 0
        · simp only [hp, ↓reduceIte, inv_inv]
        · simp only [hp, ↓reduceIte]
      right_inv := fun u => by
        funext p
        by_cases hp : p.1.2 = 0
        · simp only [hp, ↓reduceIte, inv_inv]
        · simp only [hp, ↓reduceIte] }
  let invP : (PosInt → SU3Matrix) ≃ᵐ (PosInt → SU3Matrix) :=
    { toEquiv := invPEquiv
      measurable_toFun := by
        refine measurable_pi_lambda _ fun p => ?_
        change Measurable (fun f : PosInt → SU3Matrix => if p.1.2 = 0 then (f p)⁻¹ else f p)
        by_cases hp : p.1.2 = 0
        · have hfun : (fun f : PosInt → SU3Matrix => if p.1.2 = 0 then (f p)⁻¹ else f p) =
              fun f => (f p)⁻¹ := funext fun f => if_pos hp
          rw [hfun]
          exact continuous_inv.measurable.comp (measurable_pi_apply p)
        · have hfun : (fun f : PosInt → SU3Matrix => if p.1.2 = 0 then (f p)⁻¹ else f p) =
              fun f => f p := funext fun f => if_neg hp
          rw [hfun]
          exact measurable_pi_apply p
      measurable_invFun := by
        refine measurable_pi_lambda _ fun p => ?_
        change Measurable (fun f : PosInt → SU3Matrix => if p.1.2 = 0 then (f p)⁻¹ else f p)
        by_cases hp : p.1.2 = 0
        · have hfun : (fun f : PosInt → SU3Matrix => if p.1.2 = 0 then (f p)⁻¹ else f p) =
              fun f => (f p)⁻¹ := funext fun f => if_pos hp
          rw [hfun]
          exact continuous_inv.measurable.comp (measurable_pi_apply p)
        · have hfun : (fun f : PosInt → SU3Matrix => if p.1.2 = 0 then (f p)⁻¹ else f p) =
              fun f => f p := funext fun f => if_neg hp
          rw [hfun]
          exact measurable_pi_apply p }
  let R_inv : (NegInt → SU3Matrix) ≃ᵐ (PosInt → SU3Matrix) := eNP.trans invP
  have hInvH : MeasurePreserving (Inv.inv : SU3Matrix → SU3Matrix) h h :=
    su3OneLinkHaar_inv_measurePreserving
  let gPos : PosInt → SU3Matrix → SU3Matrix := fun p q => if p.1.2 = 0 then q⁻¹ else q
  have hInvP : MeasurePreserving invP mP mP := by
    change MeasurePreserving (fun f p => gPos p (f p)) mP mP
    refine measurePreserving_pi (fun _ => h) (fun _ => h) fun p => ?_
    by_cases hp : p.1.2 = 0
    · simp only [gPos, hp, ↓reduceIte]; exact hInvH
    · simp only [gPos, hp, ↓reduceIte]; exact MeasurePreserving.id h
  have heNP : MeasurePreserving eNP mN mP := by
    have hfun : (⇑eNP : (NegInt → SU3Matrix) → (PosInt → SU3Matrix)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix) (su3PosNegEquiv M).symm) := by
      funext v p
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp only [Equiv.symm_symm, eq_rec_constant]
      rfl
    exact hfun ▸ measurePreserving_piCongrLeft (fun _ => h) (su3PosNegEquiv M).symm
  have hR_inv : MeasurePreserving R_inv mN mP := hInvP.comp heNP
  let dummyN : NegInt → SU3Matrix := fun _ => 1
  let dummyP : PosInt → SU3Matrix := fun _ => 1
  let G : (Bdry → SU3Matrix) → (PosInt → SU3Matrix) → ℝ := fun b u =>
    F (eFull.symm (b, u, dummyN)) *
      su3SiteWeightPos M β (eFull.symm (b, u, dummyN))
  let Wb : (Bdry → SU3Matrix) → ℝ := fun b =>
    su3SiteWeightBdry M β (eFull.symm (b, dummyP, dummyN))
  have heFull_symm_bdry (b : Bdry → SU3Matrix) (u : PosInt → SU3Matrix) (v : NegInt → SU3Matrix)
      {q : Coord} (hq : isSU3BdryCoord M q) :
      (eFull.symm (b, u, v)) q.1 q.2 = b ⟨q, hq⟩ := by
    change (eSplit1.symm (b, eSplit2.symm (ePosCongr.symm u, eNegCongr.symm v))) q = b ⟨q, hq⟩
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    dsimp only [Equiv.piEquivPiSubtypeProd_symm_apply]
    exact dif_pos hq
  have heFull_symm_pos (b : Bdry → SU3Matrix) (u : PosInt → SU3Matrix) (v : NegInt → SU3Matrix)
      {q : Coord} (hq : isSU3PosIntCoord M q) :
      (eFull.symm (b, u, v)) q.1 q.2 = u ⟨q, hq⟩ := by
    have hnotB : ¬isSU3BdryCoord M q := fun hB => (su3_coord_partition M q).2.1 ⟨hB, hq⟩
    change (eSplit1.symm (b, eSplit2.symm (ePosCongr.symm u, eNegCongr.symm v))) q = u ⟨q, hq⟩
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    dsimp only [Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dif_neg hnotB]
    change (eSplit2.symm (ePosCongr.symm u, eNegCongr.symm v)) ⟨q, hnotB⟩ = u ⟨q, hq⟩
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    dsimp only [Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dif_pos hq]
    rfl
  have heFull_symm_neg (b : Bdry → SU3Matrix) (u : PosInt → SU3Matrix) (v : NegInt → SU3Matrix)
      {q : Coord} (hq : isSU3NegIntCoord M q) :
      (eFull.symm (b, u, v)) q.1 q.2 = v ⟨q, hq⟩ := by
    have hnotB : ¬isSU3BdryCoord M q := fun hB => (su3_coord_partition M q).2.2.1 ⟨hB, hq⟩
    have hnotP : ¬isSU3PosIntCoord M q := fun hP => (su3_coord_partition M q).2.2.2 ⟨hP, hq⟩
    change (eSplit1.symm (b, eSplit2.symm (ePosCongr.symm u, eNegCongr.symm v))) q = v ⟨q, hq⟩
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    dsimp only [Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dif_neg hnotB]
    change (eSplit2.symm (ePosCongr.symm u, eNegCongr.symm v)) ⟨q, hnotB⟩ = v ⟨q, hq⟩
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    dsimp only [Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dif_neg hnotP]
    rfl
  have hAgree_bdry (b : Bdry → SU3Matrix) (u : PosInt → SU3Matrix) (v : NegInt → SU3Matrix) :
      ∀ q, isSU3BdryCoord M q →
        (eFull.symm (b, u, v)) q.1 q.2 = (eFull.symm (b, dummyP, dummyN)) q.1 q.2 := by
    intro q hq
    rw [heFull_symm_bdry b u v hq, heFull_symm_bdry b dummyP dummyN hq]
  have hAgree_pos (b : Bdry → SU3Matrix) (u : PosInt → SU3Matrix) (v : NegInt → SU3Matrix) :
      ∀ q, isSU3PosOrBdryCoord M q →
        (eFull.symm (b, u, v)) q.1 q.2 = (eFull.symm (b, u, dummyN)) q.1 q.2 := by
    intro q hq
    rcases hq with hqP | hqB
    · rw [heFull_symm_pos b u v hqP, heFull_symm_pos b u dummyN hqP]
    · rw [heFull_symm_bdry b u v hqB, heFull_symm_bdry b u dummyN hqB]
  have hAgree_refl (b : Bdry → SU3Matrix) (u : PosInt → SU3Matrix) (v : NegInt → SU3Matrix) :
      ∀ q, isSU3PosOrBdryCoord M q →
        su3SiteTimeReflectLinks (2 * M) (eFull.symm (b, u, v)) q.1 q.2 =
          (eFull.symm (b, R_inv v, dummyN)) q.1 q.2 := by
    intro q hq
    rcases hq with hqP | hqB
    · have hneg : isSU3NegIntCoord M (su3ReflectCoord M q) := by
        rw [← su3ReflectCoord_pos_iff_neg M, su3ReflectCoord_involutive M q]; exact hqP
      rw [heFull_symm_pos b (R_inv v) dummyN hqP]
      by_cases hμ : q.2 = 0
      · have hrefl_eq :
            su3SiteTimeReflectLinks (2 * M) (eFull.symm (b, u, v)) q.1 q.2 =
              ((eFull.symm (b, u, v)) (su3ReflectCoord M q).1 (su3ReflectCoord M q).2)⁻¹ := by
          simp only [su3SiteTimeReflectLinks, su3ReflectCoord, hμ, ↓reduceIte]
        rw [hrefl_eq, heFull_symm_neg b u v hneg]
        dsimp only [R_inv, MeasurableEquiv.trans_apply, invP, invPEquiv, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk]
        rw [if_pos hμ]
        dsimp only [eNP, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact congrArg Inv.inv (congrArg v (Subtype.ext rfl))
      · have hrefl_eq :
            su3SiteTimeReflectLinks (2 * M) (eFull.symm (b, u, v)) q.1 q.2 =
              (eFull.symm (b, u, v)) (su3ReflectCoord M q).1 (su3ReflectCoord M q).2 := by
          simp only [su3SiteTimeReflectLinks, su3ReflectCoord, hμ, ↓reduceIte]
        rw [hrefl_eq, heFull_symm_neg b u v hneg]
        dsimp only [R_inv, MeasurableEquiv.trans_apply, invP, invPEquiv, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk]
        rw [if_neg hμ]
        dsimp only [eNP, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact congrArg v (Subtype.ext rfl)
    · rw [su3_bdryCoord_fixed M (eFull.symm (b, u, v)) hqB,
        heFull_symm_bdry b u v hqB, heFull_symm_bdry b (R_inv v) dummyN hqB]
  have hpoint (b : Bdry → SU3Matrix) (u : PosInt → SU3Matrix) (v : NegInt → SU3Matrix) :
      F (eFull.symm (b, u, v)) *
          F (su3SiteTimeReflectLinks (2 * M) (eFull.symm (b, u, v))) *
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost (eFull.symm (b, u, v)) β)) =
        Wb b * (G b u * G b (R_inv v)) := by
    rw [su3_wilson_weight_site_timeReflect_factorization M β (eFull.symm (b, u, v))]
    have hWb : su3SiteWeightBdry M β (eFull.symm (b, u, v)) = Wb b :=
      su3SiteWeightBdry_depends_on_bdry M β (hAgree_bdry b u v)
    have hF1 : F (eFull.symm (b, u, v)) = F (eFull.symm (b, u, dummyN)) :=
      hFsupp _ _ (hAgree_pos b u v)
    have hW1 : su3SiteWeightPos M β (eFull.symm (b, u, v)) =
        su3SiteWeightPos M β (eFull.symm (b, u, dummyN)) :=
      su3SiteWeightPos_depends_on_posOrBdry M β (hAgree_pos b u v)
    have hF2 : F (su3SiteTimeReflectLinks (2 * M) (eFull.symm (b, u, v))) =
        F (eFull.symm (b, R_inv v, dummyN)) :=
      hFsupp _ _ (hAgree_refl b u v)
    have hW2 : su3SiteWeightPos M β (su3SiteTimeReflectLinks (2 * M) (eFull.symm (b, u, v))) =
        su3SiteWeightPos M β (eFull.symm (b, R_inv v, dummyN)) :=
      su3SiteWeightPos_depends_on_posOrBdry M β (hAgree_refl b u v)
    rw [hWb, hF1, hW1, hF2, hW2]
    dsimp [G, Wb]
    ring
  rw [← heFull.symm.integral_comp' (fun links =>
    F links * F (su3SiteTimeReflectLinks (2 * M) links) *
      Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)))]
  have hpoint_all :
      (fun x : (Bdry → SU3Matrix) × ((PosInt → SU3Matrix) × (NegInt → SU3Matrix)) =>
        F (eFull.symm x) * F (su3SiteTimeReflectLinks (2 * M) (eFull.symm x)) *
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost (eFull.symm x) β))) =
      (fun x => Wb x.1 * (G x.1 x.2.1 * G x.1 (R_inv x.2.2))) := by
    funext ⟨b, u, v⟩
    exact hpoint b u v
  rw [hpoint_all]
  rcases hFbound with ⟨C, hC⟩
  have hWpos_bound : ∀ links : FourDimensionalGroupLinks SU3Matrix (2 * M),
      0 ≤ su3SiteWeightPos M β links ∧ su3SiteWeightPos M β links ≤ 1 := by
    intro links
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have hsum_nn : 0 ≤ ∑ p ∈ su3PosPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) :=
      Finset.sum_nonneg fun p _ => (su3_class_cost_bounds _).1
    nlinarith [hβ, hsum_nn]
  have hWbdry_bound : ∀ links : FourDimensionalGroupLinks SU3Matrix (2 * M),
      0 ≤ su3SiteWeightBdry M β links ∧ su3SiteWeightBdry M β links ≤ 1 := by
    intro links
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have hsum_nn : 0 ≤ ∑ p ∈ su3BdryPlaquetteSet M,
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) :=
      Finset.sum_nonneg fun p _ => (su3_class_cost_bounds _).1
    nlinarith [hβ, hsum_nn]
  have hG_bound : ∀ b u, |G b u| ≤ max C 0 := by
    intro b u
    have h1 := hC (eFull.symm (b, u, dummyN))
    have h2 := hWpos_bound (eFull.symm (b, u, dummyN))
    have hF_abs : |F (eFull.symm (b, u, dummyN))| ≤ max C 0 := le_trans h1 (le_max_left C 0)
    rw [abs_mul, abs_of_nonneg h2.1]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) h2.2) hF_abs
  have hmeas_plaq (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :
      Measurable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) =>
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) := by
    refine (su3_class_cost_measurable).comp ?_
    unfold fourDimensionalPlaquette
    have hlink (x : FourDimensionalTorusSite (2 * M)) (μ : Fin 4) :
        Measurable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) => links x μ) :=
      (measurable_pi_apply μ).comp (measurable_pi_apply x)
    exact ((((hlink _ _).mul (hlink _ _)).mul (continuous_inv.measurable.comp (hlink _ _))).mul
      (continuous_inv.measurable.comp (hlink _ _)))
  have hmeas_Wpos : Measurable (su3SiteWeightPos M β) := by
    unfold su3SiteWeightPos
    refine Real.measurable_exp.comp (Measurable.neg (Measurable.const_mul ?_ β))
    exact Finset.measurable_sum _ fun p _ => hmeas_plaq p
  have hmeas_Wbdry : Measurable (su3SiteWeightBdry M β) := by
    unfold su3SiteWeightBdry
    refine Real.measurable_exp.comp (Measurable.neg (Measurable.const_mul ?_ β))
    exact Finset.measurable_sum _ fun p _ => hmeas_plaq p
  have hmeas_Wb : Measurable Wb := by
    refine hmeas_Wbdry.comp (eFull.symm.measurable.comp ?_)
    exact measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hmeas_G : Measurable (fun p : (Bdry → SU3Matrix) × (PosInt → SU3Matrix) => G p.1 p.2) := by
    have harg : Measurable (fun p : (Bdry → SU3Matrix) × (PosInt → SU3Matrix) =>
        eFull.symm (p.1, p.2, dummyN)) :=
      eFull.symm.measurable.comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact (hFmeas.comp harg).mul (hmeas_Wpos.comp harg)
  have hmeas_all :
      Measurable (fun x : (Bdry → SU3Matrix) × ((PosInt → SU3Matrix) × (NegInt → SU3Matrix)) =>
        Wb x.1 * (G x.1 x.2.1 * G x.1 (R_inv x.2.2))) := by
    have hG1 : Measurable (fun x : (Bdry → SU3Matrix) × ((PosInt → SU3Matrix) × (NegInt → SU3Matrix)) =>
        G x.1 x.2.1) :=
      hmeas_G.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hG2 : Measurable (fun x : (Bdry → SU3Matrix) × ((PosInt → SU3Matrix) × (NegInt → SU3Matrix)) =>
        G x.1 (R_inv x.2.2)) := by
      convert hmeas_G.comp (measurable_fst.prodMk (hR_inv.measurable.comp (measurable_snd.comp measurable_snd)))
    exact (hmeas_Wb.comp measurable_fst).mul (hG1.mul hG2)
  have hIntegrand_int :
      Integrable (fun x : (Bdry → SU3Matrix) × ((PosInt → SU3Matrix) × (NegInt → SU3Matrix)) =>
        Wb x.1 * (G x.1 x.2.1 * G x.1 (R_inv x.2.2))) (mB.prod (mP.prod mN)) := by
    refine Integrable.of_bound hmeas_all.aestronglyMeasurable ((1 : ℝ) * (max C 0 * max C 0)) ?_
    filter_upwards with ⟨b, u, v⟩
    have hWb_b := hWbdry_bound (eFull.symm (b, dummyP, dummyN))
    have hGu := hG_bound b u
    have hGv := hG_bound b (R_inv v)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hWb_b.1]
    exact mul_le_mul hWb_b.2 (mul_le_mul hGu hGv (abs_nonneg _) (le_max_right C 0))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  rw [integral_prod _ hIntegrand_int]
  refine integral_nonneg fun b => ?_
  have hG_int : Integrable (fun u => G b u) mP := by
    refine Integrable.of_bound
      ((hmeas_G.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (max C 0) (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hG_bound b u)
  have hinner :
      (∫ p_pn : (PosInt → SU3Matrix) × (NegInt → SU3Matrix),
        Wb b * (G b p_pn.1 * G b (R_inv p_pn.2)) ∂(mP.prod mN)) =
      Wb b * (∫ u : PosInt → SU3Matrix, G b u ∂mP) ^ 2 :=
    su3_integral_prod_mul_symm_aux mP mN (Wb b) (G b) R_inv hR_inv hG_int
  rw [hinner]
  exact mul_nonneg (su3SiteWeightBdry_nonneg M β _) (sq_nonneg _)

/-- **Finite-lattice Osterwalder–Seiler reflection positivity (normalized Gibbs expectation)**
for the literal `SU(3)` Wilson probability measure `su3FiniteWilsonProbability (2 * M) β hβ`:
`0 ≤ ∫ links, F links * F (su3SiteTimeReflectLinks (2 * M) links) ∂(su3FiniteWilsonProbability (2 * M) β hβ)`. -/
theorem su3_wilson_site_hyperplane_reflection_positivity
    (β : ℝ) (hβ : 0 ≤ β)
    (F : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ)
    (hFmeas : Measurable F)
    (hFbound : ∃ C : ℝ, ∀ links, |F links| ≤ C)
    (hFsupp : ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
      (∀ q, isSU3PosOrBdryCoord M q → l₁ q.1 q.2 = l₂ q.1 q.2) → F l₁ = F l₂) :
    0 ≤ ∫ links, F links * F (su3SiteTimeReflectLinks (2 * M) links)
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))) := by
  let haar : Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)) :=
    ((fourDimensionalNativeLinkHaar SU3Matrix (2 * M) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
  have hUnnorm :
      0 ≤ ∫ links, F links * F (su3SiteTimeReflectLinks (2 * M) links) *
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
        ∂haar :=
    su3_wilson_site_hyperplane_reflection_positivity_unnormalized M β hβ F hFmeas hFbound hFsupp
  have hZpos :
      0 < ∫ links, Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) ∂haar := by
    let c : ℝ := Real.exp (-(β * ((fourDimensionalPlaquetteSet (2 * M)).card : ℝ) * 2))
    have hc_pos : 0 < c := Real.exp_pos _
    have hAction_le : ∀ links : FourDimensionalGroupLinks SU3Matrix (2 * M),
        fourDimensionalClassAction (2 * M) su3ClassCost links β ≤
          β * ((fourDimensionalPlaquetteSet (2 * M)).card : ℝ) * 2 := by
      intro links
      unfold fourDimensionalClassAction
      have hsum :
          ∑ p ∈ fourDimensionalPlaquetteSet (2 * M),
            su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) ≤
          ((fourDimensionalPlaquetteSet (2 * M)).card : ℝ) * 2 := by
        calc ∑ p ∈ fourDimensionalPlaquetteSet (2 * M),
              su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)
            ≤ ∑ _p ∈ fourDimensionalPlaquetteSet (2 * M), (2 : ℝ) :=
              Finset.sum_le_sum fun p _ => (su3_class_cost_bounds _).2
          _ = ((fourDimensionalPlaquetteSet (2 * M)).card : ℝ) * 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum hβ
      linarith
    have hc_le : ∀ links : FourDimensionalGroupLinks SU3Matrix (2 * M),
        c ≤ Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) := by
      intro links
      exact Real.exp_le_exp.mpr (neg_le_neg (hAction_le links))
    have hIntW : Integrable
        (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) =>
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))) haar := by
      refine Integrable.of_bound
        (su3_four_dimensional_class_action_measurable (2 * M) β).aestronglyMeasurable 1 ?_
      filter_upwards with links
      rw [Real.norm_eq_abs, abs_of_pos (su3_wilson_weight_bounded (2 * M) β hβ links).1]
      exact (su3_wilson_weight_bounded (2 * M) β hβ links).2
    have hIntc : Integrable (fun _ : FourDimensionalGroupLinks SU3Matrix (2 * M) => c) haar :=
      integrable_const c
    have hc_int : (∫ _ : FourDimensionalGroupLinks SU3Matrix (2 * M), c ∂haar) = c := by
      simp [integral_const]
    linarith [integral_mono hIntc hIntW hc_le]
  have htilted :
      (∫ links, F links * F (su3SiteTimeReflectLinks (2 * M) links)
        ∂((su3FiniteWilsonProbability (2 * M) β hβ :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
          Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))) =
      (∫ links, F links * F (su3SiteTimeReflectLinks (2 * M) links) *
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
        ∂haar) /
        (∫ links, Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) ∂haar) := by
    change (∫ links, F links * F (su3SiteTimeReflectLinks (2 * M) links)
      ∂(haar.tilted (fun links => -(fourDimensionalClassAction (2 * M) su3ClassCost links β)))) = _
    rw [MeasureTheory.integral_tilted]
    simp only [smul_eq_mul]
    simp_rw [div_mul_eq_mul_div]
    rw [MeasureTheory.integral_div]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun links => ?_)
    ring
  rw [htilted]
  exact div_nonneg hUnnorm hZpos.le

end ReflectionPositivity

end RequestProject.YangMills
