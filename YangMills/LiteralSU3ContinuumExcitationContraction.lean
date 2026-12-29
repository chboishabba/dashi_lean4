import YangMills.OSCenteredExcitationContraction
import YangMills.LiteralSU3SpatialBoxExcitationClustering

/-!
# Uniform Operator-Norm Contraction on the Literal SU(3) Vacuum-Orthogonal Sector

This module specializes the generic Hilbert-space repeated Cauchy–Schwarz and
dense-continuity contraction theorem (`symmetric_semigroup_opNorm_le_of_dense_orbit_bound`
in `OSCenteredExcitationContraction.lean`) to the same literal `SU(3)` even continuum
excitation semigroup `su3ContinuumEvenExcitationSemigroup` acting on the vacuum-orthogonal
Hilbert sector `vacuumOrthogonalSubmodule (su3ContinuumVacuum β hβ (su3ShiftCoherentRawPos base))`.

The diagonal per-pair clustering bound `su3_continuum_centered_even_excitation_decay`
(and its uniformly bracketed heterogeneous version) yields vector-dependent constants
on `Set.range (data.centeredRawVector Ω hNorm)`, which is dense in
`vacuumOrthogonalSubmodule Ω` by `OSGramData.denseRange_centeredRawVector`.
Repeated Cauchy–Schwarz eliminates the vector-dependent prefactor and continuous
extension upgrades the bound to a uniform operator-norm contraction for all
`y, z ∈ vacuumOrthogonalSubmodule Ω` and all `T : ℕ`.

No clustering axiom, polymer domination axiom, `HalfRateMatrixBound` assumption,
weak-coupling limit (`β → ∞`), physical-time `C₀` semigroup, continuum mass gap,
`D1/E1/D2/N1`, or `clayYangMillsPromoted` is assumed or claimed.

## Source attribution

- Osterwalder–Schrader transfer semigroup and vacuum-orthogonal sector:
  K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's functions*,
  Comm. Math. Phys. 31 (1973), 83–112, DOI: `10.1007/BF01645738`;
  Comm. Math. Phys. 42 (1975), 281–305, DOI: `10.1007/BF01608978`.
- Glimm–Jaffe repeated Cauchy–Schwarz contraction:
  J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*,
  2nd ed., Springer (1987), ISBN: `978-0-387-96477-5`.
- Lattice small-`β` uniform-in-volume clustering input:
  K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys.
  110 (1978), 440–471, DOI: `10.1016/0003-4916(78)90039-8`;
  T. Bałaban, *Renormalization Group Approach to Lattice Gauge Field Theories.
  II. Cluster Expansions*, Commun. Math. Phys. 116 (1988), 1–22,
  DOI: `10.1007/BF01239022`.
- The operator-norm contraction theorems below are DASHI formal specializations on the
  exact `su3ContinuumEvenExcitationSemigroup` and `vacuumOrthogonalSubmodule Ω` carrier.
-/

namespace RequestProject.YangMills

open scoped InnerProductSpace

section LiteralSU3ContinuumExcitationNormContraction

/-- **Uniform operator-norm contraction on the literal `SU(3)` vacuum-orthogonal sector**
for constant small coupling `β₀ > 0` (`su3SmallBetaRatio β₀ ≤ 1 / 5`) and any `t = 0`
spatial-box family `Sfam : ℕ → SU3SpatialZeroBoxObservable`:

  `‖su3ContinuumEvenExcitationSemigroup β hβ base T‖ ≤ Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ))`

for all `T : ℕ`. -/
theorem su3_continuum_even_excitation_opNorm_le
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β₀ : ℝ) (hβ₀ : 0 < β₀) (hsmall : su3SmallBetaRatio β₀ ≤ 1 / 5)
    (T : ℕ) :
    let β : ℕ → ℝ := fun _ => β₀
    let hβ : ∀ k, 0 ≤ β k := fun _ => hβ₀.le
    let base : ℕ → SU3WindowObservable := fun a => (Sfam a).toSU3WindowObservable
    ‖su3ContinuumEvenExcitationSemigroup β hβ base T‖ ≤
      Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) := by
  dsimp only
  let β : ℕ → ℝ := fun _ => β₀
  let hβ : ∀ k, 0 ≤ β k := fun _ => hβ₀.le
  let base : ℕ → SU3WindowObservable := fun a => (Sfam a).toSU3WindowObservable
  let rawPos := su3ShiftCoherentRawPos base
  let data := su3HeterogeneousContinuumOSGramData β hβ rawPos
  let Ω := su3ContinuumVacuum β hβ rawPos
  let hNorm := su3ContinuumVacuum_normalized β hβ rawPos
  let lam : ℝ := Real.exp (-su3SmallBetaMassRate β₀ * 2)
  have hlam : 0 ≤ lam := (Real.exp_pos _).le
  have hDense : Dense (Set.range (data.centeredRawVector Ω hNorm)) :=
    data.denseRange_centeredRawVector Ω hNorm
  have hOrbit :
      ∀ x ∈ Set.range (data.centeredRawVector Ω hNorm),
        ∃ C : ℝ, ∀ n : ℕ,
          ⟪x, su3ContinuumEvenExcitationSemigroup β hβ base (2 ^ (n + 1)) x⟫_ℝ ≤
            C * (lam ^ 2) ^ (2 ^ n) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨su3CylinderClusteringAmplitude β₀ Sfam v v, fun n => ?_⟩
    have hdec := su3_continuum_centered_even_excitation_decay
      Sfam β₀ hβ₀ hsmall v v (2 ^ (n + 1))
    have hle :
        ⟪data.centeredRawVector Ω hNorm v,
            su3ContinuumEvenExcitationSemigroup β hβ base (2 ^ (n + 1))
              (data.centeredRawVector Ω hNorm v)⟫_ℝ ≤
          su3CylinderClusteringAmplitude β₀ Sfam v v *
            Real.exp (-su3SmallBetaMassRate β₀ * (2 * (2 ^ (n + 1) : ℕ) : ℝ)) :=
      (le_abs_self _).trans hdec
    have hexp_eq :
        Real.exp (-su3SmallBetaMassRate β₀ * (2 * (2 ^ (n + 1) : ℕ) : ℝ)) =
          (lam ^ 2) ^ (2 ^ n) := by
      dsimp only [lam]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      rw [pow_succ]
      push_cast
      ring
    exact hle.trans_eq (by rw [hexp_eq])
  have hOp := symmetric_semigroup_opNorm_le_of_dense_orbit_bound
    (su3ContinuumEvenExcitationSemigroup β hβ base)
    (su3ContinuumEvenExcitationSemigroup_zero β hβ base)
    (su3ContinuumEvenExcitationSemigroup_add β hβ base)
    (su3ContinuumEvenExcitationSemigroup_symm β hβ base 1)
    (Set.range (data.centeredRawVector Ω hNorm))
    hDense lam hlam hOrbit T
  have hPowEq : lam ^ T = Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) := by
    dsimp only [lam]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  exact hOp.trans_eq hPowEq

/-- Explicit norm-contraction form for arbitrary vectors `y` in `vacuumOrthogonalSubmodule Ω`. -/
theorem su3_continuum_even_excitation_norm_le
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β₀ : ℝ) (hβ₀ : 0 < β₀) (hsmall : su3SmallBetaRatio β₀ ≤ 1 / 5)
    (T : ℕ)
    (y : vacuumOrthogonalSubmodule
      (su3ContinuumVacuum (fun _ => β₀) (fun _ => hβ₀.le)
        (su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)))) :
    ‖su3ContinuumEvenExcitationSemigroup (fun _ => β₀) (fun _ => hβ₀.le)
        (fun a => (Sfam a).toSU3WindowObservable) T y‖ ≤
      Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) * ‖y‖ := by
  have hOp := su3_continuum_even_excitation_opNorm_le Sfam β₀ hβ₀ hsmall T
  exact (ContinuousLinearMap.le_opNorm _ y).trans
    (mul_le_mul_of_nonneg_right hOp (norm_nonneg y))

/-- Uniform matrix-coefficient decay for ALL vectors `y, z` in `vacuumOrthogonalSubmodule Ω`
(with prefactor `‖y‖ * ‖z‖`, independent of cutoff and dense approximation). -/
theorem su3_continuum_even_excitation_inner_le
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β₀ : ℝ) (hβ₀ : 0 < β₀) (hsmall : su3SmallBetaRatio β₀ ≤ 1 / 5)
    (T : ℕ)
    (y z : vacuumOrthogonalSubmodule
      (su3ContinuumVacuum (fun _ => β₀) (fun _ => hβ₀.le)
        (su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)))) :
    |⟪y, su3ContinuumEvenExcitationSemigroup (fun _ => β₀) (fun _ => hβ₀.le)
        (fun a => (Sfam a).toSU3WindowObservable) T z⟫_ℝ| ≤
      Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) * ‖y‖ * ‖z‖ := by
  have hcs := abs_real_inner_le_norm y
    (su3ContinuumEvenExcitationSemigroup (fun _ => β₀) (fun _ => hβ₀.le)
      (fun a => (Sfam a).toSU3WindowObservable) T z)
  have hnz := su3_continuum_even_excitation_norm_le Sfam β₀ hβ₀ hsmall T z
  calc
    |⟪y, _⟫_ℝ| ≤ ‖y‖ * ‖_‖ := hcs
    _ ≤ ‖y‖ * (Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hnz (norm_nonneg y)
    _ = Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) * ‖y‖ * ‖z‖ := by ring

/-- Concrete `≤ (1 / 25) ^ T` (hence strictly below `(1 / 2) ^ T`) uniform operator-norm bound
on `vacuumOrthogonalSubmodule Ω` for any `su3SmallBetaRatio β₀ ≤ 1 / 5`. -/
theorem su3_continuum_even_excitation_opNorm_le_inv25_pow
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β₀ : ℝ) (hβ₀ : 0 < β₀) (hsmall : su3SmallBetaRatio β₀ ≤ 1 / 5)
    (T : ℕ) :
    ‖su3ContinuumEvenExcitationSemigroup (fun _ => β₀) (fun _ => hβ₀.le)
        (fun a => (Sfam a).toSU3WindowObservable) T‖ ≤
      (1 / 25 : ℝ) ^ T := by
  have hOp := su3_continuum_even_excitation_opNorm_le Sfam β₀ hβ₀ hsmall T
  have hexp :
      Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) =
        (su3SmallBetaRatio β₀) ^ (2 * T) := by
    unfold su3SmallBetaRatio su3SmallBetaMassRate
    rw [show (2 * (T : ℝ)) = ((2 * T : ℕ) : ℝ) by push_cast; ring]
    exact (nativeSmallBetaRatio_pow_eq_exp hβ₀ (2 * T)).symm
  have hpow : (su3SmallBetaRatio β₀) ^ (2 * T) ≤ (1 / 25 : ℝ) ^ T := by
    rw [pow_mul]
    have hr0 : 0 ≤ su3SmallBetaRatio β₀ := (nativeSmallBetaRatio_pos hβ₀).le
    have hsq : (su3SmallBetaRatio β₀) ^ 2 ≤ (1 / 25 : ℝ) := by
      have h1 : (su3SmallBetaRatio β₀) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hr0 hsmall 2
      linarith
    exact pow_le_pow_left₀ (sq_nonneg _) hsq T
  exact hOp.trans (hexp ▸ hpow)

/-- **Uniform operator-norm contraction for uniformly bracketed heterogeneous couplings**:
along any schedule `β : ℕ → ℝ` with `0 < βMin ≤ β k ≤ βMax` and `su3SmallBetaRatio βMax ≤ 1 / 5`,

  `‖su3ContinuumEvenExcitationSemigroup β hβ base T‖ ≤ Real.exp (-su3SmallBetaMassRate βMax * (2 * T : ℝ))`

for all `T : ℕ`. -/
theorem su3_heterogeneous_continuum_even_excitation_opNorm_le
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β : ℕ → ℝ) (βMin βMax : ℝ) (hβMin : 0 < βMin)
    (hRange : ∀ k, βMin ≤ β k ∧ β k ≤ βMax)
    (hsmallMax : su3SmallBetaRatio βMax ≤ 1 / 5)
    (T : ℕ) :
    let hβ : ∀ k, 0 ≤ β k := fun k => le_trans hβMin.le (hRange k).1
    let base : ℕ → SU3WindowObservable := fun a => (Sfam a).toSU3WindowObservable
    ‖su3ContinuumEvenExcitationSemigroup β hβ base T‖ ≤
      Real.exp (-su3SmallBetaMassRate βMax * (2 * T : ℝ)) := by
  dsimp only
  let hβ : ∀ k, 0 ≤ β k := fun k => le_trans hβMin.le (hRange k).1
  let base : ℕ → SU3WindowObservable := fun a => (Sfam a).toSU3WindowObservable
  let rawPos := su3ShiftCoherentRawPos base
  let data := su3HeterogeneousContinuumOSGramData β hβ rawPos
  let Ω := su3ContinuumVacuum β hβ rawPos
  let hNorm := su3ContinuumVacuum_normalized β hβ rawPos
  let lam : ℝ := Real.exp (-su3SmallBetaMassRate βMax * 2)
  have hlam : 0 ≤ lam := (Real.exp_pos _).le
  have hDense : Dense (Set.range (data.centeredRawVector Ω hNorm)) :=
    data.denseRange_centeredRawVector Ω hNorm
  have hOrbit :
      ∀ x ∈ Set.range (data.centeredRawVector Ω hNorm),
        ∃ C : ℝ, ∀ n : ℕ,
          ⟪x, su3ContinuumEvenExcitationSemigroup β hβ base (2 ^ (n + 1)) x⟫_ℝ ≤
            C * (lam ^ 2) ^ (2 ^ n) := by
    rintro _ ⟨v, rfl⟩
    let C : ℝ :=
      (2 * su3CylinderBound v * su3CylinderBound v *
          (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
          (su3CylinderPlaquetteCardBound Sfam v : ℝ) * su3SmallBetaRatio βMax) /
        ((Real.exp (βMin * 2) - 1) ^
            (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam v) *
          (1 - su3SmallBetaRatio βMax) ^
            (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam v + 1))
    refine ⟨C, fun n => ?_⟩
    have hdec := su3_heterogeneous_continuum_centered_even_excitation_decay
      Sfam β βMin βMax hβMin hRange hsmallMax v v (2 ^ (n + 1))
    have hle :
        ⟪data.centeredRawVector Ω hNorm v,
            su3ContinuumEvenExcitationSemigroup β hβ base (2 ^ (n + 1))
              (data.centeredRawVector Ω hNorm v)⟫_ℝ ≤
          C * Real.exp (-su3SmallBetaMassRate βMax * (2 * (2 ^ (n + 1) : ℕ) : ℝ)) :=
      (le_abs_self _).trans hdec
    have hexp_eq :
        Real.exp (-su3SmallBetaMassRate βMax * (2 * (2 ^ (n + 1) : ℕ) : ℝ)) =
          (lam ^ 2) ^ (2 ^ n) := by
      dsimp only [lam]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      rw [pow_succ]
      push_cast
      ring
    exact hle.trans_eq (by rw [hexp_eq])
  have hOp := symmetric_semigroup_opNorm_le_of_dense_orbit_bound
    (su3ContinuumEvenExcitationSemigroup β hβ base)
    (su3ContinuumEvenExcitationSemigroup_zero β hβ base)
    (su3ContinuumEvenExcitationSemigroup_add β hβ base)
    (su3ContinuumEvenExcitationSemigroup_symm β hβ base 1)
    (Set.range (data.centeredRawVector Ω hNorm))
    hDense lam hlam hOrbit T
  have hPowEq : lam ^ T = Real.exp (-su3SmallBetaMassRate βMax * (2 * T : ℝ)) := by
    dsimp only [lam]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  exact hOp.trans_eq hPowEq

theorem su3_heterogeneous_continuum_even_excitation_norm_le
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β : ℕ → ℝ) (βMin βMax : ℝ) (hβMin : 0 < βMin)
    (hRange : ∀ k, βMin ≤ β k ∧ β k ≤ βMax)
    (hsmallMax : su3SmallBetaRatio βMax ≤ 1 / 5)
    (T : ℕ)
    (y : vacuumOrthogonalSubmodule
      (su3ContinuumVacuum β (fun k => le_trans hβMin.le (hRange k).1)
        (su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)))) :
    ‖su3ContinuumEvenExcitationSemigroup β
        (fun k => le_trans hβMin.le (hRange k).1)
        (fun a => (Sfam a).toSU3WindowObservable) T y‖ ≤
      Real.exp (-su3SmallBetaMassRate βMax * (2 * T : ℝ)) * ‖y‖ := by
  have hOp := su3_heterogeneous_continuum_even_excitation_opNorm_le
    Sfam β βMin βMax hβMin hRange hsmallMax T
  exact (ContinuousLinearMap.le_opNorm _ y).trans
    (mul_le_mul_of_nonneg_right hOp (norm_nonneg y))

end LiteralSU3ContinuumExcitationNormContraction

end RequestProject.YangMills
