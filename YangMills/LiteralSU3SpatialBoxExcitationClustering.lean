import YangMills.LiteralSU3HeterogeneousContinuumExcitation
import YangMills.CompactGroupWilsonCylinderClustering
import YangMills.LiteralSU3WilsonSmallBetaClustering

/-!
# Spatial-Box t = 0 Observables, Reflection Fixedness, and Finite-Support Clustering
for Literal SU(3) Continuum Excitation Matrix Elements

This module closes the finite-support continuum carrier mismatch on `SU3CylinderTestSpace`:

1. Defines `SU3SpatialZeroBoxObservable`: cutoff-uniform bounded measurable observables
   supported strictly on finite spatial boxes `spatialBox : Finset (Fin 3 → ℤ)` at
   Euclidean time `t = 0` (link directions `μ ≠ 0`).
2. Proves unconditionally that every `SU3SpatialZeroBoxObservable` is fixed by the literal
   site-hyperplane time reflection `su3SiteTimeReflectLinks` (`θ F = F`), and embeds
   into `SU3WindowObservable` with `radius = 0`.
3. Exhibits an explicit counterexample (`su3OriginTemporalPlaquette_not_timeReflect_fixed`)
   showing why `t = 0` temporal plaquettes (`su3OriginTemporalPlaquetteWindowObs`) fail
   reflection fixedness.
4. Applies `compactGroup_finite_support_small_beta_clustering` on `su3WilsonModel` to
   arbitrary `SU3CylinderCutoffPosHalfObs (su3ShiftCoherentRawPos base) v s` pairs built
   from any countable family `Sfam : ℕ → SU3SpatialZeroBoxObservable`, with uniform-in-cutoff
   supports and amplitudes independent of `(s, T)`.
5. Passes the small-`β` clustering estimate along `(su3HeterogeneousNormMomentSource ...).diagonal`
   using `su3_heterogeneous_continuum_gram_tendsto`, `su3_wilson_gibbs_timeShift_expectation_invariant`,
   and `su3_continuum_centered_even_correlation` to obtain per-pair `(v, w)` exponential decay
   of centered even-semigroup matrix elements
   `⟪centeredRawVector Ω hNorm v, su3ContinuumEvenExcitationSemigroup ... T (centeredRawVector Ω hNorm w)⟫_ℝ`
   on the same continuum law (for both constant small `β₀` and uniformly small heterogeneous
   schedules `βMin ≤ β k ≤ βMax`).

No clustering axiom, polymer domination axiom, `HalfRateMatrixBound`, uniform-in-`(v, w)`
dense spectral gap, weak-coupling limit, physical-time scaling, continuum mass gap, or Clay
promotion is claimed or assumed here.

## Source attribution

- Wilson lattice gauge action and plaquette observable:
  K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974), 2445–2459,
  DOI: `10.1103/PhysRevD.10.2445`.
- Osterwalder–Schrader reflection positivity, transfer semigroup, and vacuum-orthogonal
  excitation sector:
  K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's functions*,
  Comm. Math. Phys. 31 (1973), 83–112, DOI: `10.1007/BF01645738`;
  Comm. Math. Phys. 42 (1975), 281–305, DOI: `10.1007/BF01608978`.
- Small-`β` cluster expansion and uniform-in-volume exponential decay:
  K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys.
  110 (1978), 440–471, DOI: `10.1016/0003-4916(78)90039-8`;
  T. Bałaban, *Renormalization Group Approach to Lattice Gauge Field Theories.
  II. Cluster Expansions*, Commun. Math. Phys. 116 (1988), 1–22,
  DOI: `10.1007/BF01239022`.
- All `SU3SpatialZeroBoxObservable`, spatial plaquette cover, finite-support cylinder
  clustering transport, and continuum matrix-element decay theorems below are DASHI
  formal derivations.
-/

namespace RequestProject.YangMills

open MeasureTheory
open ProbabilityTheory
open Filter
open scoped Topology
open scoped InnerProductSpace
open Classical

noncomputable section

section SpatialZeroBoxObservables

/-- Coordinate predicate for `t = 0` spatial links `(x, μ)` (`x 0 = 0` and `μ ≠ 0`)
on the 4D periodic torus of side `L`. -/
def isSU3SpatialZeroCoord (L : ℕ) (p : FourDimensionalTorusSite L × Fin 4) : Prop :=
  p.1 0 = 0 ∧ p.2 ≠ 0

/-- Every `t = 0` spatial link is strictly fixed pointwise by `su3SiteTimeReflectLinks L`. -/
theorem su3_spatialZeroCoord_fixed (L : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    {p : FourDimensionalTorusSite L × Fin 4} (hp : isSU3SpatialZeroCoord L p) :
    su3SiteTimeReflectLinks L links p.1 p.2 = links p.1 p.2 := by
  dsimp only [su3SiteTimeReflectLinks]
  rw [if_neg hp.2]
  have hsite : su3SiteTimeReflectSite L p.1 = p.1 := by
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp [su3SiteTimeReflectSite, hp.1]
    · simp [su3SiteTimeReflectSite, hρ]
  rw [hsite]

/-- Torus site `(τ, n₁, n₂, n₃)` built from Euclidean time `τ : ZMod L` and spatial
integer lattice vector `n : Fin 3 → ℤ`. -/
def su3SpatialTimeSite (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ) : FourDimensionalTorusSite L :=
  Fin.cons τ (fun j : Fin 3 => (n j : ZMod L))

/-- Torus site `(0, n₁, n₂, n₃)` in the `t = 0` hyperplane. -/
def su3SpatialZeroSite (L : ℕ) (n : Fin 3 → ℤ) : FourDimensionalTorusSite L :=
  su3SpatialTimeSite L 0 n

@[simp]
theorem su3SpatialTimeSite_zero (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ) :
    su3SpatialTimeSite L τ n 0 = τ := rfl

@[simp]
theorem su3SpatialTimeSite_succ (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ) (j : Fin 3) :
    su3SpatialTimeSite L τ n j.succ = (n j : ZMod L) := rfl

@[simp]
theorem su3SpatialZeroSite_zero (L : ℕ) (n : Fin 3 → ℤ) :
    su3SpatialZeroSite L n 0 = 0 := rfl

@[simp]
theorem su3SpatialZeroSite_succ (L : ℕ) (n : Fin 3 → ℤ) (j : Fin 3) :
    su3SpatialZeroSite L n j.succ = (n j : ZMod L) := rfl

theorem su3_fourDimensionalShift_spatialTimeSite_zero (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ) :
    fourDimensionalShift (su3SpatialTimeSite L τ n) 0 = su3SpatialTimeSite L (τ + 1) n := by
  ext ρ
  refine Fin.cases ?_ ?_ ρ
  · simp [fourDimensionalShift]
  · intro j
    simp [fourDimensionalShift]

theorem su3_update_zero_spatialTimeSite (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ) :
    Function.update (su3SpatialTimeSite L τ n) 0 (τ - 1) =
      su3SpatialTimeSite L (τ - 1) n := by
  ext ρ
  refine Fin.cases ?_ ?_ ρ
  · simp
  · intro j
    simp

theorem su3_fourDimensionalShift_spatialTimeSite_succ
    (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ) (j : Fin 3) :
    fourDimensionalShift (su3SpatialTimeSite L τ n) j.succ =
      su3SpatialTimeSite L τ (Function.update n j (n j + 1)) := by
  ext ρ
  refine Fin.cases ?_ ?_ ρ
  · simp [fourDimensionalShift, Fin.succ_ne_zero j |>.symm]
  · intro k
    by_cases hkj : k = j
    · subst hkj
      simp [fourDimensionalShift]
    · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
      simp [fourDimensionalShift, hne, hkj]

theorem su3_timeShiftLinks_iterate_apply (L t : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    (su3TimeShiftLinks L)^[t] links x μ =
      links (Function.update x 0 (x 0 + (t : ZMod L))) μ := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [su3TimeShiftLinks]
      rw [ih (fourDimensionalShift x 0)]
      have hsite :
          Function.update (fourDimensionalShift x 0) 0
              (fourDimensionalShift x 0 0 + (t : ZMod L)) =
            Function.update x 0 (x 0 + ((t + 1 : ℕ) : ZMod L)) := by
        ext ρ
        by_cases hρ : ρ = 0
        · subst hρ
          simp only [fourDimensionalShift, Function.update_self]
          push_cast
          ring
        · simp [fourDimensionalShift, hρ]
      rw [hsite]

theorem su3_timeShiftInvLinks_iterate_apply (L t : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    (su3TimeShiftInvLinks L)^[t] links x μ =
      links (Function.update x 0 (x 0 - (t : ZMod L))) μ := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [su3TimeShiftInvLinks]
      rw [ih (Function.update x 0 (x 0 - 1))]
      have hsite :
          Function.update (Function.update x 0 (x 0 - 1)) 0
              (Function.update x 0 (x 0 - 1) 0 - (t : ZMod L)) =
            Function.update x 0 (x 0 - ((t + 1 : ℕ) : ZMod L)) := by
        ext ρ
        by_cases hρ : ρ = 0
        · subst hρ
          simp only [Function.update_self]
          push_cast
          ring
        · simp [hρ]
      rw [hsite]

/-- Cutoff-uniform finite-support observable supported strictly on `t = 0` spatial links
`(su3SpatialZeroSite L n, j.succ)` with `n ∈ spatialBox : Finset (Fin 3 → ℤ)`.
Every such observable is automatically fixed by `su3SiteTimeReflectLinks L`. -/
structure SU3SpatialZeroBoxObservable where
  spatialBox : Finset (Fin 3 → ℤ)
  evalOnTorus : ∀ (L : ℕ), FourDimensionalGroupLinks SU3Matrix L → ℝ
  measurable : ∀ L : ℕ, Measurable (evalOnTorus L)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : ∀ (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L),
    |evalOnTorus L links| ≤ bound
  supported : ∀ (L : ℕ) [NeZero L],
    ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix L,
      (∀ n ∈ spatialBox, ∀ j : Fin 3,
        l₁ (su3SpatialZeroSite L n) j.succ = l₂ (su3SpatialZeroSite L n) j.succ) →
      evalOnTorus L l₁ = evalOnTorus L l₂

namespace SU3SpatialZeroBoxObservable

/-- Exact reflection-fixedness: every `SU3SpatialZeroBoxObservable` is fixed pointwise by
`su3SiteTimeReflectLinks L` on every torus side `L` (`NeZero L`). -/
theorem evalOnTorus_timeReflect (S : SU3SpatialZeroBoxObservable)
    (L : ℕ) [NeZero L] (links : FourDimensionalGroupLinks SU3Matrix L) :
    S.evalOnTorus L (su3SiteTimeReflectLinks L links) = S.evalOnTorus L links :=
  S.supported L _ _ fun n _ j =>
    @su3_spatialZeroCoord_fixed L links (su3SpatialZeroSite L n, j.succ)
      ⟨rfl, Fin.succ_ne_zero j⟩

/-- Embed any `t = 0` spatial-box observable into `SU3WindowObservable` with `radius = 0`. -/
def toSU3WindowObservable (S : SU3SpatialZeroBoxObservable) : SU3WindowObservable where
  radius := 0
  toFun := fun M links => S.evalOnTorus (2 * M) links
  measurable := fun M => S.measurable (2 * M)
  bound := S.bound
  bound_nonneg := S.bound_nonneg
  bounded := fun M links => S.bounded (2 * M) links
  supported := fun M _ _ l₁ l₂ hEq =>
    S.supported (2 * M) l₁ l₂ fun n _ j =>
      hEq (su3SpatialZeroSite (2 * M) n, j.succ)
        (Or.inr ⟨Fin.succ_ne_zero j, by simp⟩)

@[simp]
theorem toSU3WindowObservable_radius (S : SU3SpatialZeroBoxObservable) :
    S.toSU3WindowObservable.radius = 0 := rfl

/-- Constant observable in the `t = 0` spatial-box family. -/
def const (c : ℝ) : SU3SpatialZeroBoxObservable where
  spatialBox := ∅
  evalOnTorus := fun _ _ => c
  measurable := fun _ => measurable_const
  bound := |c|
  bound_nonneg := abs_nonneg c
  bounded := fun _ _ => le_rfl
  supported := fun _ _ _ _ _ => rfl

/-- Single `t = 0` spatial link observable `f (links (0, n) j.succ)`. -/
def singleLink (n : Fin 3 → ℤ) (j : Fin 3) (f : SU3Matrix → ℝ)
    (hfMeas : Measurable f) (C : ℝ) (hC0 : 0 ≤ C) (hCB : ∀ g, |f g| ≤ C) :
    SU3SpatialZeroBoxObservable where
  spatialBox := {n}
  evalOnTorus := fun L links => f (links (su3SpatialZeroSite L n) j.succ)
  measurable := fun L =>
    hfMeas.comp ((measurable_pi_apply j.succ).comp (measurable_pi_apply (su3SpatialZeroSite L n)))
  bound := C
  bound_nonneg := hC0
  bounded := fun L links => hCB _
  supported := fun L _ l₁ l₂ hEq => by
    rw [hEq n (Finset.mem_singleton_self n) j]

/-- Spatial plaquette `su3ClassCost` observable at `t = 0`, spatial site `n`, and spatial
directions `μ, ν : Fin 3`. -/
def spatialPlaquetteCost (n : Fin 3 → ℤ) (μ ν : Fin 3) :
    SU3SpatialZeroBoxObservable where
  spatialBox := {n, Function.update n μ (n μ + 1), Function.update n ν (n ν + 1)}
  evalOnTorus := fun L links =>
    su3ClassCost (fourDimensionalPlaquette links (su3SpatialZeroSite L n) μ.succ ν.succ)
  measurable := fun L => by
    refine su3_class_cost_measurable.comp ?_
    unfold fourDimensionalPlaquette
    have hlink (x : FourDimensionalTorusSite L) (ρ : Fin 4) :
        Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L => links x ρ) :=
      (measurable_pi_apply ρ).comp (measurable_pi_apply x)
    exact ((((hlink _ _).mul (hlink _ _)).mul (continuous_inv.measurable.comp (hlink _ _))).mul
      (continuous_inv.measurable.comp (hlink _ _)))
  bound := 2
  bound_nonneg := by norm_num
  bounded := fun L links => by
    have hb := su3_class_cost_bounds
      (fourDimensionalPlaquette links (su3SpatialZeroSite L n) μ.succ ν.succ)
    rw [abs_of_nonneg hb.1]
    exact hb.2
  supported := fun L _ l₁ l₂ hEq => by
    unfold fourDimensionalPlaquette
    have h1 : l₁ (su3SpatialZeroSite L n) μ.succ = l₂ (su3SpatialZeroSite L n) μ.succ :=
      hEq n (Finset.mem_insert_self _ _) μ
    have h2 :
        l₁ (fourDimensionalShift (su3SpatialZeroSite L n) μ.succ) ν.succ =
          l₂ (fourDimensionalShift (su3SpatialZeroSite L n) μ.succ) ν.succ := by
      change l₁ (fourDimensionalShift (su3SpatialTimeSite L 0 n) μ.succ) ν.succ =
        l₂ (fourDimensionalShift (su3SpatialTimeSite L 0 n) μ.succ) ν.succ
      rw [su3_fourDimensionalShift_spatialTimeSite_succ]
      exact hEq _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ν
    have h3 :
        l₁ (fourDimensionalShift (su3SpatialZeroSite L n) ν.succ) μ.succ =
          l₂ (fourDimensionalShift (su3SpatialZeroSite L n) ν.succ) μ.succ := by
      change l₁ (fourDimensionalShift (su3SpatialTimeSite L 0 n) ν.succ) μ.succ =
        l₂ (fourDimensionalShift (su3SpatialTimeSite L 0 n) ν.succ) μ.succ
      rw [su3_fourDimensionalShift_spatialTimeSite_succ]
      exact hEq _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) μ
    have h4 : l₁ (su3SpatialZeroSite L n) ν.succ = l₂ (su3SpatialZeroSite L n) ν.succ :=
      hEq n (Finset.mem_insert_self _ _) ν
    rw [h1, h2, h3, h4]

/-- Sum of two `t = 0` spatial-box observables. -/
def add (A B : SU3SpatialZeroBoxObservable) : SU3SpatialZeroBoxObservable where
  spatialBox := A.spatialBox ∪ B.spatialBox
  evalOnTorus := fun L links => A.evalOnTorus L links + B.evalOnTorus L links
  measurable := fun L => (A.measurable L).add (B.measurable L)
  bound := A.bound + B.bound
  bound_nonneg := add_nonneg A.bound_nonneg B.bound_nonneg
  bounded := fun L links =>
    (abs_add_le _ _).trans (add_le_add (A.bounded L links) (B.bounded L links))
  supported := fun L _ l₁ l₂ hEq => by
    have hA := A.supported L l₁ l₂ fun n hn j => hEq n (Finset.mem_union_left _ hn) j
    have hB := B.supported L l₁ l₂ fun n hn j => hEq n (Finset.mem_union_right _ hn) j
    rw [hA, hB]

/-- Scalar multiple of a `t = 0` spatial-box observable. -/
def smul (c : ℝ) (A : SU3SpatialZeroBoxObservable) : SU3SpatialZeroBoxObservable where
  spatialBox := A.spatialBox
  evalOnTorus := fun L links => c * A.evalOnTorus L links
  measurable := fun L => measurable_const.mul (A.measurable L)
  bound := |c| * A.bound
  bound_nonneg := mul_nonneg (abs_nonneg c) A.bound_nonneg
  bounded := fun L links => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (A.bounded L links) (abs_nonneg c)
  supported := fun L _ l₁ l₂ hEq => by
    rw [A.supported L l₁ l₂ hEq]

/-- Product of two `t = 0` spatial-box observables. -/
def mul (A B : SU3SpatialZeroBoxObservable) : SU3SpatialZeroBoxObservable where
  spatialBox := A.spatialBox ∪ B.spatialBox
  evalOnTorus := fun L links => A.evalOnTorus L links * B.evalOnTorus L links
  measurable := fun L => (A.measurable L).mul (B.measurable L)
  bound := A.bound * B.bound
  bound_nonneg := mul_nonneg A.bound_nonneg B.bound_nonneg
  bounded := fun L links => by
    rw [abs_mul]
    exact mul_le_mul (A.bounded L links) (B.bounded L links) (abs_nonneg _) A.bound_nonneg
  supported := fun L _ l₁ l₂ hEq => by
    have hA := A.supported L l₁ l₂ fun n hn j => hEq n (Finset.mem_union_left _ hn) j
    have hB := B.supported L l₁ l₂ fun n hn j => hEq n (Finset.mem_union_right _ hn) j
    rw [hA, hB]

/-- Bounded continuous composition of finitely many `t = 0` spatial-box observables. -/
def compBCF {m : ℕ} (f : Fin m → SU3SpatialZeroBoxObservable)
    (g : BoundedContinuousFunction (Fin m → ℝ) ℝ) : SU3SpatialZeroBoxObservable where
  spatialBox := Finset.univ.biUnion (fun i => (f i).spatialBox)
  evalOnTorus := fun L links => g (fun i => (f i).evalOnTorus L links)
  measurable := fun L =>
    g.continuous.measurable.comp (measurable_pi_lambda _ fun i => (f i).measurable L)
  bound := ‖g‖
  bound_nonneg := norm_nonneg g
  bounded := fun L links => g.norm_coe_le_norm _
  supported := fun L _ l₁ l₂ hEq => by
    congr 1
    funext i
    exact (f i).supported L l₁ l₂ fun n hn j =>
      hEq n (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hn⟩) j

end SU3SpatialZeroBoxObservable

section ReflectionContrastCounterexample

private def su3DiagNegMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![-1, -1, (1 : ℂ)]

private def su3DiagNeg : SU3Matrix :=
  ⟨su3DiagNegMatrix, by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su3DiagNegMatrix]
    · simp [su3DiagNegMatrix, Matrix.det_diagonal, Fin.prod_univ_three]⟩

/-- Explicit contrast witness: the `t = 0` temporal plaquette observable
`su3OriginTemporalPlaquetteWindowObs` is NOT fixed by `su3SiteTimeReflectLinks` (already
at torus side `2 * 2 = 4`), unlike `SU3SpatialZeroBoxObservable`. -/
theorem su3OriginTemporalPlaquette_not_timeReflect_fixed :
    ∃ links : FourDimensionalGroupLinks SU3Matrix (2 * 2),
      su3OriginTemporalPlaquetteWindowObs.toFun 2
          (su3SiteTimeReflectLinks (2 * 2) links) ≠
        su3OriginTemporalPlaquetteWindowObs.toFun 2 links := by
  let links : FourDimensionalGroupLinks SU3Matrix (2 * 2) :=
    fun x μ => if x = 0 ∧ μ = 0 then su3DiagNeg else 1
  refine ⟨links, ?_⟩
  have h01 : (fourDimensionalShift (0 : FourDimensionalTorusSite (2 * 2)) 1 :
      FourDimensionalTorusSite (2 * 2)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun x => x 1) h
    have hz : ((1 : ℕ) : ZMod (2 * 2)) ≠ 0 := by decide
    simp [fourDimensionalShift] at h1
    exact hz h1
  have hrefSite :
      Function.update (0 : FourDimensionalTorusSite (2 * 2)) 0
          (-((0 : FourDimensionalTorusSite (2 * 2)) 0) - 1) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x => x 0) h
    have hz : ((-1 : ℤ) : ZMod (2 * 2)) ≠ 0 := by decide
    simp only [Function.update_self, Pi.zero_apply, neg_zero, zero_sub] at h0
    exact hz h0
  have hrefSite1 :
      Function.update (fourDimensionalShift (0 : FourDimensionalTorusSite (2 * 2)) 1) 0
          (-((fourDimensionalShift (0 : FourDimensionalTorusSite (2 * 2)) 1) 0) - 1) ≠ 0 := by
    intro h
    have h1 := congrArg (fun x => x 1) h
    have hz : ((1 : ℕ) : ZMod (2 * 2)) ≠ 0 := by decide
    simp [fourDimensionalShift] at h1
    exact hz h1
  have hp_links :
      fourDimensionalPlaquette links 0 0 1 = su3DiagNeg := by
    dsimp [fourDimensionalPlaquette]
    have hl1 : links 0 0 = su3DiagNeg := if_pos ⟨rfl, rfl⟩
    have hl2 : links (fourDimensionalShift 0 0) 1 = 1 := if_neg (by decide)
    have hl3 : links (fourDimensionalShift 0 1) 0 = 1 := if_neg (fun h => h01 h.1)
    have hl4 : links 0 1 = 1 := if_neg (by decide)
    rw [hl1, hl2, hl3, hl4]
    group
  have hp_ref :
      fourDimensionalPlaquette (su3SiteTimeReflectLinks (2 * 2) links) 0 0 1 = 1 := by
    change (links (Function.update (0 : FourDimensionalTorusSite (2 * 2)) 0 (-0 - 1)) 0)⁻¹ *
        links (su3SiteTimeReflectSite (2 * 2) (fourDimensionalShift 0 0)) 1 *
        (links (Function.update (fourDimensionalShift (0 : FourDimensionalTorusSite (2 * 2)) 1) 0
          (-((fourDimensionalShift (0 : FourDimensionalTorusSite (2 * 2)) 1) 0) - 1)) 0)⁻¹⁻¹ *
        (links (su3SiteTimeReflectSite (2 * 2) 0) 1)⁻¹ = 1
    have hl1 : links (Function.update (0 : FourDimensionalTorusSite (2 * 2)) 0 (-0 - 1)) 0 = 1 :=
      if_neg (fun h => by apply hrefSite; simpa using h.1)
    have hl2 : links (su3SiteTimeReflectSite (2 * 2) (fourDimensionalShift 0 0)) 1 = 1 :=
      if_neg (by decide)
    have hl3 : links (Function.update (fourDimensionalShift (0 : FourDimensionalTorusSite (2 * 2)) 1) 0
        (-((fourDimensionalShift (0 : FourDimensionalTorusSite (2 * 2)) 1) 0) - 1)) 0 = 1 :=
      if_neg (fun h => hrefSite1 h.1)
    have hl4 : links (su3SiteTimeReflectSite (2 * 2) 0) 1 = 1 :=
      if_neg (by decide)
    rw [hl1, hl2, hl3, hl4]
    group
  dsimp [su3OriginTemporalPlaquetteWindowObs]
  rw [hp_links, hp_ref]
  have hcost1 : su3ClassCost (1 : SU3Matrix) = 0 := by
    unfold su3ClassCost
    have htr : ((1 : SU3Matrix).1).trace = (3 : ℂ) := by
      change (1 : Matrix (Fin 3) (Fin 3) ℂ).trace = 3
      simp [Matrix.trace]
    rw [htr]
    norm_num
  have hcostNeg : su3ClassCost su3DiagNeg = 4 / 3 := by
    unfold su3ClassCost su3DiagNeg su3DiagNegMatrix
    have htr : (Matrix.diagonal ![-1, -1, (1 : ℂ)]).trace = (-1 : ℂ) := by
      rw [Matrix.trace_diagonal, Fin.sum_univ_three]
      simp
    change 1 - ((Matrix.diagonal ![-1, -1, (1 : ℂ)]).trace).re / 3 = 4 / 3
    rw [htr]
    norm_num
  rw [hcost1, hcostNeg]
  norm_num

end ReflectionContrastCounterexample

end SpatialZeroBoxObservables

section FiniteSupportCutoffClustering

/-- Canonical spatial-plaquette pair covering all three spatial link directions
`(su3SpatialTimeSite L τ n, j.succ)` (`j : Fin 3`) at Euclidean time `τ : ZMod L`. -/
def su3SpatialTimePlaquettePair (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ) :
    Finset (NativePlaquetteIndex L) :=
  {(su3SpatialTimeSite L τ n, (1 : Fin 4), (2 : Fin 4)),
    (su3SpatialTimeSite L τ n, (2 : Fin 4), (3 : Fin 4))}

theorem su3SpatialTimePlaquettePair_subset (L : ℕ) [NeZero L] (τ : ZMod L) (n : Fin 3 → ℤ) :
    su3SpatialTimePlaquettePair L τ n ⊆ nativePlaquetteSet L := by
  intro p hp
  simp only [su3SpatialTimePlaquettePair, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by decide : (1 : Fin 4) < 2)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by decide : (2 : Fin 4) < 3)⟩

theorem su3SpatialTimePlaquettePair_time_eq (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ)
    {p : NativePlaquetteIndex L} (hp : p ∈ su3SpatialTimePlaquettePair L τ n) :
    p.1 0 = τ := by
  simp only [su3SpatialTimePlaquettePair, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> rfl

theorem su3SpatialTimePlaquettePair_covers_link (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ)
    (j : Fin 3) :
    (su3SpatialTimeSite L τ n, j.succ) ∈
      nativeReplicaLinkSupport (su3SpatialTimePlaquettePair L τ n) := by
  fin_cases j
  · refine Finset.mem_biUnion.mpr ⟨(su3SpatialTimeSite L τ n, 1, 2),
      Finset.mem_insert_self _ _, ?_⟩
    simp [nativePlaquetteSupport]
  · refine Finset.mem_biUnion.mpr ⟨(su3SpatialTimeSite L τ n, 1, 2),
      Finset.mem_insert_self _ _, ?_⟩
    simp [nativePlaquetteSupport]
  · refine Finset.mem_biUnion.mpr ⟨(su3SpatialTimeSite L τ n, 2, 3),
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
    simp [nativePlaquetteSupport]

theorem su3SpatialTimePlaquettePair_card_le (L : ℕ) (τ : ZMod L) (n : Fin 3 → ℤ) :
    (su3SpatialTimePlaquettePair L τ n).card ≤ 2 := by
  unfold su3SpatialTimePlaquettePair
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- Finite plaquette cover of `B : Finset (Fin 3 → ℤ)` at Euclidean time `τ : ZMod L`. -/
def su3SpatialBoxPlaquetteCover (L : ℕ) (τ : ZMod L) (B : Finset (Fin 3 → ℤ)) :
    Finset (NativePlaquetteIndex L) :=
  B.biUnion (su3SpatialTimePlaquettePair L τ)

theorem su3SpatialBoxPlaquetteCover_subset (L : ℕ) [NeZero L] (τ : ZMod L)
    (B : Finset (Fin 3 → ℤ)) :
    su3SpatialBoxPlaquetteCover L τ B ⊆ nativePlaquetteSet L := by
  intro p hp
  obtain ⟨n, _, hpn⟩ := Finset.mem_biUnion.mp hp
  exact su3SpatialTimePlaquettePair_subset L τ n hpn

theorem su3SpatialBoxPlaquetteCover_time_eq (L : ℕ) (τ : ZMod L) (B : Finset (Fin 3 → ℤ))
    {p : NativePlaquetteIndex L} (hp : p ∈ su3SpatialBoxPlaquetteCover L τ B) :
    p.1 0 = τ := by
  obtain ⟨n, _, hpn⟩ := Finset.mem_biUnion.mp hp
  exact su3SpatialTimePlaquettePair_time_eq L τ n hpn

theorem su3SpatialBoxPlaquetteCover_covers (L : ℕ) (τ : ZMod L) (B : Finset (Fin 3 → ℤ))
    {n : Fin 3 → ℤ} (hn : n ∈ B) (j : Fin 3) :
    (su3SpatialTimeSite L τ n, j.succ) ∈
      nativeReplicaLinkSupport (su3SpatialBoxPlaquetteCover L τ B) := by
  have hz := su3SpatialTimePlaquettePair_covers_link L τ n j
  obtain ⟨p, hpPair, hzp⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_biUnion.mpr ⟨n, hn, hpPair⟩, hzp⟩

theorem su3SpatialBoxPlaquetteCover_card_le (L : ℕ) (τ : ZMod L) (B : Finset (Fin 3 → ℤ)) :
    (su3SpatialBoxPlaquetteCover L τ B).card ≤ 2 * B.card := by
  unfold su3SpatialBoxPlaquetteCover
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ n ∈ B, (su3SpatialTimePlaquettePair L τ n).card ≤ ∑ _n ∈ B, 2 :=
      Finset.sum_le_sum fun n _ => su3SpatialTimePlaquettePair_card_le L τ n
    _ = 2 * B.card := by simp [Finset.sum_const, mul_comm]

/-- Finite set of `(baseIndex, time)` slots appearing in `v : SU3CylinderTestSpace`. -/
def su3CylinderSlotFinset (v : SU3CylinderTestSpace) : Finset (ℕ × ℕ) :=
  v.support.biUnion (fun u => Finset.univ.image u.slot)

/-- Maximum Euclidean time offset among slots of `v : SU3CylinderTestSpace`. -/
def su3CylinderMaxTime (v : SU3CylinderTestSpace) : ℕ :=
  (su3CylinderSlotFinset v).sup Prod.snd

theorem su3CylinderSlot_mem_finset {v : SU3CylinderTestSpace}
    {u : SU3TimeIndexedCylinderTest} (hu : u ∈ v.support) (i : Fin u.arity) :
    u.slot i ∈ su3CylinderSlotFinset v :=
  Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

theorem su3CylinderSlot_snd_le_maxTime {v : SU3CylinderTestSpace}
    {u : SU3TimeIndexedCylinderTest} (hu : u ∈ v.support) (i : Fin u.arity) :
    (u.slot i).2 ≤ su3CylinderMaxTime v :=
  Finset.le_sup (f := Prod.snd) (su3CylinderSlot_mem_finset hu i)

/-- Cutoff- and shift-independent plaquette cardinality upper bound for `v : SU3CylinderTestSpace`. -/
def su3CylinderPlaquetteCardBound
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v : SU3CylinderTestSpace) : ℕ :=
  1 + ∑ slot ∈ su3CylinderSlotFinset v, 2 * (Sfam slot.1).spatialBox.card

theorem su3CylinderPlaquetteCardBound_pos
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v : SU3CylinderTestSpace) :
    0 < su3CylinderPlaquetteCardBound Sfam v := by
  unfold su3CylinderPlaquetteCardBound
  omega

/-- Reflected finite plaquette cover for `v : SU3CylinderTestSpace` at cutoff `L = 2 * (s + 2)`,
supported strictly at Euclidean times `(-t : ZMod L)` with `t ≤ su3CylinderMaxTime v`. -/
def su3CylinderRefPlaquetteCover
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v : SU3CylinderTestSpace) (L : ℕ) :
    Finset (NativePlaquetteIndex L) :=
  insert ((0 : FourDimensionalTorusSite L), (1 : Fin 4), (2 : Fin 4))
    ((su3CylinderSlotFinset v).biUnion fun slot =>
      su3SpatialBoxPlaquetteCover L (-(slot.2 : ZMod L)) (Sfam slot.1).spatialBox)

/-- Positive-time shifted finite plaquette cover for `w` shifted by `shift : ℕ` at torus side
`L`, supported strictly at Euclidean times `(t + shift : ZMod L)` with `t ≤ su3CylinderMaxTime w`. -/
def su3CylinderPosShiftPlaquetteCover
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (w : SU3CylinderTestSpace) (L shift : ℕ) :
    Finset (NativePlaquetteIndex L) :=
  insert (su3SpatialTimeSite L (shift : ZMod L) 0, (1 : Fin 4), (2 : Fin 4))
    ((su3CylinderSlotFinset w).biUnion fun slot =>
      su3SpatialBoxPlaquetteCover L (((slot.2 + shift : ℕ) : ZMod L)) (Sfam slot.1).spatialBox)

theorem su3CylinderRefPlaquetteCover_subset
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v : SU3CylinderTestSpace)
    (L : ℕ) [NeZero L] :
    su3CylinderRefPlaquetteCover Sfam v L ⊆ nativePlaquetteSet L := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by decide : (1 : Fin 4) < 2)⟩
  · obtain ⟨slot, _, hps⟩ := Finset.mem_biUnion.mp hp'
    exact su3SpatialBoxPlaquetteCover_subset L (-(slot.2 : ZMod L)) (Sfam slot.1).spatialBox hps

theorem su3CylinderPosShiftPlaquetteCover_subset
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (w : SU3CylinderTestSpace)
    (L shift : ℕ) [NeZero L] :
    su3CylinderPosShiftPlaquetteCover Sfam w L shift ⊆ nativePlaquetteSet L := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by decide : (1 : Fin 4) < 2)⟩
  · obtain ⟨slot, _, hps⟩ := Finset.mem_biUnion.mp hp'
    exact su3SpatialBoxPlaquetteCover_subset L (((slot.2 + shift : ℕ) : ZMod L))
      (Sfam slot.1).spatialBox hps

theorem su3CylinderRefPlaquetteCover_card_le
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v : SU3CylinderTestSpace) (L : ℕ) :
    (su3CylinderRefPlaquetteCover Sfam v L).card ≤ su3CylinderPlaquetteCardBound Sfam v := by
  unfold su3CylinderRefPlaquetteCover su3CylinderPlaquetteCardBound
  refine (Finset.card_insert_le _ _).trans ?_
  rw [Nat.add_comm]
  refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) 1
  exact Finset.sum_le_sum fun slot _ =>
    su3SpatialBoxPlaquetteCover_card_le L (-(slot.2 : ZMod L)) (Sfam slot.1).spatialBox

theorem su3CylinderPosShiftPlaquetteCover_card_le
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (w : SU3CylinderTestSpace) (L shift : ℕ) :
    (su3CylinderPosShiftPlaquetteCover Sfam w L shift).card ≤
      su3CylinderPlaquetteCardBound Sfam w := by
  unfold su3CylinderPosShiftPlaquetteCover su3CylinderPlaquetteCardBound
  refine (Finset.card_insert_le _ _).trans ?_
  rw [Nat.add_comm]
  refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) 1
  exact Finset.sum_le_sum fun slot _ =>
    su3SpatialBoxPlaquetteCover_card_le L (((slot.2 + shift : ℕ) : ZMod L)) (Sfam slot.1).spatialBox

theorem su3CylinderRefPlaquetteCover_time
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v : SU3CylinderTestSpace) (L : ℕ)
    {p : NativePlaquetteIndex L} (hp : p ∈ su3CylinderRefPlaquetteCover Sfam v L) :
    ∃ t : ℕ, t ≤ su3CylinderMaxTime v ∧ p.1 0 = -(t : ZMod L) := by
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact ⟨0, Nat.zero_le _, by simp⟩
  · obtain ⟨slot, hslot, hps⟩ := Finset.mem_biUnion.mp hp'
    refine ⟨slot.2, Finset.le_sup (f := Prod.snd) hslot, ?_⟩
    exact su3SpatialBoxPlaquetteCover_time_eq L _ _ hps

theorem su3CylinderPosShiftPlaquetteCover_time
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (w : SU3CylinderTestSpace) (L shift : ℕ)
    {q : NativePlaquetteIndex L} (hq : q ∈ su3CylinderPosShiftPlaquetteCover Sfam w L shift) :
    ∃ t' : ℕ, t' ≤ su3CylinderMaxTime w ∧ q.1 0 = ((t' + shift : ℕ) : ZMod L) := by
  rcases Finset.mem_insert.mp hq with rfl | hq'
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp
  · obtain ⟨slot, hslot, hqs⟩ := Finset.mem_biUnion.mp hq'
    refine ⟨slot.2, Finset.le_sup (f := Prod.snd) hslot, ?_⟩
    exact su3SpatialBoxPlaquetteCover_time_eq L _ _ hqs

theorem su3Cylinder_plaquetteCovers_timeDistance
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v w : SU3CylinderTestSpace)
    (s shift : ℕ) (hs : su3CylinderMaxTime v + su3CylinderMaxTime w + shift ≤ s + 2)
    {p q : NativePlaquetteIndex (2 * (s + 2))}
    (hp : p ∈ su3CylinderRefPlaquetteCover Sfam v (2 * (s + 2)))
    (hq : q ∈ su3CylinderPosShiftPlaquetteCover Sfam w (2 * (s + 2)) shift) :
    shift ≤ nativePeriodicTimeDistance (2 * (s + 2)) (ZMod.val (q.1 0 - p.1 0)) := by
  let L : ℕ := 2 * (s + 2)
  have hL : 0 < L := by omega
  obtain ⟨t, ht, hpt⟩ := su3CylinderRefPlaquetteCover_time Sfam v L hp
  obtain ⟨t', ht', hqt⟩ := su3CylinderPosShiftPlaquetteCover_time Sfam w L shift hq
  have hsub : q.1 0 - p.1 0 = ((t' + shift + t : ℕ) : ZMod L) := by
    rw [hqt, hpt, sub_neg_eq_add]
    push_cast
    ring
  have hbound : 2 * (t' + shift + t) ≤ L := by
    dsimp [L]; omega
  have hlt : t' + shift + t < L := by omega
  rw [hsub, ZMod.val_natCast_of_lt hlt, nativePeriodicTimeDistance_eq_of_two_mul_le hL hbound]
  omega

/-- Supportedness of the reflected positive-half cutoff observable for `v` on
`su3CylinderRefPlaquetteCover Sfam v (2 * (s + 2))`. -/
theorem su3CylinderCutoffRef_supported
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v : SU3CylinderTestSpace) (s : ℕ)
    (hs : su3CylinderMaxTime v ≤ s + 2) :
    let L : ℕ := 2 * (s + 2)
    let rawPos := su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)
    ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix L,
      (∀ z ∈ nativeReplicaLinkSupport (su3CylinderRefPlaquetteCover Sfam v L),
        l₁ z.1 z.2 = l₂ z.1 z.2) →
      (su3CylinderCutoffPosHalfObs rawPos v s).toFun (su3SiteTimeReflectLinks L l₁) =
        (su3CylinderCutoffPosHalfObs rawPos v s).toFun (su3SiteTimeReflectLinks L l₂) := by
  dsimp only
  let L : ℕ := 2 * (s + 2)
  let rawPos := su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)
  intro l₁ l₂ hEq
  unfold su3CylinderCutoffPosHalfObs Finsupp.sum
  refine Finset.sum_congr rfl fun u hu => ?_
  refine congrArg (v u * ·) (congrArg u.fn (funext fun i => congrArg Real.tanh ?_))
  let a := (u.slot i).1
  let t := (u.slot i).2
  have ht : t + (Sfam a).toSU3WindowObservable.radius ≤ s + 2 := by
    change t + 0 ≤ s + 2
    exact (Nat.add_zero t).symm ▸ (su3CylinderSlot_snd_le_maxTime hu i).trans hs
  rw [su3ShiftCoherentRawPos_eq_shift _ s a t ht (su3SiteTimeReflectLinks L l₁),
    su3ShiftCoherentRawPos_eq_shift _ s a t ht (su3SiteTimeReflectLinks L l₂),
    su3TimeShiftLinks_iterate_timeReflect_intertwine L t l₁,
    su3TimeShiftLinks_iterate_timeReflect_intertwine L t l₂]
  change (Sfam a).evalOnTorus L (su3SiteTimeReflectLinks L ((su3TimeShiftInvLinks L)^[t] l₁)) =
    (Sfam a).evalOnTorus L (su3SiteTimeReflectLinks L ((su3TimeShiftInvLinks L)^[t] l₂))
  rw [(Sfam a).evalOnTorus_timeReflect L ((su3TimeShiftInvLinks L)^[t] l₁),
    (Sfam a).evalOnTorus_timeReflect L ((su3TimeShiftInvLinks L)^[t] l₂)]
  refine (Sfam a).supported L _ _ fun n hn j => ?_
  rw [su3_timeShiftInvLinks_iterate_apply, su3_timeShiftInvLinks_iterate_apply]
  have hcov :
      (su3SpatialTimeSite L (-(t : ZMod L)) n, j.succ) ∈
        nativeReplicaLinkSupport (su3CylinderRefPlaquetteCover Sfam v L) := by
    have hz := su3SpatialBoxPlaquetteCover_covers L (-(t : ZMod L)) (Sfam a).spatialBox hn j
    obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u.slot i, su3CylinderSlot_mem_finset hu i, hp⟩),
        hzp⟩
  have heqSite :
      Function.update (su3SpatialZeroSite L n) 0 (su3SpatialZeroSite L n 0 - (t : ZMod L)) =
        su3SpatialTimeSite L (-(t : ZMod L)) n := by
    ext ρ
    refine Fin.cases ?_ ?_ ρ
    · simp
    · intro k; simp [su3SpatialZeroSite]
  rw [heqSite]
  exact hEq _ hcov

private theorem su3CylinderShift_pow_eq_iterate (m : ℕ) (w : SU3CylinderTestSpace) :
    (su3CylinderShift ^ m) w = su3CylinderShift^[m] w := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg su3CylinderShift ih

private theorem su3TimeIndexedShift_iterate_tanh_eq
    (base : ℕ → SU3WindowObservable) (s m : ℕ)
    (u : SU3TimeIndexedCylinderTest)
    (hm : ∀ i : Fin u.arity, (u.slot i).2 + m + (base (u.slot i).1).radius ≤ s + 2)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * (s + 2))) :
    (su3TimeIndexedShift^[m] u).fn
        (fun i => Real.tanh ((su3ShiftCoherentRawPos base s
          (Nat.pair ((su3TimeIndexedShift^[m] u).slot i).1
            ((su3TimeIndexedShift^[m] u).slot i).2)).toFun links)) =
      u.fn
        (fun i => Real.tanh ((su3ShiftCoherentRawPos base s
          (Nat.pair (u.slot i).1 (u.slot i).2)).toFun
            ((su3TimeShiftLinks (2 * (s + 2)))^[m] links))) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply]
      have hm1 : ∀ i : Fin (su3TimeIndexedShift u).arity,
          ((su3TimeIndexedShift u).slot i).2 + m +
            (base ((su3TimeIndexedShift u).slot i).1).radius ≤ s + 2 := fun i => by
        dsimp only [su3TimeIndexedShift]
        have h0 := hm i
        omega
      rw [ih (su3TimeIndexedShift u) hm1]
      dsimp only [su3TimeIndexedShift]
      congr 1
      funext i
      congr 1
      rw [Function.iterate_succ_apply']
      exact su3ShiftCoherentRawPos_step base s (u.slot i).1 (u.slot i).2
        (by have h0 := hm i; omega) ((su3TimeShiftLinks (2 * (s + 2)))^[m] links)

private theorem su3CylinderCutoffPosHalfObs_shift_iterate
    (base : ℕ → SU3WindowObservable)
    (w : SU3CylinderTestSpace) (s m : ℕ)
    (hm : ∀ u ∈ w.support, ∀ i : Fin u.arity,
      (u.slot i).2 + m + (base (u.slot i).1).radius ≤ s + 2)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * (s + 2))) :
    (su3CylinderCutoffPosHalfObs (su3ShiftCoherentRawPos base)
        ((su3CylinderShift ^ m) w) s).toFun links =
      (su3CylinderCutoffPosHalfObs (su3ShiftCoherentRawPos base) w s).toFun
        ((su3TimeShiftLinks (2 * (s + 2)))^[m] links) := by
  rw [su3CylinderShift_pow_eq_iterate, su3CylinderShift_iterate]
  dsimp only [su3CylinderCutoffPosHalfObs]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun u hu => ?_
  exact congrArg (w u * ·) (su3TimeIndexedShift_iterate_tanh_eq base s m u (hm u hu) links)

theorem su3CylinderCutoffPosHalfObs_shift_abs_le
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (w : SU3CylinderTestSpace) (s m : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * (s + 2))) :
    |(su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ m) w) s).toFun links| ≤
      su3CylinderBound w := by
  have hshift : (su3CylinderShift ^ m) w = su3CylinderShift^[m] w := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', Function.iterate_succ_apply']
        exact congrArg su3CylinderShift ih
  rw [hshift, su3CylinderShift_iterate]
  dsimp only [su3CylinderCutoffPosHalfObs]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  unfold su3CylinderBound Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hfn := (su3TimeIndexedShift^[m] u).fn.norm_coe_le_norm
    (fun i => Real.tanh ((rawPos s
      (Nat.pair ((su3TimeIndexedShift^[m] u).slot i).1
        ((su3TimeIndexedShift^[m] u).slot i).2)).toFun links))
  rw [su3TimeIndexedShift_iterate_norm] at hfn
  exact hfn

/-- Supportedness of the shifted positive-half cutoff observable for `(su3CylinderShift ^ shift) w`
on `su3CylinderPosShiftPlaquetteCover Sfam w (2 * (s + 2)) shift`. -/
theorem su3CylinderCutoffPosShift_supported
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (w : SU3CylinderTestSpace) (s shift : ℕ)
    (hs : su3CylinderMaxTime w + shift ≤ s + 2) :
    let L : ℕ := 2 * (s + 2)
    let rawPos := su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)
    ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix L,
      (∀ z ∈ nativeReplicaLinkSupport (su3CylinderPosShiftPlaquetteCover Sfam w L shift),
        l₁ z.1 z.2 = l₂ z.1 z.2) →
      (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s).toFun l₁ =
        (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s).toFun l₂ := by
  dsimp only
  let L : ℕ := 2 * (s + 2)
  let base := fun a => (Sfam a).toSU3WindowObservable
  let rawPos := su3ShiftCoherentRawPos base
  have hm : ∀ u ∈ w.support, ∀ i : Fin u.arity,
      (u.slot i).2 + shift + (base (u.slot i).1).radius ≤ s + 2 := fun u hu i => by
    change (u.slot i).2 + shift + 0 ≤ s + 2
    exact (Nat.add_zero _).symm ▸ (Nat.add_le_add_right (su3CylinderSlot_snd_le_maxTime hu i) shift).trans hs
  intro l₁ l₂ hEq
  rw [su3CylinderCutoffPosHalfObs_shift_iterate base w s shift hm l₁,
    su3CylinderCutoffPosHalfObs_shift_iterate base w s shift hm l₂]
  unfold su3CylinderCutoffPosHalfObs Finsupp.sum
  refine Finset.sum_congr rfl fun u hu => ?_
  refine congrArg (w u * ·) (congrArg u.fn (funext fun i => congrArg Real.tanh ?_))
  let a := (u.slot i).1
  let t := (u.slot i).2
  have ht0 : t + (base a).radius ≤ s + 2 := by
    change t + 0 ≤ s + 2
    have h1 := hm u hu i
    change t + shift + 0 ≤ s + 2 at h1
    omega
  rw [su3ShiftCoherentRawPos_eq_shift base s a t ht0 ((su3TimeShiftLinks L)^[shift] l₁),
    su3ShiftCoherentRawPos_eq_shift base s a t ht0 ((su3TimeShiftLinks L)^[shift] l₂),
    ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  change (Sfam a).evalOnTorus L ((su3TimeShiftLinks L)^[t + shift] l₁) =
    (Sfam a).evalOnTorus L ((su3TimeShiftLinks L)^[t + shift] l₂)
  refine (Sfam a).supported L _ _ fun n hn j => ?_
  rw [su3_timeShiftLinks_iterate_apply, su3_timeShiftLinks_iterate_apply]
  have heqSite :
      Function.update (su3SpatialZeroSite L n) 0
          (su3SpatialZeroSite L n 0 + ((t + shift : ℕ) : ZMod L)) =
        su3SpatialTimeSite L ((t + shift : ℕ) : ZMod L) n := by
    ext ρ
    refine Fin.cases ?_ ?_ ρ
    · simp [su3SpatialZeroSite]
    · intro k; simp [su3SpatialZeroSite]
  have hcov :
      (su3SpatialTimeSite L ((t + shift : ℕ) : ZMod L) n, j.succ) ∈
        nativeReplicaLinkSupport (su3CylinderPosShiftPlaquetteCover Sfam w L shift) := by
    have hz := su3SpatialBoxPlaquetteCover_covers L ((t + shift : ℕ) : ZMod L) (Sfam a).spatialBox hn j
    obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u.slot i, su3CylinderSlot_mem_finset hu i, hp⟩),
        hzp⟩
  rw [heqSite]
  exact hEq _ hcov

/-- Cutoff-uniform amplitude for finite-support `SU3SpatialZeroBoxObservable` cylinder matrix
elements at small coupling `β`. -/
def su3CylinderClusteringAmplitude
    (β : ℝ) (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v w : SU3CylinderTestSpace) : ℝ :=
  CompactGroupWilsonModel.compactGroupFiniteSupportAmplitude β
    (su3CylinderBound v) (su3CylinderBound w)
    (su3CylinderPlaquetteCardBound Sfam v)
    (su3CylinderPlaquetteCardBound Sfam w)
    (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w)

theorem su3CylinderClusteringAmplitude_nonneg
    {β : ℝ} (hβ : 0 < β) (hsmall : su3SmallBetaRatio β ≤ 1 / 5)
    (Sfam : ℕ → SU3SpatialZeroBoxObservable) (v w : SU3CylinderTestSpace) :
    0 ≤ su3CylinderClusteringAmplitude β Sfam v w :=
  CompactGroupWilsonModel.compactGroupFiniteSupportAmplitude_nonneg hβ hsmall
    (su3CylinderBound_nonneg v) (su3CylinderBound_nonneg w) _ _ _

/-- Cutoff finite-torus exponential clustering for arbitrary `SU3CylinderTestSpace` observables
built from any `Sfam : ℕ → SU3SpatialZeroBoxObservable` under `su3FiniteWilsonProbability`,
with amplitude and decay rate independent of `(s, shift)`. -/
theorem su3_spatialBox_cylinder_cutoff_small_beta_clustering
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β : ℝ) (hβ : 0 < β) (hsmall : su3SmallBetaRatio β ≤ 1 / 5)
    (v w : SU3CylinderTestSpace) (s shift : ℕ)
    (hs : su3CylinderMaxTime v + su3CylinderMaxTime w + shift ≤ s + 2) :
    let L : ℕ := 2 * (s + 2)
    let rawPos := su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)
    let F : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
      fun links => (su3CylinderCutoffPosHalfObs rawPos v s).toFun (su3SiteTimeReflectLinks L links)
    let G : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
      fun links => (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s).toFun links
    let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
      ((su3FiniteWilsonProbability L β hβ.le :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))
    |(∫ links, F links * G links ∂μ) - (∫ links, F links ∂μ) * (∫ links, G links ∂μ)| ≤
      su3CylinderClusteringAmplitude β Sfam v w *
        Real.exp (-su3SmallBetaMassRate β * (shift : ℝ)) := by
  dsimp only
  let L : ℕ := 2 * (s + 2)
  let rawPos := su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)
  let F : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => (su3CylinderCutoffPosHalfObs rawPos v s).toFun (su3SiteTimeReflectLinks L links)
  let G : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s).toFun links
  let PF := su3CylinderRefPlaquetteCover Sfam v L
  let PG := su3CylinderPosShiftPlaquetteCover Sfam w L shift
  have hFm : Measurable F :=
    (su3CylinderCutoffPosHalfObs rawPos v s).measurable.comp (su3SiteTimeReflectLinks_measurable L)
  have hGm : Measurable G :=
    (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s).measurable
  have hFB : ∀ u, |F u| ≤ su3CylinderBound v := fun u => by
    simpa [F, su3CylinderShift] using
      su3CylinderCutoffPosHalfObs_shift_abs_le rawPos v s 0 (su3SiteTimeReflectLinks L u)
  have hGB : ∀ u, |G u| ≤ su3CylinderBound w := fun u =>
    su3CylinderCutoffPosHalfObs_shift_abs_le rawPos w s shift u
  have hFsupp := su3CylinderCutoffRef_supported Sfam v s (by omega)
  have hGsupp := su3CylinderCutoffPosShift_supported Sfam w s shift (by omega)
  have hd : ∀ p ∈ PF, ∀ q ∈ PG,
      shift ≤ nativePeriodicTimeDistance L (ZMod.val (q.1 0 - p.1 0)) := fun p hp q hq =>
    su3Cylinder_plaquetteCovers_timeDistance Sfam v w s shift hs hp hq
  have hcov := su3WilsonModel.compactGroup_finite_support_small_beta_clustering β hβ hsmall F G
    hFm hGm (su3CylinderBound_nonneg v) (su3CylinderBound_nonneg w) hFB hGB PF PG
    (su3CylinderRefPlaquetteCover_subset Sfam v L)
    (su3CylinderPosShiftPlaquetteCover_subset Sfam w L shift)
    hFsupp hGsupp shift hd
  have heqCov :
      su3WilsonModel.funCovariance L β hβ.le F G =
        (∫ links, F links * G links ∂((su3FiniteWilsonProbability L β hβ.le :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L))) -
          (∫ links, F links ∂((su3FiniteWilsonProbability L β hβ.le :
              ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
            Measure (FourDimensionalGroupLinks SU3Matrix L))) *
          (∫ links, G links ∂((su3FiniteWilsonProbability L β hβ.le :
              ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
            Measure (FourDimensionalGroupLinks SU3Matrix L))) := by
    unfold CompactGroupWilsonModel.funCovariance
    rw [su3WilsonModel_gibbs_eq_su3FiniteWilsonProbability L β hβ.le]
    rfl
  rw [← heqCov]
  have hamp :
      CompactGroupWilsonModel.compactGroupFiniteSupportAmplitude β
          (su3CylinderBound v) (su3CylinderBound w) PF.card PG.card (PF ∪ PG).card ≤
        su3CylinderClusteringAmplitude β Sfam v w := by
    refine CompactGroupWilsonModel.compactGroupFiniteSupportAmplitude_mono hβ hsmall
      (su3CylinderBound_nonneg v) (su3CylinderBound_nonneg w)
      (su3CylinderRefPlaquetteCover_card_le Sfam v L)
      (su3CylinderPosShiftPlaquetteCover_card_le Sfam w L shift)
      ((Finset.card_union_le PF PG).trans
        (Nat.add_le_add
          (su3CylinderRefPlaquetteCover_card_le Sfam v L)
          (su3CylinderPosShiftPlaquetteCover_card_le Sfam w L shift)))
  have hexp0 : 0 ≤ Real.exp (-su3SmallBetaMassRate β * (shift : ℝ)) := (Real.exp_pos _).le
  exact hcov.trans (mul_le_mul_of_nonneg_right hamp hexp0)

end FiniteSupportCutoffClustering

section ContinuumExcitationClustering

/-- Helper: cutoff Gram pairing `(su3SiteHyperplaneOSGramData ...).gram (Pos (shift w)) (Pos v)`
equals the covariance integral plus the product of single-observable expectations (using
`su3_wilson_gibbs_timeShift_expectation_invariant` so the `w` expectation is shift-invariant). -/
private theorem su3_cutoff_centered_gram_eq_covariance
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β : ℝ) (hβ : 0 ≤ β) (v w : SU3CylinderTestSpace) (s shift : ℕ)
    (hs : su3CylinderMaxTime w + shift ≤ s + 2) :
    let L : ℕ := 2 * (s + 2)
    let rawPos := su3ShiftCoherentRawPos (fun a => (Sfam a).toSU3WindowObservable)
    let F : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
      fun links => (su3CylinderCutoffPosHalfObs rawPos v s).toFun (su3SiteTimeReflectLinks L links)
    let G : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
      fun links => (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s).toFun links
    let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
      ((su3FiniteWilsonProbability L β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))
    (su3SiteHyperplaneOSGramData (s + 2) β hβ).gram
        (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s)
        (su3CylinderCutoffPosHalfObs rawPos v s) -
      (su3SiteHyperplaneOSGramData (s + 2) β hβ).gram
        (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s)
        (su3CylinderCutoffPosHalfObs rawPos v s) *
      (su3SiteHyperplaneOSGramData (s + 2) β hβ).gram
        (su3CylinderCutoffPosHalfObs rawPos w s)
        (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s) =
    (∫ links, F links * G links ∂μ) - (∫ links, F links ∂μ) * (∫ links, G links ∂μ) := by
  dsimp only
  let L : ℕ := 2 * (s + 2)
  let base := fun a => (Sfam a).toSU3WindowObservable
  let rawPos := su3ShiftCoherentRawPos base
  let F : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => (su3CylinderCutoffPosHalfObs rawPos v s).toFun (su3SiteTimeReflectLinks L links)
  let G : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s).toFun links
  let G0 : FourDimensionalGroupLinks SU3Matrix L → ℝ :=
    fun links => (su3CylinderCutoffPosHalfObs rawPos w s).toFun links
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    ((su3FiniteWilsonProbability L β hβ :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
  have hunit : ∀ links, (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s).toFun links = 1 := by
    intro links
    simp [su3CylinderCutoffPosHalfObs, su3ConstantUnitVec, su3ConstantUnitTest]
  have hFG :
      (su3SiteHyperplaneOSGramData (s + 2) β hβ).gram
          (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ shift) w) s)
          (su3CylinderCutoffPosHalfObs rawPos v s) =
        ∫ links, F links * G links ∂μ := by
    change (∫ links, G links * F links ∂μ) = ∫ links, F links * G links ∂μ
    congr 1; funext links; ring
  have hFv :
      (su3SiteHyperplaneOSGramData (s + 2) β hβ).gram
          (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s)
          (su3CylinderCutoffPosHalfObs rawPos v s) =
        ∫ links, F links ∂μ := by
    change (∫ links,
      (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s).toFun links * F links ∂μ) =
      ∫ links, F links ∂μ
    congr 1; funext links; rw [hunit links, one_mul]
  have hGw0 :
      (su3SiteHyperplaneOSGramData (s + 2) β hβ).gram
          (su3CylinderCutoffPosHalfObs rawPos w s)
          (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s) =
        ∫ links, G0 links ∂μ := by
    change (∫ links, G0 links *
      (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s).toFun
        (su3SiteTimeReflectLinks L links) ∂μ) =
      ∫ links, G0 links ∂μ
    congr 1; funext links; rw [hunit _, mul_one]
  have hGshift : (∫ links, G links ∂μ) = ∫ links, G0 links ∂μ := by
    have hm : ∀ u ∈ w.support, ∀ i : Fin u.arity,
        (u.slot i).2 + shift + (base (u.slot i).1).radius ≤ s + 2 := fun u hu i => by
      change (u.slot i).2 + shift + 0 ≤ s + 2
      exact (Nat.add_zero _).symm ▸
        (Nat.add_le_add_right (su3CylinderSlot_snd_le_maxTime hu i) shift).trans hs
    have hpt : G = fun links => G0 ((su3TimeShiftLinks L)^[shift] links) := by
      funext links
      exact su3CylinderCutoffPosHalfObs_shift_iterate base w s shift hm links
    rw [hpt]
    clear hpt hm hFG hFv hGw0 hs
    induction shift with
    | zero => simp
    | succ m ihm =>
        rw [← ihm]
        have hstep := su3_wilson_gibbs_timeShift_expectation_invariant L β hβ
          (fun links => G0 ((su3TimeShiftLinks L)^[m] links))
        simpa only [Function.iterate_succ_apply] using hstep
  rw [hFG, hFv, hGw0, hGshift]

/-- **Per-pair exponential decay of centered even-semigroup matrix elements on the literal
continuum `SU(3)` OS Hilbert space** for constant small `β₀ > 0` (`su3SmallBetaRatio β₀ ≤ 1 / 5`)
and any `t = 0` spatial-box observable family `Sfam : ℕ → SU3SpatialZeroBoxObservable`.

Note: the prefactor `su3CylinderClusteringAmplitude β₀ Sfam v w` depends on `(β₀, Sfam, v, w)`.
Uniform `(v, w)`-independent decay over all `SU3CylinderTestSpace`, weak-coupling continuum
scaling, physical-time gap, and Clay promotion remain open and unassumed. -/
theorem su3_continuum_centered_even_excitation_decay
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β₀ : ℝ) (hβ₀ : 0 < β₀) (hsmall : su3SmallBetaRatio β₀ ≤ 1 / 5)
    (v w : SU3CylinderTestSpace) (T : ℕ) :
    let β : ℕ → ℝ := fun _ => β₀
    let hβ : ∀ k, 0 ≤ β k := fun _ => hβ₀.le
    let base : ℕ → SU3WindowObservable := fun a => (Sfam a).toSU3WindowObservable
    let rawPos := su3ShiftCoherentRawPos base
    let data := su3HeterogeneousContinuumOSGramData β hβ rawPos
    let Ω := su3ContinuumVacuum β hβ rawPos
    let hNorm := su3ContinuumVacuum_normalized β hβ rawPos
    |⟪data.centeredRawVector Ω hNorm v,
        su3ContinuumEvenExcitationSemigroup β hβ base T
          (data.centeredRawVector Ω hNorm w)⟫_ℝ| ≤
      su3CylinderClusteringAmplitude β₀ Sfam v w *
        Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) := by
  dsimp only
  let β : ℕ → ℝ := fun _ => β₀
  let hβ : ∀ k, 0 ≤ β k := fun _ => hβ₀.le
  let base : ℕ → SU3WindowObservable := fun a => (Sfam a).toSU3WindowObservable
  let rawPos := su3ShiftCoherentRawPos base
  let data := su3HeterogeneousContinuumOSGramData β hβ rawPos
  let Ω := su3ContinuumVacuum β hβ rawPos
  let hNorm := su3ContinuumVacuum_normalized β hβ rawPos
  have hcorr := su3_continuum_centered_even_correlation β hβ base T v w
  have hTmat :
      ⟪data.rawVector v, su3ContinuumEvenSemigroup β hβ base T (data.rawVector w)⟫_ℝ =
        data.gram v ((su3CylinderShift ^ (2 * T)) w) := by
    change ⟪UniformSpace.Completion.coe' (Submodule.Quotient.mk v : data.PreHilbert),
        data.hilbertTranslation (su3CylinderShift ^ (2 * T))
          (su3_shift_coherent_continuum_contraction β hβ base (2 * T))
          (UniformSpace.Completion.coe' (Submodule.Quotient.mk w : data.PreHilbert))⟫_ℝ = _
    rw [data.hilbertTranslation_coe, UniformSpace.Completion.inner_coe]
    rfl
  have hvexp :
      (∫ x : ℕ → ℝ, su3CylinderPosEval v x
          ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos)) =
        data.gram v su3ConstantUnitVec := by
    rw [← su3ContinuumOSGram_constantUnitVec_left β hβ rawPos v]
    exact (su3_heterogeneous_continuum_os_gram_symm β hβ rawPos).eq _ _
  have hwexp :
      (∫ x : ℕ → ℝ, su3CylinderPosEval w x
          ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos)) =
        data.gram su3ConstantUnitVec w :=
    (su3ContinuumOSGram_constantUnitVec_left β hβ rawPos w).symm
  have hEqLim :
      ⟪data.centeredRawVector Ω hNorm v,
          su3ContinuumEvenExcitationSemigroup β hβ base T
            (data.centeredRawVector Ω hNorm w)⟫_ℝ =
        data.gram v ((su3CylinderShift ^ (2 * T)) w) -
          data.gram v su3ConstantUnitVec * data.gram su3ConstantUnitVec w := by
    rw [hcorr, hTmat, hvexp, hwexp]
  rw [hEqLim]
  have hT1 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos v ((su3CylinderShift ^ (2 * T)) w)
  have hT2 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos v su3ConstantUnitVec
  have hT3 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos su3ConstantUnitVec w
  have hTendsto :
      Tendsto
        (fun k : ℕ =>
          let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
          (su3SiteHyperplaneOSGramData (s + 2) β₀ hβ₀.le).gram
              (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ (2 * T)) w) s)
              (su3CylinderCutoffPosHalfObs rawPos v s) -
            (su3SiteHyperplaneOSGramData (s + 2) β₀ hβ₀.le).gram
              (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s)
              (su3CylinderCutoffPosHalfObs rawPos v s) *
            (su3SiteHyperplaneOSGramData (s + 2) β₀ hβ₀.le).gram
              (su3CylinderCutoffPosHalfObs rawPos w s)
              (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s))
        atTop
        (𝓝 (data.gram v ((su3CylinderShift ^ (2 * T)) w) -
          data.gram v su3ConstantUnitVec * data.gram su3ConstantUnitVec w)) :=
    hT1.sub (hT2.mul hT3)
  let N0 : ℕ := su3CylinderMaxTime v + su3CylinderMaxTime w + 2 * T
  have hbound :
      ∀ᶠ k : ℕ in atTop,
        |(let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
          (su3SiteHyperplaneOSGramData (s + 2) β₀ hβ₀.le).gram
              (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ (2 * T)) w) s)
              (su3CylinderCutoffPosHalfObs rawPos v s) -
            (su3SiteHyperplaneOSGramData (s + 2) β₀ hβ₀.le).gram
              (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s)
              (su3CylinderCutoffPosHalfObs rawPos v s) *
            (su3SiteHyperplaneOSGramData (s + 2) β₀ hβ₀.le).gram
              (su3CylinderCutoffPosHalfObs rawPos w s)
              (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s))| ≤
          su3CylinderClusteringAmplitude β₀ Sfam v w *
            Real.exp (-su3SmallBetaMassRate β₀ * (2 * T : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop N0] with k hk
    let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
    have hs_ge_k : k ≤ s :=
      (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.strictMono.id_le k
    have hs : su3CylinderMaxTime v + su3CylinderMaxTime w + 2 * T ≤ s + 2 := by omega
    rw [su3_cutoff_centered_gram_eq_covariance Sfam β₀ hβ₀.le v w s (2 * T) (by omega)]
    have hclu := su3_spatialBox_cylinder_cutoff_small_beta_clustering
      Sfam β₀ hβ₀ hsmall v w s (2 * T) hs
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hclu
  exact le_of_tendsto (hTendsto.abs) hbound

/-- Uniformly bracketed heterogeneous-coupling corollary: along any running schedule `β : ℕ → ℝ`
with `0 < βMin ≤ β k ≤ βMax` and `su3SmallBetaRatio βMax ≤ 1 / 5`, centered even-semigroup
matrix elements decay exponentially in `2 * T` at rate `su3SmallBetaMassRate βMax`. -/
theorem su3_heterogeneous_continuum_centered_even_excitation_decay
    (Sfam : ℕ → SU3SpatialZeroBoxObservable)
    (β : ℕ → ℝ) (βMin βMax : ℝ) (hβMin : 0 < βMin)
    (hRange : ∀ k, βMin ≤ β k ∧ β k ≤ βMax)
    (hsmallMax : su3SmallBetaRatio βMax ≤ 1 / 5)
    (v w : SU3CylinderTestSpace) (T : ℕ) :
    let hβ : ∀ k, 0 ≤ β k := fun k => le_trans hβMin.le (hRange k).1
    let base : ℕ → SU3WindowObservable := fun a => (Sfam a).toSU3WindowObservable
    let rawPos := su3ShiftCoherentRawPos base
    let data := su3HeterogeneousContinuumOSGramData β hβ rawPos
    let Ω := su3ContinuumVacuum β hβ rawPos
    let hNorm := su3ContinuumVacuum_normalized β hβ rawPos
    let C : ℝ :=
      (2 * su3CylinderBound v * su3CylinderBound w *
          (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
          (su3CylinderPlaquetteCardBound Sfam w : ℝ) * su3SmallBetaRatio βMax) /
        ((Real.exp (βMin * 2) - 1) ^
            (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
          (1 - su3SmallBetaRatio βMax) ^
            (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1))
    |⟪data.centeredRawVector Ω hNorm v,
        su3ContinuumEvenExcitationSemigroup β hβ base T
          (data.centeredRawVector Ω hNorm w)⟫_ℝ| ≤
      C * Real.exp (-su3SmallBetaMassRate βMax * (2 * T : ℝ)) := by
  dsimp only
  let hβ : ∀ k, 0 ≤ β k := fun k => le_trans hβMin.le (hRange k).1
  let base : ℕ → SU3WindowObservable := fun a => (Sfam a).toSU3WindowObservable
  let rawPos := su3ShiftCoherentRawPos base
  let data := su3HeterogeneousContinuumOSGramData β hβ rawPos
  let Ω := su3ContinuumVacuum β hβ rawPos
  let hNorm := su3ContinuumVacuum_normalized β hβ rawPos
  have hcorr := su3_continuum_centered_even_correlation β hβ base T v w
  have hTmat :
      ⟪data.rawVector v, su3ContinuumEvenSemigroup β hβ base T (data.rawVector w)⟫_ℝ =
        data.gram v ((su3CylinderShift ^ (2 * T)) w) := by
    change ⟪UniformSpace.Completion.coe' (Submodule.Quotient.mk v : data.PreHilbert),
        data.hilbertTranslation (su3CylinderShift ^ (2 * T))
          (su3_shift_coherent_continuum_contraction β hβ base (2 * T))
          (UniformSpace.Completion.coe' (Submodule.Quotient.mk w : data.PreHilbert))⟫_ℝ = _
    rw [data.hilbertTranslation_coe, UniformSpace.Completion.inner_coe]
    rfl
  have hvexp :
      (∫ x : ℕ → ℝ, su3CylinderPosEval v x
          ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos)) =
        data.gram v su3ConstantUnitVec := by
    rw [← su3ContinuumOSGram_constantUnitVec_left β hβ rawPos v]
    exact (su3_heterogeneous_continuum_os_gram_symm β hβ rawPos).eq _ _
  have hwexp :
      (∫ x : ℕ → ℝ, su3CylinderPosEval w x
          ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos)) =
        data.gram su3ConstantUnitVec w :=
    (su3ContinuumOSGram_constantUnitVec_left β hβ rawPos w).symm
  rw [hcorr, hTmat, hvexp, hwexp]
  have hT1 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos v ((su3CylinderShift ^ (2 * T)) w)
  have hT2 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos v su3ConstantUnitVec
  have hT3 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos su3ConstantUnitVec w
  have hTendsto := hT1.sub (hT2.mul hT3)
  have hr_mono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → su3SmallBetaRatio x ≤ su3SmallBetaRatio y := by
    intro x y hx hxy
    unfold su3SmallBetaRatio nativeSmallBetaRatio
    have h1 : Real.exp (1028 * x) ≤ Real.exp (1028 * y) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (x * 2) - 1 ≤ Real.exp (y * 2) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1
    have ha0 : 0 ≤ Real.exp (x * 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    gcongr
  have hβMax : 0 < βMax := lt_of_lt_of_le hβMin ((hRange 0).1.trans (hRange 0).2)
  let N0 : ℕ := su3CylinderMaxTime v + su3CylinderMaxTime w + 2 * T
  have hbound :
      ∀ᶠ k : ℕ in atTop,
        |(let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
          (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).gram
              (su3CylinderCutoffPosHalfObs rawPos ((su3CylinderShift ^ (2 * T)) w) s)
              (su3CylinderCutoffPosHalfObs rawPos v s) -
            (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).gram
              (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s)
              (su3CylinderCutoffPosHalfObs rawPos v s) *
            (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).gram
              (su3CylinderCutoffPosHalfObs rawPos w s)
              (su3CylinderCutoffPosHalfObs rawPos su3ConstantUnitVec s))| ≤
          ((2 * su3CylinderBound v * su3CylinderBound w *
              (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
              (su3CylinderPlaquetteCardBound Sfam w : ℝ) * su3SmallBetaRatio βMax) /
            ((Real.exp (βMin * 2) - 1) ^
                (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
              (1 - su3SmallBetaRatio βMax) ^
                (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1))) *
            Real.exp (-su3SmallBetaMassRate βMax * (2 * T : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop N0] with k hk
    let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
    have hs_ge_k : k ≤ s :=
      (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.strictMono.id_le k
    have hs : su3CylinderMaxTime v + su3CylinderMaxTime w + 2 * T ≤ s + 2 := by omega
    have hβs_pos : 0 < β s := lt_of_lt_of_le hβMin (hRange s).1
    have hr_s_le : su3SmallBetaRatio (β s) ≤ su3SmallBetaRatio βMax :=
      hr_mono (hβ s) (hRange s).2
    have hsmall_s : su3SmallBetaRatio (β s) ≤ 1 / 5 := hr_s_le.trans hsmallMax
    rw [su3_cutoff_centered_gram_eq_covariance Sfam (β s) (hβ s) v w s (2 * T) (by omega)]
    have hclu := su3_spatialBox_cylinder_cutoff_small_beta_clustering
      Sfam (β s) hβs_pos hsmall_s v w s (2 * T) hs
    have ha_min : 0 < Real.exp (βMin * 2) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have ha_le : Real.exp (βMin * 2) - 1 ≤ Real.exp (β s * 2) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (by linarith [(hRange s).1])) 1
    have hden_max : 0 < 1 - su3SmallBetaRatio βMax := by linarith
    have hden_le : 1 - su3SmallBetaRatio βMax ≤ 1 - su3SmallBetaRatio (β s) :=
      sub_le_sub_left hr_s_le 1
    have hamp_le :
        su3CylinderClusteringAmplitude (β s) Sfam v w ≤
          (2 * su3CylinderBound v * su3CylinderBound w *
              (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
              (su3CylinderPlaquetteCardBound Sfam w : ℝ) * su3SmallBetaRatio βMax) /
            ((Real.exp (βMin * 2) - 1) ^
                (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
              (1 - su3SmallBetaRatio βMax) ^
                (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1)) := by
      unfold su3CylinderClusteringAmplitude CompactGroupWilsonModel.compactGroupFiniteSupportAmplitude
      have hv0 := su3CylinderBound_nonneg v
      have hw0 := su3CylinderBound_nonneg w
      have hrMax0 : 0 ≤ su3SmallBetaRatio βMax := (nativeSmallBetaRatio_pos hβMax).le
      have ha_s : 0 ≤ Real.exp (β s * 2) - 1 := ha_min.le.trans ha_le
      have hden_s : 0 ≤ 1 - su3SmallBetaRatio (β s) := hden_max.le.trans hden_le
      have hnum :
          2 * su3CylinderBound v * su3CylinderBound w *
              (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
              (su3CylinderPlaquetteCardBound Sfam w : ℝ) * su3SmallBetaRatio (β s) ≤
            2 * su3CylinderBound v * su3CylinderBound w *
              (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
              (su3CylinderPlaquetteCardBound Sfam w : ℝ) * su3SmallBetaRatio βMax := by
        gcongr
      have hden :
          (Real.exp (βMin * 2) - 1) ^
              (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
            (1 - su3SmallBetaRatio βMax) ^
              (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1) ≤
          (Real.exp (β s * 2) - 1) ^
              (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
            (1 - su3SmallBetaRatio (β s)) ^
              (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1) := by
        gcongr
      have hden1 : 0 < (Real.exp (β s * 2) - 1) ^
          (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
          (1 - su3SmallBetaRatio (β s)) ^
            (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1) := by
        have := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < β s * 2))
        have := (by linarith : 0 < 1 - su3SmallBetaRatio (β s))
        positivity
      have hden0 : 0 < (Real.exp (βMin * 2) - 1) ^
          (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
          (1 - su3SmallBetaRatio βMax) ^
            (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1) := by
        positivity
      have hnum_nonneg :
          0 ≤ 2 * su3CylinderBound v * su3CylinderBound w *
              (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
              (su3CylinderPlaquetteCardBound Sfam w : ℝ) * su3SmallBetaRatio (β s) := by
        have := (nativeSmallBetaRatio_pos hβs_pos).le
        positivity
      have hden_min_nonneg :
          0 ≤ (Real.exp (βMin * 2) - 1) ^
              (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
            (1 - su3SmallBetaRatio βMax) ^
              (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1) := by
        positivity
      have hnum_max_nonneg :
          0 ≤ 2 * su3CylinderBound v * su3CylinderBound w *
              (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
              (su3CylinderPlaquetteCardBound Sfam w : ℝ) * su3SmallBetaRatio βMax := by
        positivity
      rw [div_le_div_iff₀ hden1 hden0]
      exact mul_le_mul hnum hden hden_min_nonneg hnum_max_nonneg
    have hexp_le :
        Real.exp (-su3SmallBetaMassRate (β s) * ((2 * T : ℕ) : ℝ)) ≤
          Real.exp (-su3SmallBetaMassRate βMax * (2 * T : ℝ)) := by
      unfold su3SmallBetaMassRate
      rw [show (2 * (T : ℝ)) = ((2 * T : ℕ) : ℝ) by push_cast; ring]
      rw [← nativeSmallBetaRatio_pow_eq_exp hβs_pos (2 * T),
        ← nativeSmallBetaRatio_pow_eq_exp hβMax (2 * T)]
      exact pow_le_pow_left₀ (nativeSmallBetaRatio_pos hβs_pos).le hr_s_le (2 * T)
    have hmul_le :
        su3CylinderClusteringAmplitude (β s) Sfam v w *
            Real.exp (-su3SmallBetaMassRate (β s) * ((2 * T : ℕ) : ℝ)) ≤
          ((2 * su3CylinderBound v * su3CylinderBound w *
              (su3CylinderPlaquetteCardBound Sfam v : ℝ) *
              (su3CylinderPlaquetteCardBound Sfam w : ℝ) * su3SmallBetaRatio βMax) /
            ((Real.exp (βMin * 2) - 1) ^
                (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w) *
              (1 - su3SmallBetaRatio βMax) ^
                (su3CylinderPlaquetteCardBound Sfam v + su3CylinderPlaquetteCardBound Sfam w + 1))) *
            Real.exp (-su3SmallBetaMassRate βMax * (2 * T : ℝ)) := by
      have hv0 := su3CylinderBound_nonneg v
      have hw0 := su3CylinderBound_nonneg w
      have hrMax0 := (nativeSmallBetaRatio_pos hβMax).le
      exact mul_le_mul hamp_le hexp_le (Real.exp_pos _).le (by positivity)
    exact hclu.trans hmul_le
  exact le_of_tendsto (hTendsto.abs) hbound

end ContinuumExcitationClustering

end

end RequestProject.YangMills
