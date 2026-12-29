import Mathlib
import YangMills.LiteralSU3HeterogeneousContinuumOS2
import YangMills.OSGramHilbertSemigroup

/-!
# Discrete Lattice-Step Semigroup Contraction on the Literal SU(3) Continuum Route

## Source Attribution
- **External sources (constructive QFT & lattice gauge theory):**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (site-hyperplane reflection positivity, Euclidean time shift, and transfer-matrix
    positivity/symmetry on Wilson lattice gauge theory).
  - K. Osterwalder and R. Schrader, "Axioms for Euclidean Green's Functions",
    *Communications in Mathematical Physics* 31 (1973), 83–112
    (`https://doi.org/10.1007/BF01645738`) and
    *Communications in Mathematical Physics* 42 (1975), 281–305
    (`https://doi.org/10.1007/BF01608978`)
    (OS null quotient, positive-time semigroup symmetry, and repeated Cauchy–Schwarz
    contraction).
  - J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*,
    2nd ed., Springer (1987), Section 6.1
    (iterated Cauchy–Schwarz bound `‖T v‖^{2^n} ≤ ‖v‖^{2^n - 1} ‖T^{2^n} v‖`
    yielding Hilbert-space contraction from uniform orbit bounds).
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`.
- **DASHI prior art reused:**
  - `YangMills.LiteralSU3SiteHyperplaneOSRP`, `YangMills.LiteralSU3SiteHyperplaneOSGram`,
    `YangMills.LiteralSU3SiteHyperplaneOSShift`,
    `YangMills.LiteralSU3HeterogeneousCylinderBridge`,
    `YangMills.LiteralSU3HeterogeneousContinuumOS2`, and
    `YangMills.OSGramHilbertSemigroup`.
- **Scope boundary (strictly discrete lattice-step cut):**
  - This module proves:
    1. Exact reflection/time-shift intertwining
       `su3TimeShiftLinks L (su3SiteTimeReflectLinks L links) =
        su3SiteTimeReflectLinks L (su3TimeShiftInvLinks L links)`
       and finite-torus Gibbs shift-symmetry for margin-shifted observables.
    2. Finite-margin iterated Cauchy–Schwarz contraction bound with explicit
       margin/depth budget `2 ^ n ≤ K`.
    3. Generic OS repeated Cauchy–Schwarz contraction theorem for any symmetric
       endomorphism on `OSGramData V` with bounded `2^n`-orbits.
    4. Concrete shift-coherent finite-support cylinder carrier `SU3CylinderTestSpace`
       and lattice-step shift `su3CylinderShift` over any countable family of
       bounded-window `SU3WindowObservable`s, proving unconditional OS2 positivity,
       symmetry, shift-symmetry, uniform orbit bounds, and exact contraction
       `gram (T^[t] v) (T^[t] v) ≤ gram v v` on the actual heterogeneous continuum
       probability law `su3HeterogeneousContinuumGlobalMeasure`, yielding an
       inhabited discrete symmetric contraction semigroup on `OSGramData.Hilbert`.
  - This module does **not** construct continuous-time `ℝ≥0` extensions,
    unbounded Hamiltonian generators, physical-time lattice-spacing scaling,
    exponential clustering, spectral gap, or Clay promotion.
-/

open Filter MeasureTheory Preorder
open scoped Topology InnerProductSpace

namespace RequestProject.YangMills

section GenericRepeatedCauchySchwarz

/-- Cauchy–Schwarz inequality for any `data : OSGramData V` directly on raw vectors `u v : V`. -/
theorem os_gram_cauchy_schwarz_sq
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (data : OSGramData V) (u v : V) :
    (data.gram u v) ^ 2 ≤ data.gram u u * data.gram v v := by
  letI : InnerProductSpace ℝ data.PreHilbert := data.preHilbertInnerProductSpace
  let qu : data.PreHilbert := Submodule.Quotient.mk u
  let qv : data.PreHilbert := Submodule.Quotient.mk v
  have hcs : |⟪qu, qv⟫_ℝ| ≤ ‖qu‖ * ‖qv‖ := abs_real_inner_le_norm qu qv
  have hsq : |⟪qu, qv⟫_ℝ| ^ 2 ≤ (‖qu‖ * ‖qv‖) ^ 2 := by
    have habs : 0 ≤ |⟪qu, qv⟫_ℝ| := abs_nonneg _
    exact pow_le_pow_left₀ habs hcs 2
  have hinner : ⟪qu, qv⟫_ℝ = data.gram u v := rfl
  have hnu : ‖qu‖ ^ 2 = data.gram u u := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  have hnv : ‖qv‖ ^ 2 = data.gram v v := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  calc
    (data.gram u v) ^ 2 = |⟪qu, qv⟫_ℝ| ^ 2 := by rw [hinner, sq_abs]
    _ ≤ (‖qu‖ * ‖qv‖) ^ 2 := hsq
    _ = ‖qu‖ ^ 2 * ‖qv‖ ^ 2 := by ring
    _ = data.gram u u * data.gram v v := by rw [hnu, hnv]

/-- Iterated symmetry for a `data.gram`-symmetric linear operator. -/
theorem os_gram_iterate_symm
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (data : OSGramData V)
    (T : V →ₗ[ℝ] V)
    (hSymm : ∀ u v, data.gram (T u) v = data.gram u (T v))
    (m : ℕ) (u v : V) :
    data.gram (T^[m] u) v = data.gram u (T^[m] v) := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', hSymm, ih, ← Function.iterate_succ_apply]

/-- Repeated Cauchy–Schwarz inequality for `2 ^ n` iterates of a `data.gram`-symmetric
operator. -/
theorem os_gram_iterated_cauchy_schwarz_pow
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (data : OSGramData V)
    (T : V →ₗ[ℝ] V)
    (hSymm : ∀ u v, data.gram (T u) v = data.gram u (T v))
    (v : V) (n : ℕ) :
    (data.gram (T v) (T v)) ^ (2 ^ n) ≤
      (data.gram v v) ^ (2 ^ n - 1) * data.gram (T^[2 ^ n] v) (T^[2 ^ n] v) := by
  have hstep : ∀ m : ℕ,
      (data.gram (T^[m] v) (T^[m] v)) ^ 2 ≤
        data.gram v v * data.gram (T^[2 * m] v) (T^[2 * m] v) := by
    intro m
    have heq : data.gram (T^[m] v) (T^[m] v) = data.gram v (T^[2 * m] v) := by
      rw [os_gram_iterate_symm data T hSymm m v (T^[m] v)]
      rw [← Function.iterate_add_apply, two_mul]
    rw [heq]
    exact os_gram_cauchy_schwarz_sq data v (T^[2 * m] v)
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hd1 : 0 ≤ data.gram (T v) (T v) := data.positive (T v)
      have hd0 : 0 ≤ data.gram v v := data.positive v
      have hpow_nonneg : 0 ≤ (data.gram (T v) (T v)) ^ (2 ^ n) := pow_nonneg hd1 _
      have hsq :
          ((data.gram (T v) (T v)) ^ (2 ^ n)) ^ 2 ≤
            ((data.gram v v) ^ (2 ^ n - 1) * data.gram (T^[2 ^ n] v) (T^[2 ^ n] v)) ^ 2 :=
        pow_le_pow_left₀ hpow_nonneg ih 2
      have hpow_eq :
          (data.gram (T v) (T v)) ^ (2 ^ (n + 1)) =
            ((data.gram (T v) (T v)) ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hexp : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by
        rw [pow_succ]
        omega
      have hstep_n := hstep (2 ^ n)
      have hmul_step :
          (data.gram v v) ^ (2 * (2 ^ n - 1)) * (data.gram (T^[2 ^ n] v) (T^[2 ^ n] v)) ^ 2 ≤
            (data.gram v v) ^ (2 * (2 ^ n - 1)) *
              (data.gram v v * data.gram (T^[2 * 2 ^ n] v) (T^[2 * 2 ^ n] v)) :=
        mul_le_mul_of_nonneg_left hstep_n (pow_nonneg hd0 _)
      rw [hpow_eq]
      calc
        ((data.gram (T v) (T v)) ^ (2 ^ n)) ^ 2
          ≤ ((data.gram v v) ^ (2 ^ n - 1) * data.gram (T^[2 ^ n] v) (T^[2 ^ n] v)) ^ 2 := hsq
        _ = (data.gram v v) ^ (2 * (2 ^ n - 1)) *
              (data.gram (T^[2 ^ n] v) (T^[2 ^ n] v)) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ n - 1) 2]
        _ ≤ (data.gram v v) ^ (2 * (2 ^ n - 1)) *
              (data.gram v v * data.gram (T^[2 * 2 ^ n] v) (T^[2 * 2 ^ n] v)) := hmul_step
        _ = (data.gram v v) ^ (2 ^ (n + 1) - 1) *
              data.gram (T^[2 ^ (n + 1)] v) (T^[2 ^ (n + 1)] v) := by
              rw [← mul_assoc, ← pow_succ, hexp, Nat.mul_comm 2 (2 ^ n), ← pow_succ]

/-- Glimm–Jaffe / Osterwalder–Schrader repeated Cauchy–Schwarz contraction theorem:
any `data.gram`-symmetric linear operator whose `2^n`-iterates remain bounded in the
OS norm is a contraction `data.gram (T v) (T v) ≤ data.gram v v`. -/
theorem os_gram_contraction_of_symm_of_orbit_bound
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (data : OSGramData V)
    (T : V →ₗ[ℝ] V)
    (hSymm : ∀ u v, data.gram (T u) v = data.gram u (T v))
    (hBound : ∀ v : V, ∃ C : ℝ, ∀ n : ℕ, data.gram (T^[2 ^ n] v) (T^[2 ^ n] v) ≤ C)
    (v : V) :
    data.gram (T v) (T v) ≤ data.gram v v := by
  have hd0 : 0 ≤ data.gram v v := data.positive v
  have hd1 : 0 ≤ data.gram (T v) (T v) := data.positive (T v)
  rcases eq_or_lt_of_le hd0 with hzero | hpos
  · have h2 := os_gram_iterated_cauchy_schwarz_pow data T hSymm v 1
    rw [← hzero] at h2
    simp only [pow_one, Nat.reduceSub, zero_mul] at h2
    have hsq0 : (data.gram (T v) (T v)) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
    have h10 : data.gram (T v) (T v) = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · by_contra hgt
    push_neg at hgt
    let r : ℝ := data.gram (T v) (T v) / data.gram v v
    have hr : 1 < r := (one_lt_div hpos).2 hgt
    rcases hBound v with ⟨C, hC⟩
    have htend : Tendsto (fun n : ℕ => r ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hr
    rcases (Filter.tendsto_atTop.1 htend (C / data.gram v v + 1)).exists with ⟨n, hn⟩
    have hpow_cs := os_gram_iterated_cauchy_schwarz_pow data T hSymm v n
    have hbound_n : data.gram (T^[2 ^ n] v) (T^[2 ^ n] v) ≤ C := hC n
    have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hd0_pow_nonneg : 0 ≤ (data.gram v v) ^ (2 ^ n - 1) := pow_nonneg hd0 _
    have hpow_le :
        (data.gram (T v) (T v)) ^ (2 ^ n) ≤ (data.gram v v) ^ (2 ^ n - 1) * C :=
      hpow_cs.trans (mul_le_mul_of_nonneg_left hbound_n hd0_pow_nonneg)
    have hr_le : r ^ (2 ^ n) ≤ C / data.gram v v := by
      have hd0_pow_pos : 0 < (data.gram v v) ^ (2 ^ n) := pow_pos hpos _
      rw [div_pow, div_le_div_iff₀ hd0_pow_pos hpos]
      calc
        (data.gram (T v) (T v)) ^ (2 ^ n) * data.gram v v
          ≤ ((data.gram v v) ^ (2 ^ n - 1) * C) * data.gram v v :=
            mul_le_mul_of_nonneg_right hpow_le hd0
        _ = C * ((data.gram v v) ^ (2 ^ n - 1) * data.gram v v) := by ring
        _ = C * (data.gram v v) ^ (2 ^ n) := by
            rw [← pow_succ, Nat.sub_add_cancel h2n_pos]
    have hmono : r ^ n ≤ r ^ (2 ^ n) :=
      pow_le_pow_right₀ hr.le (Nat.lt_two_pow_self.le)
    linarith

end GenericRepeatedCauchySchwarz

section ReflectionTimeShiftIntertwining

/-- Backward one-step Euclidean time shift on 4D `SU(3)` link fields: inverse to
`su3TimeShiftLinks L`. -/
def su3TimeShiftInvLinks (L : ℕ) (links : FourDimensionalGroupLinks SU3Matrix L) :
    FourDimensionalGroupLinks SU3Matrix L :=
  fun x μ => links (Function.update x 0 (x 0 - 1)) μ

theorem su3TimeShiftInvLinks_measurable (L : ℕ) :
    Measurable (su3TimeShiftInvLinks L) := by
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
  exact (measurable_pi_apply μ).comp (measurable_pi_apply (Function.update x 0 (x 0 - 1)))

theorem su3TimeShiftInvLinks_left_inv (L : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3TimeShiftInvLinks L (su3TimeShiftLinks L links) = links := by
  funext x μ
  dsimp only [su3TimeShiftInvLinks, su3TimeShiftLinks]
  have hsite : fourDimensionalShift (Function.update x 0 (x 0 - 1)) 0 = x := by
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [fourDimensionalShift]
    · simp [fourDimensionalShift, hρ]
  rw [hsite]

theorem su3TimeShiftInvLinks_right_inv (L : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3TimeShiftLinks L (su3TimeShiftInvLinks L links) = links := by
  funext x μ
  dsimp only [su3TimeShiftLinks, su3TimeShiftInvLinks]
  have hsite :
      Function.update (fourDimensionalShift x 0) 0
        (fourDimensionalShift x 0 0 - 1) = x := by
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [fourDimensionalShift]
    · simp [fourDimensionalShift, hρ]
  rw [hsite]

/-- Exact intertwining between forward Euclidean time translation `su3TimeShiftLinks L`
and site-hyperplane time reflection `su3SiteTimeReflectLinks L`:
`τ₁ (Θ links) = Θ (τ₁⁻¹ links)`. -/
theorem su3TimeShiftLinks_timeReflect_intertwine (L : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3TimeShiftLinks L (su3SiteTimeReflectLinks L links) =
      su3SiteTimeReflectLinks L (su3TimeShiftInvLinks L links) := by
  ext x μ
  by_cases hμ : μ = 0
  · subst hμ
    have hsite :
        Function.update (fourDimensionalShift x 0) 0
          (-(fourDimensionalShift x 0 0) - 1) =
        Function.update (Function.update x 0 (-x 0 - 1)) 0
          ((Function.update x 0 (-x 0 - 1) 0) - 1) := by
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ
        simp only [fourDimensionalShift, Function.update_self]
        ring
      · simp [fourDimensionalShift, hρ]
    simp only [su3TimeShiftLinks, su3SiteTimeReflectLinks, su3TimeShiftInvLinks,
      ↓reduceIte, hsite]
  · have hsite :
        su3SiteTimeReflectSite L (fourDimensionalShift x 0) =
        Function.update (su3SiteTimeReflectSite L x) 0
          ((su3SiteTimeReflectSite L x 0) - 1) := by
      ext ρ
      by_cases hρ : ρ = 0
      · subst hρ
        simp only [su3SiteTimeReflectSite, fourDimensionalShift, Function.update_self]
        ring
      · simp [su3SiteTimeReflectSite, fourDimensionalShift, hρ]
    simp only [su3TimeShiftLinks, su3SiteTimeReflectLinks, su3TimeShiftInvLinks,
      hμ, ↓reduceIte, hsite]

/-- Iterated intertwining: `τ₁^[t] (Θ links) = Θ ((τ₁⁻¹)^[t] links)`. -/
theorem su3TimeShiftLinks_iterate_timeReflect_intertwine (L t : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    (su3TimeShiftLinks L)^[t] (su3SiteTimeReflectLinks L links) =
      su3SiteTimeReflectLinks L ((su3TimeShiftInvLinks L)^[t] links) := by
  induction t generalizing links with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        su3TimeShiftLinks_timeReflect_intertwine]
      exact ih (su3TimeShiftInvLinks L links)

/-- Iterated forward shift on link fields shifts the site coordinate in the `0`-direction. -/
theorem su3TimeShiftLinks_iterate_apply (L m : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    (su3TimeShiftLinks L)^[m] links x μ =
      links ((fun y => fourDimensionalShift y 0)^[m] x) μ := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      exact ih (fourDimensionalShift x 0)

theorem isSU3MarginCoord_shift_iter (M : ℕ) [NeZero M] (m K : ℕ)
    {p : FourDimensionalTorusSite (2 * M) × Fin 4}
    (hp : isSU3MarginCoord M (m + K) p) :
    isSU3MarginCoord M K ((fun x => fourDimensionalShift x 0)^[m] p.1, p.2) := by
  induction m generalizing K with
  | zero =>
      simpa using hp
  | succ m ih =>
      have hp' : isSU3MarginCoord M (m + (K + 1)) p := by
        rwa [show m + (K + 1) = m + 1 + K by omega]
      have hprev := ih (K + 1) hp'
      have hstep := isSU3MarginCoord_shift_step M K hprev
      simpa only [Function.iterate_succ_apply'] using hstep

/-- Exact finite-torus Gibbs shift-symmetry for interior-margin `SU(3)` observables under
`su3SiteHyperplaneOSGramData M β hβ`. -/
theorem su3_site_hyperplane_margin_timeShift_symm
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (K₁ K₂ : ℕ)
    (F : SU3MarginObservable M (K₁ + 1)) (G : SU3MarginObservable M (K₂ + 1)) :
    (su3SiteHyperplaneOSGramData M β hβ).gram
      (SU3MarginObservable.toPosHalf K₁ (su3MarginTimeShift M K₁ F))
      (SU3MarginObservable.toPosHalf (K₂ + 1) G) =
    (su3SiteHyperplaneOSGramData M β hβ).gram
      (SU3MarginObservable.toPosHalf (K₁ + 1) F)
      (SU3MarginObservable.toPosHalf K₂ (su3MarginTimeShift M K₂ G)) := by
  let data := su3SiteHyperplaneOSGramData M β hβ
  let F' := SU3MarginObservable.toPosHalf K₁ (su3MarginTimeShift M K₁ F)
  let G0 := SU3MarginObservable.toPosHalf (K₂ + 1) G
  let F0 := SU3MarginObservable.toPosHalf (K₁ + 1) F
  let G' := SU3MarginObservable.toPosHalf K₂ (su3MarginTimeShift M K₂ G)
  change data.gram F' G0 = data.gram F0 G'
  rw [data.symmetric.eq F' G0, data.symmetric.eq F0 G']
  change
    (∫ links, G.toFun links * F.toFun (su3TimeShiftLinks (2 * M) (su3SiteTimeReflectLinks (2 * M) links))
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))) =
    (∫ links, G.toFun (su3TimeShiftLinks (2 * M) links) * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M))))
  let h : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ :=
    fun links =>
      G.toFun links *
        F.toFun (su3SiteTimeReflectLinks (2 * M) (su3TimeShiftInvLinks (2 * M) links))
  have hlhs :
      (fun links => G.toFun links *
        F.toFun (su3TimeShiftLinks (2 * M) (su3SiteTimeReflectLinks (2 * M) links))) = h := by
    funext links
    dsimp only [h]
    rw [su3TimeShiftLinks_timeReflect_intertwine]
  have hrhs :
      (fun links => G.toFun (su3TimeShiftLinks (2 * M) links) *
        F.toFun (su3SiteTimeReflectLinks (2 * M) links)) =
      (fun links => h (su3TimeShiftLinks (2 * M) links)) := by
    funext links
    dsimp only [h]
    rw [su3TimeShiftInvLinks_left_inv]
  rw [hlhs, hrhs]
  exact (su3_wilson_gibbs_timeShift_expectation_invariant (2 * M) β hβ h).symm

end ReflectionTimeShiftIntertwining

section FiniteMarginIteratedCauchySchwarz

variable (M : ℕ) [NeZero M]

/-- Positive-half observable obtained by shifting `F : SU3MarginObservable M K` forward by
`m ≤ K` lattice time steps without wrapping across `t = M`. -/
def su3MarginShiftPos
    (K m : ℕ) (hm : m ≤ K) :
    SU3MarginObservable M K →ₗ[ℝ] SU3PosHalfObservable M where
  toFun F :=
    { toFun := fun links => F.toFun ((su3TimeShiftLinks (2 * M))^[m] links)
      measurable := F.measurable.comp ((su3TimeShiftLinks_measurable (2 * M)).iterate m)
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        exact ⟨C, fun links => hC ((su3TimeShiftLinks (2 * M))^[m] links)⟩
      supported := fun l₁ l₂ hEq => by
        refine F.supported ((su3TimeShiftLinks (2 * M))^[m] l₁)
          ((su3TimeShiftLinks (2 * M))^[m] l₂) ?_
        intro q hq
        rw [su3TimeShiftLinks_iterate_apply, su3TimeShiftLinks_iterate_apply]
        have hK : isSU3MarginCoord M (m + (K - m)) q := by
          rwa [Nat.add_sub_cancel' hm]
        have h0 := isSU3MarginCoord_shift_iter M m (K - m) hK
        exact hEq _ (isSU3MarginCoord_subset_posOrBdry M (K - m) h0) }
  map_add' F G := by ext links; rfl
  map_smul' r F := by ext links; rfl

theorem su3MarginShiftPos_zero (K : ℕ) (F : SU3MarginObservable M K) :
    su3MarginShiftPos M K 0 (Nat.zero_le K) F = SU3MarginObservable.toPosHalf K F := by
  ext links
  rfl

theorem su3MarginShiftPos_congr_step
    {K m₁ m₂ : ℕ} (hm₁ : m₁ ≤ K) (hm₂ : m₂ ≤ K) (h : m₁ = m₂)
    (F : SU3MarginObservable M K) :
    su3MarginShiftPos M K m₁ hm₁ F = su3MarginShiftPos M K m₂ hm₂ F := by
  subst h
  rfl

/-- Iterated shift symmetry on `su3SiteHyperplaneOSGramData` within the interior margin `K`. -/
theorem su3_site_hyperplane_margin_shift_pow_symm
    (β : ℝ) (hβ : 0 ≤ β) (K m₁ m₂ : ℕ)
    (hm₁ : m₁ + 1 ≤ K) (hm₂ : m₂ + 1 ≤ K)
    (F : SU3MarginObservable M K) :
    (su3SiteHyperplaneOSGramData M β hβ).gram
      (su3MarginShiftPos M K (m₁ + 1) hm₁ F)
      (su3MarginShiftPos M K m₂ (Nat.le_trans (Nat.le_succ m₂) hm₂) F) =
    (su3SiteHyperplaneOSGramData M β hβ).gram
      (su3MarginShiftPos M K m₁ (Nat.le_trans (Nat.le_succ m₁) hm₁) F)
      (su3MarginShiftPos M K (m₂ + 1) hm₂ F) := by
  let F₁ : SU3MarginObservable M 1 :=
    { toFun := fun links => F.toFun ((su3TimeShiftLinks (2 * M))^[m₁] links)
      measurable := F.measurable.comp ((su3TimeShiftLinks_measurable (2 * M)).iterate m₁)
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        exact ⟨C, fun links => hC _⟩
      supported := fun l₁ l₂ hEq => by
        refine F.supported _ _ ?_
        intro q hq
        rw [su3TimeShiftLinks_iterate_apply, su3TimeShiftLinks_iterate_apply]
        have hK : isSU3MarginCoord M (m₁ + (K - m₁)) q := by
          rwa [Nat.add_sub_cancel' (Nat.le_trans (Nat.le_succ m₁) hm₁)]
        have h0 := isSU3MarginCoord_shift_iter M m₁ (K - m₁) hK
        have h1 : isSU3MarginCoord M 1 ((fun x => fourDimensionalShift x 0)^[m₁] q.1, q.2) := by
          rcases h0 with ⟨hμ, ht⟩ | ⟨hμ, ht⟩
          · exact Or.inl ⟨hμ, by omega⟩
          · exact Or.inr ⟨hμ, by omega⟩
        exact hEq _ h1 }
  let F₂ : SU3MarginObservable M 1 :=
    { toFun := fun links => F.toFun ((su3TimeShiftLinks (2 * M))^[m₂] links)
      measurable := F.measurable.comp ((su3TimeShiftLinks_measurable (2 * M)).iterate m₂)
      bounded := by
        rcases F.bounded with ⟨C, hC⟩
        exact ⟨C, fun links => hC _⟩
      supported := fun l₁ l₂ hEq => by
        refine F.supported _ _ ?_
        intro q hq
        rw [su3TimeShiftLinks_iterate_apply, su3TimeShiftLinks_iterate_apply]
        have hK : isSU3MarginCoord M (m₂ + (K - m₂)) q := by
          rwa [Nat.add_sub_cancel' (Nat.le_trans (Nat.le_succ m₂) hm₂)]
        have h0 := isSU3MarginCoord_shift_iter M m₂ (K - m₂) hK
        have h1 : isSU3MarginCoord M 1 ((fun x => fourDimensionalShift x 0)^[m₂] q.1, q.2) := by
          rcases h0 with ⟨hμ, ht⟩ | ⟨hμ, ht⟩
          · exact Or.inl ⟨hμ, by omega⟩
          · exact Or.inr ⟨hμ, by omega⟩
        exact hEq _ h1 }
  have h1s :
      su3MarginShiftPos M K (m₁ + 1) hm₁ F =
        SU3MarginObservable.toPosHalf 0 (su3MarginTimeShift M 0 F₁) := by
    ext links
    change F.toFun ((su3TimeShiftLinks (2 * M))^[m₁ + 1] links) =
      F.toFun ((su3TimeShiftLinks (2 * M))^[m₁] (su3TimeShiftLinks (2 * M) links))
    rw [Function.iterate_succ_apply]
  have h1z :
      su3MarginShiftPos M K m₁ (Nat.le_trans (Nat.le_succ m₁) hm₁) F =
        SU3MarginObservable.toPosHalf 1 F₁ := by
    ext links; rfl
  have h2s :
      su3MarginShiftPos M K (m₂ + 1) hm₂ F =
        SU3MarginObservable.toPosHalf 0 (su3MarginTimeShift M 0 F₂) := by
    ext links
    change F.toFun ((su3TimeShiftLinks (2 * M))^[m₂ + 1] links) =
      F.toFun ((su3TimeShiftLinks (2 * M))^[m₂] (su3TimeShiftLinks (2 * M) links))
    rw [Function.iterate_succ_apply]
  have h2z :
      su3MarginShiftPos M K m₂ (Nat.le_trans (Nat.le_succ m₂) hm₂) F =
        SU3MarginObservable.toPosHalf 1 F₂ := by
    ext links; rfl
  rw [h1s, h2z, h1z, h2s]
  exact su3_site_hyperplane_margin_timeShift_symm M β hβ 0 0 F₁ F₂

/-- **Finite-margin iterated Cauchy–Schwarz inequality** with explicit depth `n`
and margin budget `2 ^ n ≤ K`:
`B_M(T F, T F)^{2^n} ≤ B_M(F, F)^{2^n - 1} * B_M(T^{2^n} F, T^{2^n} F)`. -/
theorem su3_site_hyperplane_margin_iterated_cauchy_schwarz
    (β : ℝ) (hβ : 0 ≤ β)
    (K n : ℕ) (hK : 2 ^ n ≤ K) (F : SU3MarginObservable M K) :
    let data := su3SiteHyperplaneOSGramData M β hβ
    let F0 := SU3MarginObservable.toPosHalf K F
    let F1 := su3MarginShiftPos M K 1 (Nat.one_le_two_pow.trans hK) F
    let F2n := su3MarginShiftPos M K (2 ^ n) hK F
    (data.gram F1 F1) ^ (2 ^ n) ≤
      (data.gram F0 F0) ^ (2 ^ n - 1) * data.gram F2n F2n := by
  let data := su3SiteHyperplaneOSGramData M β hβ
  have hshift :
      ∀ d m₁ m₂ : ℕ, (hm₁ : m₁ + d ≤ K) → (hm₂ : m₂ + d ≤ K) →
        data.gram
          (su3MarginShiftPos M K (m₁ + d) hm₁ F)
          (su3MarginShiftPos M K m₂ (by omega) F) =
        data.gram
          (su3MarginShiftPos M K m₁ (by omega) F)
          (su3MarginShiftPos M K (m₂ + d) hm₂ F) := by
    intro d
    induction d with
    | zero =>
        intro m₁ m₂ hm₁ hm₂
        rfl
    | succ d ih =>
        intro m₁ m₂ hm₁ hm₂
        calc
          data.gram
              (su3MarginShiftPos M K (m₁ + (d + 1)) hm₁ F)
              (su3MarginShiftPos M K m₂ (by omega) F)
            = data.gram
                (su3MarginShiftPos M K ((m₁ + d) + 1) (by omega) F)
                (su3MarginShiftPos M K m₂ (by omega) F) := rfl
          _ = data.gram
                (su3MarginShiftPos M K (m₁ + d) (by omega) F)
                (su3MarginShiftPos M K (m₂ + 1) (by omega) F) :=
              su3_site_hyperplane_margin_shift_pow_symm M β hβ K (m₁ + d) m₂
                (by omega) (by omega) F
          _ = data.gram
                (su3MarginShiftPos M K m₁ (by omega) F)
                (su3MarginShiftPos M K ((m₂ + 1) + d) (by omega) F) :=
              ih m₁ (m₂ + 1) (by omega) (by omega)
          _ = data.gram
                (su3MarginShiftPos M K m₁ (by omega) F)
                (su3MarginShiftPos M K (m₂ + (d + 1)) hm₂ F) := by
              have heq : (m₂ + 1) + d = m₂ + (d + 1) := by omega
              exact congrArg _ (su3MarginShiftPos_congr_step M (by omega) hm₂ heq F)
  have hstep :
      ∀ m : ℕ, (hm : 2 * m ≤ K) →
        (data.gram
          (su3MarginShiftPos M K m (by omega) F)
          (su3MarginShiftPos M K m (by omega) F)) ^ 2 ≤
        data.gram (SU3MarginObservable.toPosHalf K F) (SU3MarginObservable.toPosHalf K F) *
          data.gram
            (su3MarginShiftPos M K (2 * m) hm F)
            (su3MarginShiftPos M K (2 * m) hm F) := by
    intro m hm
    have hswap := hshift m 0 m (by omega) (by omega)
    have heq :
        data.gram
            (su3MarginShiftPos M K m (by omega) F)
            (su3MarginShiftPos M K m (by omega) F) =
          data.gram
            (SU3MarginObservable.toPosHalf K F)
            (su3MarginShiftPos M K (2 * m) hm F) := by
      calc
        data.gram
            (su3MarginShiftPos M K m (by omega) F)
            (su3MarginShiftPos M K m (by omega) F)
          = data.gram
              (su3MarginShiftPos M K (0 + m) (by omega) F)
              (su3MarginShiftPos M K m (by omega) F) := by
            rw [su3MarginShiftPos_congr_step M (by omega) (by omega) (Nat.zero_add m).symm F]
        _ = data.gram
              (su3MarginShiftPos M K 0 (Nat.zero_le K) F)
              (su3MarginShiftPos M K (m + m) (by omega) F) := hswap
        _ = data.gram
              (SU3MarginObservable.toPosHalf K F)
              (su3MarginShiftPos M K (2 * m) hm F) := by
            rw [su3MarginShiftPos_zero,
              su3MarginShiftPos_congr_step M (by omega) hm (two_mul m).symm F]
    rw [heq]
    exact os_gram_cauchy_schwarz_sq data
      (SU3MarginObservable.toPosHalf K F)
      (su3MarginShiftPos M K (2 * m) hm F)
  clear hshift
  induction n with
  | zero =>
      simp only [pow_zero, pow_one, Nat.reduceSub, one_mul]
      exact le_rfl
  | succ n ih =>
      have hKn : 2 ^ n ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) hK
      have ihn := ih hKn hstep
      let v1 : ℝ := data.gram
        (su3MarginShiftPos M K 1 (Nat.one_le_two_pow.trans hK) F)
        (su3MarginShiftPos M K 1 (Nat.one_le_two_pow.trans hK) F)
      let v0 : ℝ := data.gram
        (SU3MarginObservable.toPosHalf K F) (SU3MarginObservable.toPosHalf K F)
      let v2n : ℝ := data.gram
        (su3MarginShiftPos M K (2 ^ n) hKn F)
        (su3MarginShiftPos M K (2 ^ n) hKn F)
      let v2n1 : ℝ := data.gram
        (su3MarginShiftPos M K (2 ^ (n + 1)) hK F)
        (su3MarginShiftPos M K (2 ^ (n + 1)) hK F)
      have h1pos : 0 ≤ v1 := data.positive _
      have h0pos : 0 ≤ v0 := data.positive _
      have ihn' : v1 ^ (2 ^ n) ≤ v0 ^ (2 ^ n - 1) * v2n := ihn
      have hsq : (v1 ^ (2 ^ n)) ^ 2 ≤ (v0 ^ (2 ^ n - 1) * v2n) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg h1pos _) ihn' 2
      have hpow_eq : v1 ^ (2 ^ (n + 1)) = (v1 ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hexp : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by
        rw [pow_succ]; omega
      have hstep_n : v2n ^ 2 ≤ v0 * v2n1 := by
        have hs := hstep (2 ^ n) (by rw [← pow_succ']; exact hK)
        simpa [v0, v2n, v2n1,
          su3MarginShiftPos_congr_step M (by rw [← pow_succ']; exact hK) hK (pow_succ' 2 n).symm F]
          using hs
      have hmul_step : v0 ^ (2 * (2 ^ n - 1)) * v2n ^ 2 ≤ v0 ^ (2 * (2 ^ n - 1)) * (v0 * v2n1) :=
        mul_le_mul_of_nonneg_left hstep_n (pow_nonneg h0pos _)
      change v1 ^ (2 ^ (n + 1)) ≤ v0 ^ (2 ^ (n + 1) - 1) * v2n1
      rw [hpow_eq]
      calc
        (v1 ^ (2 ^ n)) ^ 2
          ≤ (v0 ^ (2 ^ n - 1) * v2n) ^ 2 := hsq
        _ = v0 ^ (2 * (2 ^ n - 1)) * v2n ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ n - 1) 2]
        _ ≤ v0 ^ (2 * (2 ^ n - 1)) * (v0 * v2n1) := hmul_step
        _ = v0 ^ (2 ^ (n + 1) - 1) * v2n1 := by
              rw [← mul_assoc, ← pow_succ, hexp]

/-- Explicit sup-norm bound on `su3SiteHyperplaneOSGramData` for any bounded observable. -/
theorem su3_site_hyperplane_margin_iterated_cauchy_schwarz_bound
    (β : ℝ) (hβ : 0 ≤ β)
    (K n : ℕ) (hK : 2 ^ n ≤ K) (F : SU3MarginObservable M K)
    (C : ℝ) (hC : ∀ links, |F.toFun links| ≤ C) :
    let data := su3SiteHyperplaneOSGramData M β hβ
    let F0 := SU3MarginObservable.toPosHalf K F
    let F1 := su3MarginShiftPos M K 1 (Nat.one_le_two_pow.trans hK) F
    (data.gram F1 F1) ^ (2 ^ n) ≤
      (data.gram F0 F0) ^ (2 ^ n - 1) * C ^ 2 := by
  let data := su3SiteHyperplaneOSGramData M β hβ
  have hcs := su3_site_hyperplane_margin_iterated_cauchy_schwarz M β hβ K n hK F
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (fun _ _ => 1))
  have hF2n :
      data.gram (su3MarginShiftPos M K (2 ^ n) hK F)
        (su3MarginShiftPos M K (2 ^ n) hK F) ≤ C ^ 2 := by
    let μ : Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)) :=
      ((su3FiniteWilsonProbability (2 * M) β hβ :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
    change ∫ links,
        (su3MarginShiftPos M K (2 ^ n) hK F).toFun links *
          (su3MarginShiftPos M K (2 ^ n) hK F).toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂μ ≤ C ^ 2
    have hpt : ∀ links,
        (su3MarginShiftPos M K (2 ^ n) hK F).toFun links *
          (su3MarginShiftPos M K (2 ^ n) hK F).toFun (su3SiteTimeReflectLinks (2 * M) links) ≤
        C ^ 2 := by
      intro links
      have h1 : |(su3MarginShiftPos M K (2 ^ n) hK F).toFun links| ≤ C := hC _
      have h2 : |(su3MarginShiftPos M K (2 ^ n) hK F).toFun
          (su3SiteTimeReflectLinks (2 * M) links)| ≤ C := hC _
      calc
        _ ≤ |(su3MarginShiftPos M K (2 ^ n) hK F).toFun links *
              (su3MarginShiftPos M K (2 ^ n) hK F).toFun (su3SiteTimeReflectLinks (2 * M) links)| :=
            le_abs_self _
        _ = |(su3MarginShiftPos M K (2 ^ n) hK F).toFun links| *
              |(su3MarginShiftPos M K (2 ^ n) hK F).toFun (su3SiteTimeReflectLinks (2 * M) links)| :=
            abs_mul _ _
        _ ≤ C * C := mul_le_mul h1 h2 (abs_nonneg _) hC0
        _ = C ^ 2 := (sq C).symm
    have hint : Integrable
        (fun links =>
          (su3MarginShiftPos M K (2 ^ n) hK F).toFun links *
            (su3MarginShiftPos M K (2 ^ n) hK F).toFun (su3SiteTimeReflectLinks (2 * M) links))
        μ := by
      refine Integrable.of_bound ?_ (C ^ 2) (Filter.Eventually.of_forall fun links => ?_)
      · exact ((su3MarginShiftPos M K (2 ^ n) hK F).measurable.mul
          ((su3MarginShiftPos M K (2 ^ n) hK F).measurable.comp
            (su3SiteTimeReflectLinks_measurable (2 * M)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ C * C := mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0
          _ = C ^ 2 := (sq C).symm
    calc
      ∫ links, _ ∂μ ≤ ∫ _ : FourDimensionalGroupLinks SU3Matrix (2 * M), C ^ 2 ∂μ :=
        integral_mono hint (integrable_const _) hpt
      _ = C ^ 2 := by simp
  have hd0_nonneg : 0 ≤ (data.gram (SU3MarginObservable.toPosHalf K F)
      (SU3MarginObservable.toPosHalf K F)) ^ (2 ^ n - 1) :=
    pow_nonneg (data.positive _) _
  exact hcs.trans (mul_le_mul_of_nonneg_left hF2n hd0_nonneg)

end FiniteMarginIteratedCauchySchwarz

section ShiftCoherentWindowObservables

/-- Positive-time window coordinate predicate on `FourDimensionalTorusSite (2 * M) × Fin 4`:
temporal links (`p.2 = 0`) have `(p.1 0).val < R` and spatial links (`p.2 ≠ 0`) have
`(p.1 0).val ≤ R`. Whenever `t + R ≤ M`, this embeds into `isSU3MarginCoord M t`. -/
def isSU3PosWindowCoord (M R : ℕ) (p : FourDimensionalTorusSite (2 * M) × Fin 4) : Prop :=
  (p.2 = 0 ∧ (p.1 0).val < R) ∨ (p.2 ≠ 0 ∧ (p.1 0).val ≤ R)

theorem isSU3PosWindowCoord_subset_margin
    (M R t : ℕ) (h : t + R ≤ M)
    {p : FourDimensionalTorusSite (2 * M) × Fin 4}
    (hp : isSU3PosWindowCoord M R p) :
    isSU3MarginCoord M t p := by
  rcases hp with ⟨hμ, ht⟩ | ⟨hμ, ht⟩
  · exact Or.inl ⟨hμ, by omega⟩
  · exact Or.inr ⟨hμ, by omega⟩

/-- Cutoff-uniform positive-time local observable supported in a fixed Euclidean time
window `[0, radius]` across all lattices `2 * M` with `radius ≤ M`. -/
structure SU3WindowObservable where
  radius : ℕ
  toFun : ∀ M : ℕ, FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ
  measurable : ∀ M : ℕ, Measurable (toFun M)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : ∀ (M : ℕ) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)),
    |toFun M links| ≤ bound
  supported : ∀ (M : ℕ) [NeZero M], radius ≤ M →
    ∀ l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M),
      (∀ q, isSU3PosWindowCoord M radius q → l₁ q.1 q.2 = l₂ q.1 q.2) →
      toFun M l₁ = toFun M l₂

namespace SU3WindowObservable

/-- Package a `SU3WindowObservable` as an interior-margin observable `SU3MarginObservable M t`
whenever `t + W.radius ≤ M`. -/
def toMarginObservable
    (W : SU3WindowObservable) (M : ℕ) [NeZero M] (t : ℕ) (ht : t + W.radius ≤ M) :
    SU3MarginObservable M t where
  toFun := W.toFun M
  measurable := W.measurable M
  bounded := ⟨W.bound, W.bounded M⟩
  supported := fun l₁ l₂ hEq =>
    W.supported M (by omega) l₁ l₂ fun q hq =>
      hEq q (isSU3PosWindowCoord_subset_margin M W.radius t ht hq)

end SU3WindowObservable

/-- Concrete `SU3WindowObservable` of time-window radius `1`: the origin temporal
plaquette cost `su3ClassCost (fourDimensionalPlaquette links 0 0 1)`. -/
noncomputable def su3OriginTemporalPlaquetteWindowObs : SU3WindowObservable where
  radius := 1
  toFun := fun _ links => su3ClassCost (fourDimensionalPlaquette links 0 0 1)
  measurable := fun M => by
    refine su3_class_cost_measurable.comp ?_
    unfold fourDimensionalPlaquette
    have hlink (x : FourDimensionalTorusSite (2 * M)) (μ : Fin 4) :
        Measurable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) => links x μ) :=
      (measurable_pi_apply μ).comp (measurable_pi_apply x)
    exact ((((hlink _ _).mul (hlink _ _)).mul (continuous_inv.measurable.comp (hlink _ _))).mul
      (continuous_inv.measurable.comp (hlink _ _)))
  bound := 2
  bound_nonneg := by norm_num
  bounded := fun _ links => by
    have hb := su3_class_cost_bounds (fourDimensionalPlaquette links 0 0 1)
    rw [abs_of_nonneg hb.1]
    exact hb.2
  supported := fun M _ hM l₁ l₂ hEq => by
    unfold fourDimensionalPlaquette
    have h0_val : ((0 : FourDimensionalTorusSite (2 * M)) 0).val = 0 := ZMod.val_zero
    have h1_val : (fourDimensionalShift (0 : FourDimensionalTorusSite (2 * M)) 0 0).val = 1 := by
      have hlt2 : 1 < 2 * M := by omega
      have hcast : ((1 : ℕ) : ZMod (2 * M)) = (0 : ZMod (2 * M)) + 1 := by
        push_cast; simp
      simp only [fourDimensionalShift, Function.update_self, Pi.zero_apply]
      rw [← hcast, ZMod.val_natCast_of_lt hlt2]
    have h01_val : (fourDimensionalShift (0 : FourDimensionalTorusSite (2 * M)) 1 0).val = 0 := by
      simp [fourDimensionalShift]
    have h1 : l₁ 0 0 = l₂ 0 0 :=
      hEq (0, 0) (Or.inl ⟨rfl, by rw [h0_val]; omega⟩)
    have h2 : l₁ (fourDimensionalShift 0 0) 1 = l₂ (fourDimensionalShift 0 0) 1 :=
      hEq (fourDimensionalShift 0 0, 1) (Or.inr ⟨(by decide : (1 : Fin 4) ≠ 0), h1_val.le⟩)
    have h3 : l₁ (fourDimensionalShift 0 1) 0 = l₂ (fourDimensionalShift 0 1) 0 :=
      hEq (fourDimensionalShift 0 1, 0) (Or.inl ⟨rfl, by rw [h01_val]; omega⟩)
    have h4 : l₁ 0 1 = l₂ 0 1 :=
      hEq (0, 1) (Or.inr ⟨(by decide : (1 : Fin 4) ≠ 0), by rw [h0_val]; omega⟩)
    rw [h1, h2, h3, h4]

/-- Shift-coherent cutoff-indexed positive-half observable family built from any countable
family `base : ℕ → SU3WindowObservable` via `Nat.unpair`: coordinate `Nat.pair a t`
is the `t`-step forward time-shift of `base a` whenever `t + (base a).radius ≤ k + 2`,
and `0` at smaller cutoffs. -/
noncomputable def su3ShiftCoherentRawPos
    (base : ℕ → SU3WindowObservable) :
    ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2) :=
  fun k j =>
    let a := (Nat.unpair j).1
    let t := (Nat.unpair j).2
    if h : t + (base a).radius ≤ k + 2 then
      su3MarginShiftPos (k + 2) t t (le_refl t)
        ((base a).toMarginObservable (k + 2) t h)
    else
      0

theorem su3ShiftCoherentRawPos_eq_shift
    (base : ℕ → SU3WindowObservable) (k a t : ℕ)
    (h : t + (base a).radius ≤ k + 2)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * (k + 2))) :
    (su3ShiftCoherentRawPos base k (Nat.pair a t)).toFun links =
      (base a).toFun (k + 2) ((su3TimeShiftLinks (2 * (k + 2)))^[t] links) := by
  dsimp only [su3ShiftCoherentRawPos]
  rw [Nat.unpair_pair]
  rw [dif_pos h]
  rfl

theorem su3ShiftCoherentRawPos_step
    (base : ℕ → SU3WindowObservable) (k a t : ℕ)
    (h : t + 1 + (base a).radius ≤ k + 2)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * (k + 2))) :
    (su3ShiftCoherentRawPos base k (Nat.pair a (t + 1))).toFun links =
      (su3ShiftCoherentRawPos base k (Nat.pair a t)).toFun
        (su3TimeShiftLinks (2 * (k + 2)) links) := by
  rw [su3ShiftCoherentRawPos_eq_shift base k a (t + 1) h links]
  rw [su3ShiftCoherentRawPos_eq_shift base k a t (by omega)
    (su3TimeShiftLinks (2 * (k + 2)) links)]
  rw [Function.iterate_succ_apply]

end ShiftCoherentWindowObservables

section ShiftCoherentCylinderCarrier

/-- Elementary finite-support positive-time cylinder test indexed by explicit `(base, time)`
slots `slot : Fin arity → ℕ × ℕ`. -/
structure SU3TimeIndexedCylinderTest where
  arity : ℕ
  slot : Fin arity → ℕ × ℕ
  fn : BoundedContinuousFunction (Fin arity → ℝ) ℝ

/-- One-step forward lattice time shift on elementary time-indexed cylinder tests:
increments the Euclidean time coordinate `(a, t) ↦ (a, t + 1)` while preserving
`arity` and `fn`. -/
def su3TimeIndexedShift (u : SU3TimeIndexedCylinderTest) : SU3TimeIndexedCylinderTest where
  arity := u.arity
  slot := fun i => ((u.slot i).1, (u.slot i).2 + 1)
  fn := u.fn

theorem su3TimeIndexedShift_iterate_norm
    (u : SU3TimeIndexedCylinderTest) (m : ℕ) :
    ‖(su3TimeIndexedShift^[m] u).fn‖ = ‖u.fn‖ := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply]
      exact ih (su3TimeIndexedShift u)

/-- Maximum coordinate index in `ℕ → ℝ` read by `u` (either even or odd paired coordinate). -/
def SU3TimeIndexedCylinderTest.maxCoord (u : SU3TimeIndexedCylinderTest) : ℕ :=
  Finset.univ.sup fun i : Fin u.arity => 2 * Nat.pair (u.slot i).1 (u.slot i).2 + 1

theorem SU3TimeIndexedCylinderTest.even_le_maxCoord
    (u : SU3TimeIndexedCylinderTest) (i : Fin u.arity) :
    2 * Nat.pair (u.slot i).1 (u.slot i).2 ≤ u.maxCoord := by
  have h := Finset.le_sup (f := fun j : Fin u.arity =>
    2 * Nat.pair (u.slot j).1 (u.slot j).2 + 1) (Finset.mem_univ i)
  change 2 * Nat.pair (u.slot i).1 (u.slot i).2 + 1 ≤ u.maxCoord at h
  omega

theorem SU3TimeIndexedCylinderTest.odd_le_maxCoord
    (u : SU3TimeIndexedCylinderTest) (i : Fin u.arity) :
    2 * Nat.pair (u.slot i).1 (u.slot i).2 + 1 ≤ u.maxCoord :=
  Finset.le_sup (f := fun j : Fin u.arity =>
    2 * Nat.pair (u.slot j).1 (u.slot j).2 + 1) (Finset.mem_univ i)

/-- Real vector space of finite formal linear combinations of time-indexed positive-half
cylinder tests. -/
abbrev SU3CylinderTestSpace := SU3TimeIndexedCylinderTest →₀ ℝ

/-- Lattice one-step forward time translation on `SU3CylinderTestSpace`. -/
noncomputable def su3CylinderShift : SU3CylinderTestSpace →ₗ[ℝ] SU3CylinderTestSpace where
  toFun := Finsupp.mapDomain su3TimeIndexedShift
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' r _ := Finsupp.mapDomain_smul r _

theorem su3CylinderShift_iterate (m : ℕ) (v : SU3CylinderTestSpace) :
    su3CylinderShift^[m] v = Finsupp.mapDomain (su3TimeIndexedShift^[m]) v := by
  induction m generalizing v with
  | zero => simp [Finsupp.mapDomain_id]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      change Finsupp.mapDomain su3TimeIndexedShift
          (Finsupp.mapDomain (su3TimeIndexedShift^[m]) v) =
        Finsupp.mapDomain (su3TimeIndexedShift^[m + 1]) v
      rw [← Finsupp.mapDomain_comp]
      congr 1
      funext u
      exact (Function.iterate_succ_apply' su3TimeIndexedShift m u).symm

/-- Positive-half evaluation of an elementary test on `ℕ → ℝ`. -/
def su3CylinderPosEvalTest (u : SU3TimeIndexedCylinderTest) (x : ℕ → ℝ) : ℝ :=
  u.fn (fun i => x (2 * Nat.pair (u.slot i).1 (u.slot i).2))

/-- Reflected-half evaluation of an elementary test on `ℕ → ℝ`. -/
def su3CylinderRefEvalTest (u : SU3TimeIndexedCylinderTest) (x : ℕ → ℝ) : ℝ :=
  u.fn (fun i => x (2 * Nat.pair (u.slot i).1 (u.slot i).2 + 1))

theorem su3CylinderPosEvalTest_continuous (u : SU3TimeIndexedCylinderTest) :
    Continuous (su3CylinderPosEvalTest u) :=
  u.fn.continuous.comp (continuous_pi fun _ => continuous_apply _)

theorem su3CylinderRefEvalTest_continuous (u : SU3TimeIndexedCylinderTest) :
    Continuous (su3CylinderRefEvalTest u) :=
  u.fn.continuous.comp (continuous_pi fun _ => continuous_apply _)

/-- Positive-half evaluation of `v : SU3CylinderTestSpace` on `ℕ → ℝ`. -/
noncomputable def su3CylinderPosEval (v : SU3CylinderTestSpace) (x : ℕ → ℝ) : ℝ :=
  v.sum fun u c => c * su3CylinderPosEvalTest u x

/-- Reflected-half evaluation of `v : SU3CylinderTestSpace` on `ℕ → ℝ`. -/
noncomputable def su3CylinderRefEval (v : SU3CylinderTestSpace) (x : ℕ → ℝ) : ℝ :=
  v.sum fun u c => c * su3CylinderRefEvalTest u x

/-- Uniform sup-norm bound on `su3CylinderPosEval v` and `su3CylinderRefEval v`, invariant
under `su3CylinderShift`. -/
noncomputable def su3CylinderBound (v : SU3CylinderTestSpace) : ℝ :=
  v.sum fun u c => |c| * ‖u.fn‖

theorem su3CylinderBound_nonneg (v : SU3CylinderTestSpace) :
    0 ≤ su3CylinderBound v := by
  unfold su3CylinderBound
  refine Finset.sum_nonneg fun u _ => ?_
  exact mul_nonneg (abs_nonneg _) (norm_nonneg _)

theorem su3CylinderPosEval_add (v w : SU3CylinderTestSpace) (x : ℕ → ℝ) :
    su3CylinderPosEval (v + w) x = su3CylinderPosEval v x + su3CylinderPosEval w x := by
  unfold su3CylinderPosEval
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem su3CylinderPosEval_smul (r : ℝ) (v : SU3CylinderTestSpace) (x : ℕ → ℝ) :
    su3CylinderPosEval (r • v) x = r * su3CylinderPosEval v x := by
  unfold su3CylinderPosEval
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, Finsupp.mul_sum]

theorem su3CylinderRefEval_add (v w : SU3CylinderTestSpace) (x : ℕ → ℝ) :
    su3CylinderRefEval (v + w) x = su3CylinderRefEval v x + su3CylinderRefEval w x := by
  unfold su3CylinderRefEval
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem su3CylinderRefEval_smul (r : ℝ) (v : SU3CylinderTestSpace) (x : ℕ → ℝ) :
    su3CylinderRefEval (r • v) x = r * su3CylinderRefEval v x := by
  unfold su3CylinderRefEval
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, Finsupp.mul_sum]

theorem su3CylinderPosEval_continuous (v : SU3CylinderTestSpace) :
    Continuous (su3CylinderPosEval v) := by
  unfold su3CylinderPosEval Finsupp.sum
  exact continuous_finset_sum _ fun u _ =>
    continuous_const.mul (su3CylinderPosEvalTest_continuous u)

theorem su3CylinderRefEval_continuous (v : SU3CylinderTestSpace) :
    Continuous (su3CylinderRefEval v) := by
  unfold su3CylinderRefEval Finsupp.sum
  exact continuous_finset_sum _ fun u _ =>
    continuous_const.mul (su3CylinderRefEvalTest_continuous u)

theorem su3CylinderPosEval_abs_le (v : SU3CylinderTestSpace) (x : ℕ → ℝ) :
    |su3CylinderPosEval v x| ≤ su3CylinderBound v := by
  unfold su3CylinderPosEval su3CylinderBound Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (u.fn.norm_coe_le_norm _) (abs_nonneg _)

theorem su3CylinderRefEval_abs_le (v : SU3CylinderTestSpace) (x : ℕ → ℝ) :
    |su3CylinderRefEval v x| ≤ su3CylinderBound v := by
  unfold su3CylinderRefEval su3CylinderBound Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (u.fn.norm_coe_le_norm _) (abs_nonneg _)

theorem su3CylinderPosEval_shift_iterate_abs_le
    (m : ℕ) (v : SU3CylinderTestSpace) (x : ℕ → ℝ) :
    |su3CylinderPosEval (su3CylinderShift^[m] v) x| ≤ su3CylinderBound v := by
  rw [su3CylinderShift_iterate]
  unfold su3CylinderPosEval su3CylinderBound
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  unfold Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hfn := (su3TimeIndexedShift^[m] u).fn.norm_coe_le_norm
    (fun i => x (2 * Nat.pair ((su3TimeIndexedShift^[m] u).slot i).1
      ((su3TimeIndexedShift^[m] u).slot i).2))
  rw [su3TimeIndexedShift_iterate_norm] at hfn
  exact hfn

theorem su3CylinderRefEval_shift_iterate_abs_le
    (m : ℕ) (v : SU3CylinderTestSpace) (x : ℕ → ℝ) :
    |su3CylinderRefEval (su3CylinderShift^[m] v) x| ≤ su3CylinderBound v := by
  rw [su3CylinderShift_iterate]
  unfold su3CylinderRefEval su3CylinderBound
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  unfold Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hfn := (su3TimeIndexedShift^[m] u).fn.norm_coe_le_norm
    (fun i => x (2 * Nat.pair ((su3TimeIndexedShift^[m] u).slot i).1
      ((su3TimeIndexedShift^[m] u).slot i).2 + 1))
  rw [su3TimeIndexedShift_iterate_norm] at hfn
  exact hfn

/-- Finite-prefix `BoundedContinuousFunction (Fin (n + 1) → ℝ) ℝ` realizing positive-half
evaluation of `u : SU3TimeIndexedCylinderTest` whenever `u.maxCoord ≤ n`. -/
def su3CylinderPosPrefixTest (u : SU3TimeIndexedCylinderTest) (n : ℕ) :
    BoundedContinuousFunction (Fin (n + 1) → ℝ) ℝ :=
  u.fn.compContinuous
    ⟨fun y i =>
      if h : 2 * Nat.pair (u.slot i).1 (u.slot i).2 < n + 1 then
        y ⟨2 * Nat.pair (u.slot i).1 (u.slot i).2, h⟩
      else 0,
     continuous_pi fun i => by
       split_ifs
       · exact continuous_apply _
       · exact continuous_const⟩

/-- Finite-prefix `BoundedContinuousFunction (Fin (n + 1) → ℝ) ℝ` realizing reflected-half
evaluation of `u : SU3TimeIndexedCylinderTest` whenever `u.maxCoord ≤ n`. -/
def su3CylinderRefPrefixTest (u : SU3TimeIndexedCylinderTest) (n : ℕ) :
    BoundedContinuousFunction (Fin (n + 1) → ℝ) ℝ :=
  u.fn.compContinuous
    ⟨fun y i =>
      if h : 2 * Nat.pair (u.slot i).1 (u.slot i).2 + 1 < n + 1 then
        y ⟨2 * Nat.pair (u.slot i).1 (u.slot i).2 + 1, h⟩
      else 0,
     continuous_pi fun i => by
       split_ifs
       · exact continuous_apply _
       · exact continuous_const⟩

noncomputable def su3CylinderPosPrefix (v : SU3CylinderTestSpace) (n : ℕ) :
    BoundedContinuousFunction (Fin (n + 1) → ℝ) ℝ :=
  v.sum fun u c => c • su3CylinderPosPrefixTest u n

noncomputable def su3CylinderRefPrefix (v : SU3CylinderTestSpace) (n : ℕ) :
    BoundedContinuousFunction (Fin (n + 1) → ℝ) ℝ :=
  v.sum fun u c => c • su3CylinderRefPrefixTest u n

theorem su3CylinderPosPrefix_apply_sequence
    (v : SU3CylinderTestSpace) (n : ℕ)
    (hv : ∀ u ∈ v.support, u.maxCoord ≤ n) (x : ℕ → ℝ) :
    su3CylinderPosPrefix v n (fun j => x j.1) = su3CylinderPosEval v x := by
  unfold su3CylinderPosPrefix su3CylinderPosEval Finsupp.sum
  simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
    Finset.sum_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1
  dsimp only [su3CylinderPosPrefixTest, su3CylinderPosEvalTest,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
  congr 1
  ext i
  have hlt : 2 * Nat.pair (u.slot i).1 (u.slot i).2 < n + 1 :=
    Nat.lt_succ_of_le (le_trans (u.even_le_maxCoord i) (hv u hu))
  rw [dif_pos hlt]

theorem su3CylinderRefPrefix_apply_sequence
    (v : SU3CylinderTestSpace) (n : ℕ)
    (hv : ∀ u ∈ v.support, u.maxCoord ≤ n) (x : ℕ → ℝ) :
    su3CylinderRefPrefix v n (fun j => x j.1) = su3CylinderRefEval v x := by
  unfold su3CylinderRefPrefix su3CylinderRefEval Finsupp.sum
  simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
    Finset.sum_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1
  dsimp only [su3CylinderRefPrefixTest, su3CylinderRefEvalTest,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
  congr 1
  ext i
  have hlt : 2 * Nat.pair (u.slot i).1 (u.slot i).2 + 1 < n + 1 :=
    Nat.lt_succ_of_le (le_trans (u.odd_le_maxCoord i) (hv u hu))
  rw [dif_pos hlt]

end ShiftCoherentCylinderCarrier

section HeterogeneousContinuumOSGramAndContraction

/-- Positive-half cutoff observable realizing `v : SU3CylinderTestSpace` at cutoff `s`
(`M = s + 2`) for any `rawPos : ∀ k, ℕ → SU3PosHalfObservable (k + 2)`. -/
noncomputable def su3CylinderCutoffPosHalfObs
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (v : SU3CylinderTestSpace) (s : ℕ) :
    SU3PosHalfObservable (s + 2) where
  toFun links := v.sum fun u c =>
    c * u.fn (fun i =>
      Real.tanh ((rawPos s (Nat.pair (u.slot i).1 (u.slot i).2)).toFun links))
  measurable := by
    unfold Finsupp.sum
    refine Finset.measurable_sum _ fun u _ => measurable_const.mul ?_
    refine u.fn.continuous.measurable.comp (measurable_pi_lambda _ fun i => ?_)
    have htanh : Continuous Real.tanh := by
      have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [heq]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
    exact htanh.measurable.comp (rawPos s (Nat.pair (u.slot i).1 (u.slot i).2)).measurable
  bounded := by
    refine ⟨su3CylinderBound v, fun links => ?_⟩
    unfold su3CylinderBound Finsupp.sum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun u _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (u.fn.norm_coe_le_norm _) (abs_nonneg _)
  supported := fun l₁ l₂ hEq => by
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun u _ => ?_
    refine congrArg (v u * ·) (congrArg u.fn (funext fun i => congrArg Real.tanh ?_))
    exact (rawPos s (Nat.pair (u.slot i).1 (u.slot i).2)).supported l₁ l₂ hEq

/-- Bridge theorem: integrating any finite-prefix bounded continuous function of `Fin (n + 1) → ℝ`
evaluated on `ℕ → ℝ` against `su3HeterogeneousContinuumGlobalMeasure` equals the weak limit
along `diagonal.subsequence` of the cutoff Gibbs integrals. -/
theorem su3_heterogeneous_globalMeasure_prefix_tendsto
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (n : ℕ) (g : BoundedContinuousFunction (Fin (n + 1) → ℝ) ℝ) :
    Tendsto
      (fun k : ℕ =>
        let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
        ∫ links,
          g (fun j : Fin (n + 1) =>
            Real.tanh (su3PairedRawObservable rawPos s j.1 links))
          ∂((su3FiniteWilsonProbability (2 * (s + 2)) (β s) (hβ s) :
              ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * (s + 2)))) :
            Measure (FourDimensionalGroupLinks SU3Matrix (2 * (s + 2)))))
      atTop
      (𝓝 (∫ x : ℕ → ℝ, g (fun j : Fin (n + 1) => x j.1)
        ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos))) := by
  let src := su3HeterogeneousNormMomentSource β hβ rawPos
  have hconv :
      Tendsto
        (fun k : ℕ =>
          ∫ y : Fin (n + 1) → ℝ, g y
            ∂((src.family.marginal (n + 1) (src.diagonal.subsequence k) :
                ProbabilityMeasure (Fin (n + 1) → ℝ)) :
              Measure (Fin (n + 1) → ℝ)))
        atTop
        (𝓝 (∫ y : Fin (n + 1) → ℝ, g y
          ∂((src.diagonal.limit (n + 1) : ProbabilityMeasure (Fin (n + 1) → ℝ)) :
            Measure (Fin (n + 1) → ℝ)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).1
      (su3HeterogeneousContinuumDiagonal_converges β hβ rawPos (n + 1)) g
  have hlim :
      (∫ y : Fin (n + 1) → ℝ, g y
        ∂((src.diagonal.limit (n + 1) : ProbabilityMeasure (Fin (n + 1) → ℝ)) :
          Measure (Fin (n + 1) → ℝ))) =
      (∫ x : ℕ → ℝ, g (fun j : Fin (n + 1) => x j.1)
        ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos)) := by
    let gIic : BoundedContinuousFunction ((i : Finset.Iic n) → ℝ) ℝ :=
      g.compContinuous ⟨realIicToFinSucc n, real_iic_to_fin_succ_continuous n⟩
    have hcomp :
        (fun x : ℕ → ℝ => g (fun j : Fin (n + 1) => x j.1)) =
          fun x => gIic (frestrictLe n x) := by
      funext x
      rfl
    rw [hcomp]
    rw [← MeasureTheory.integral_map (measurable_frestrictLe n).aemeasurable
      gIic.continuous.measurable.aestronglyMeasurable]
    rw [su3HeterogeneousContinuumGlobalMeasure_prefix β hβ rawPos n]
    change
      (∫ y : Fin (n + 1) → ℝ, g y
        ∂((src.diagonal.limit (n + 1) : ProbabilityMeasure (Fin (n + 1) → ℝ)) :
          Measure (Fin (n + 1) → ℝ))) =
      ∫ z : (i : Finset.Iic n) → ℝ, gIic z
        ∂(Measure.map (realFinSuccToIic n)
          ((src.diagonal.limit (n + 1) : ProbabilityMeasure (Fin (n + 1) → ℝ)) :
            Measure (Fin (n + 1) → ℝ)))
    rw [MeasureTheory.integral_map
      (real_fin_succ_to_iic_continuous n).measurable.aemeasurable
      gIic.continuous.measurable.aestronglyMeasurable]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [gIic, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [real_iic_to_fin_succ_to_iic]
  rw [← hlim]
  refine hconv.congr fun k => ?_
  let s := src.diagonal.subsequence k
  let μGibbs : Measure (FourDimensionalGroupLinks SU3Matrix (2 * (s + 2))) :=
    ((su3FiniteWilsonProbability (2 * (s + 2)) (β s) (hβ s) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * (s + 2)))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * (s + 2))))
  let cubeMap :=
    su3HeterogeneousCutoffTanhCubeMap (su3PairedRawObservable rawPos) s
  have hcubeMeas : Measurable cubeMap :=
    su3HeterogeneousCutoffTanhCubeMap_measurable
      (su3PairedRawObservable rawPos) (su3PairedRawObservable_measurable rawPos) s
  let prefMap : SU3HeterogeneousCylinderState → (Fin (n + 1) → ℝ) :=
    countableObservablePrefix (fun i z => su3HeterogeneousCylinderCoordinate i z) (n + 1)
  have hprefMeas : Measurable prefMap :=
    countable_observable_prefix_measurable _
      (fun i => (su3HeterogeneousCylinderCoordinate i).continuous.measurable) (n + 1)
  have hmarg :
      ((src.family.marginal (n + 1) s : ProbabilityMeasure (Fin (n + 1) → ℝ)) :
        Measure (Fin (n + 1) → ℝ)) =
      μGibbs.map (prefMap ∘ cubeMap) := by
    change Measure.map prefMap (Measure.map cubeMap μGibbs) = μGibbs.map (prefMap ∘ cubeMap)
    exact Measure.map_map hprefMeas hcubeMeas
  change (∫ y : Fin (n + 1) → ℝ, g y ∂_) = _
  rw [hmarg, MeasureTheory.integral_map (hprefMeas.comp hcubeMeas).aemeasurable
    g.continuous.measurable.aestronglyMeasurable]
  congr 1

/-- Unconditional continuum OS Gram bilinear form on `SU3CylinderTestSpace` under the
heterogeneous continuum measure `su3HeterogeneousContinuumGlobalMeasure`. -/
noncomputable def su3HeterogeneousContinuumOSGramBilin
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    LinearMap.BilinForm ℝ SU3CylinderTestSpace :=
  let μInf := su3HeterogeneousContinuumGlobalMeasure β hβ rawPos
  have hint : ∀ v w : SU3CylinderTestSpace,
      Integrable (fun x : ℕ → ℝ => su3CylinderRefEval v x * su3CylinderPosEval w x) μInf := by
    intro v w
    refine Integrable.of_bound
      ((su3CylinderRefEval_continuous v).mul (su3CylinderPosEval_continuous w)).measurable.aestronglyMeasurable
      (su3CylinderBound v * su3CylinderBound w)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (su3CylinderRefEval_abs_le v x) (su3CylinderPosEval_abs_le w x)
      (abs_nonneg _) (su3CylinderBound_nonneg v)
  LinearMap.mk₂ ℝ
    (fun v w => ∫ x : ℕ → ℝ, su3CylinderRefEval v x * su3CylinderPosEval w x ∂μInf)
    (fun v₁ v₂ w => by
      dsimp only
      have heq : (fun x : ℕ → ℝ => su3CylinderRefEval (v₁ + v₂) x * su3CylinderPosEval w x) =
          (fun x => su3CylinderRefEval v₁ x * su3CylinderPosEval w x +
                    su3CylinderRefEval v₂ x * su3CylinderPosEval w x) := by
        funext x
        rw [su3CylinderRefEval_add, add_mul]
      rw [heq, integral_add (hint v₁ w) (hint v₂ w)])
    (fun r v w => by
      dsimp only
      have heq : (fun x : ℕ → ℝ => su3CylinderRefEval (r • v) x * su3CylinderPosEval w x) =
          (fun x => r * (su3CylinderRefEval v x * su3CylinderPosEval w x)) := by
        funext x
        rw [su3CylinderRefEval_smul, mul_assoc]
      rw [heq, integral_const_mul]; rfl)
    (fun v w₁ w₂ => by
      dsimp only
      have heq : (fun x : ℕ → ℝ => su3CylinderRefEval v x * su3CylinderPosEval (w₁ + w₂) x) =
          (fun x => su3CylinderRefEval v x * su3CylinderPosEval w₁ x +
                    su3CylinderRefEval v x * su3CylinderPosEval w₂ x) := by
        funext x
        rw [su3CylinderPosEval_add, mul_add]
      rw [heq, integral_add (hint v w₁) (hint v w₂)])
    (fun r v w => by
      dsimp only
      have heq : (fun x : ℕ → ℝ => su3CylinderRefEval v x * su3CylinderPosEval (r • w) x) =
          (fun x => r * (su3CylinderRefEval v x * su3CylinderPosEval w x)) := by
        funext x
        rw [su3CylinderPosEval_smul]; ring
      rw [heq, integral_const_mul]; rfl)

/-- Cutoff-to-continuum convergence of the reflected Gram pairing on `SU3CylinderTestSpace`
along the existing diagonal subsequence. -/
theorem su3_heterogeneous_continuum_gram_tendsto
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (v w : SU3CylinderTestSpace) :
    Tendsto
      (fun k : ℕ =>
        let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
        (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).gram
          (su3CylinderCutoffPosHalfObs rawPos w s)
          (su3CylinderCutoffPosHalfObs rawPos v s))
      atTop
      (𝓝 (su3HeterogeneousContinuumOSGramBilin β hβ rawPos v w)) := by
  let n : ℕ :=
    max (v.support.sup SU3TimeIndexedCylinderTest.maxCoord)
      (w.support.sup SU3TimeIndexedCylinderTest.maxCoord)
  have hv : ∀ u ∈ v.support, u.maxCoord ≤ n :=
    fun u hu => le_trans (Finset.le_sup hu) (le_max_left _ _)
  have hw : ∀ u ∈ w.support, u.maxCoord ≤ n :=
    fun u hu => le_trans (Finset.le_sup hu) (le_max_right _ _)
  let g : BoundedContinuousFunction (Fin (n + 1) → ℝ) ℝ :=
    su3CylinderRefPrefix v n * su3CylinderPosPrefix w n
  have hbridge := su3_heterogeneous_globalMeasure_prefix_tendsto β hβ rawPos n g
  have hlim_eq :
      (∫ x : ℕ → ℝ, g (fun j : Fin (n + 1) => x j.1)
        ∂(su3HeterogeneousContinuumGlobalMeasure β hβ rawPos)) =
      su3HeterogeneousContinuumOSGramBilin β hβ rawPos v w := by
    congr 1
    funext x
    dsimp only [g, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    rw [su3CylinderRefPrefix_apply_sequence v n hv x,
      su3CylinderPosPrefix_apply_sequence w n hw x]
  rw [hlim_eq] at hbridge
  refine hbridge.congr fun k => ?_
  let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
  change (∫ links, g (fun j : Fin (n + 1) =>
      Real.tanh (su3PairedRawObservable rawPos s j.1 links)) ∂_) =
    ∫ links, (su3CylinderCutoffPosHalfObs rawPos w s).toFun links *
      (su3CylinderCutoffPosHalfObs rawPos v s).toFun (su3SiteTimeReflectLinks (2 * (s + 2)) links) ∂_
  congr 1
  funext links
  dsimp only [g, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
  have href :
      su3CylinderRefPrefix v n
          (fun j : Fin (n + 1) =>
            Real.tanh (su3PairedRawObservable rawPos s j.1 links)) =
        (su3CylinderCutoffPosHalfObs rawPos v s).toFun
          (su3SiteTimeReflectLinks (2 * (s + 2)) links) := by
    unfold su3CylinderRefPrefix su3CylinderCutoffPosHalfObs Finsupp.sum
    simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
      Finset.sum_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    dsimp only [su3CylinderRefPrefixTest, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk]
    refine congrArg (v u * ·) (congrArg u.fn (funext fun i => ?_))
    have hlt : 2 * Nat.pair (u.slot i).1 (u.slot i).2 + 1 < n + 1 :=
      Nat.lt_succ_of_le (le_trans (u.odd_le_maxCoord i) (hv u hu))
    rw [dif_pos hlt]
    exact congrArg Real.tanh (su3PairedRawObservable_odd rawPos s _ links)
  have hpos :
      su3CylinderPosPrefix w n
          (fun j : Fin (n + 1) =>
            Real.tanh (su3PairedRawObservable rawPos s j.1 links)) =
        (su3CylinderCutoffPosHalfObs rawPos w s).toFun links := by
    unfold su3CylinderPosPrefix su3CylinderCutoffPosHalfObs Finsupp.sum
    simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
      Finset.sum_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    dsimp only [su3CylinderPosPrefixTest, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk]
    refine congrArg (w u * ·) (congrArg u.fn (funext fun i => ?_))
    have hlt : 2 * Nat.pair (u.slot i).1 (u.slot i).2 < n + 1 :=
      Nat.lt_succ_of_le (le_trans (u.even_le_maxCoord i) (hw u hu))
    rw [dif_pos hlt]
    exact congrArg Real.tanh (su3PairedRawObservable_even rawPos s _ links)
  rw [href, hpos, mul_comm]

/-- Unconditional continuum OS2 positivity on `SU3CylinderTestSpace`. -/
theorem su3_heterogeneous_continuum_os_gram_positive
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (v : SU3CylinderTestSpace) :
    0 ≤ su3HeterogeneousContinuumOSGramBilin β hβ rawPos v v := by
  have ht := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos v v
  refine ge_of_tendsto ht (Filter.Eventually.of_forall fun k => ?_)
  let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
  exact (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).positive _

/-- Unconditional continuum OS Gram symmetry on `SU3CylinderTestSpace`. -/
theorem su3_heterogeneous_continuum_os_gram_symm
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    (su3HeterogeneousContinuumOSGramBilin β hβ rawPos).IsSymm := by
  refine ⟨fun v w => ?_⟩
  have h1 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos v w
  have h2 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos w v
  have h2' :
      Tendsto
        (fun k : ℕ =>
          let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
          (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).gram
            (su3CylinderCutoffPosHalfObs rawPos w s)
            (su3CylinderCutoffPosHalfObs rawPos v s))
        atTop
        (𝓝 (su3HeterogeneousContinuumOSGramBilin β hβ rawPos w v)) := by
    refine h2.congr fun k => ?_
    let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
    exact (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).symmetric.eq _ _
  exact tendsto_nhds_unique h1 h2'

/-- Unconditionally inhabited continuum `OSGramData` on `SU3CylinderTestSpace` for the
heterogeneous literal `SU(3)` continuum probability law. -/
noncomputable def su3HeterogeneousContinuumOSGramData
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2)) :
    OSGramData SU3CylinderTestSpace where
  gram := su3HeterogeneousContinuumOSGramBilin β hβ rawPos
  positive := su3_heterogeneous_continuum_os_gram_positive β hβ rawPos
  symmetric := su3_heterogeneous_continuum_os_gram_symm β hβ rawPos

private theorem su3CylinderCutoffPosHalfObs_shift_step
    (base : ℕ → SU3WindowObservable)
    (v : SU3CylinderTestSpace) (s : ℕ)
    (hs : ∀ u ∈ v.support, ∀ i : Fin u.arity,
      (u.slot i).2 + 1 + (base (u.slot i).1).radius ≤ s + 2)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * (s + 2))) :
    (su3CylinderCutoffPosHalfObs (su3ShiftCoherentRawPos base) (su3CylinderShift v) s).toFun links =
      (su3CylinderCutoffPosHalfObs (su3ShiftCoherentRawPos base) v s).toFun
        (su3TimeShiftLinks (2 * (s + 2)) links) := by
  dsimp only [su3CylinderCutoffPosHalfObs, su3CylinderShift, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun u hu => ?_
  refine congrArg (v u * ·) (congrArg u.fn (funext fun i => congrArg Real.tanh ?_))
  dsimp only [su3TimeIndexedShift]
  exact su3ShiftCoherentRawPos_step base s (u.slot i).1 (u.slot i).2 (hs u hu i) links

/-- Cutoff shift-symmetry for `su3ShiftCoherentRawPos base` once the cutoff half-length
`s + 2` clears all time-window radii of `v` and `w` plus one shift step. -/
theorem su3_shift_coherent_continuum_shift_symm
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable)
    (v w : SU3CylinderTestSpace) :
    (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).gram
        (su3CylinderShift v) w =
      (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).gram
        v (su3CylinderShift w) := by
  let rawPos := su3ShiftCoherentRawPos base
  let Kmax : ℕ :=
    max
      (v.support.sup fun u => Finset.univ.sup fun i : Fin u.arity =>
        (u.slot i).2 + 1 + (base (u.slot i).1).radius)
      (w.support.sup fun u => Finset.univ.sup fun i : Fin u.arity =>
        (u.slot i).2 + 1 + (base (u.slot i).1).radius)
  have h1 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos (su3CylinderShift v) w
  have h2 := su3_heterogeneous_continuum_gram_tendsto β hβ rawPos v (su3CylinderShift w)
  have heq_tail :
      ∀ k : ℕ, Kmax ≤ k →
        (let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
         (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).gram
           (su3CylinderCutoffPosHalfObs rawPos w s)
           (su3CylinderCutoffPosHalfObs rawPos (su3CylinderShift v) s)) =
        (let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
         (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).gram
           (su3CylinderCutoffPosHalfObs rawPos (su3CylinderShift w) s)
           (su3CylinderCutoffPosHalfObs rawPos v s)) := by
    intro k hk
    let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
    have hs_ge : Kmax ≤ s :=
      le_trans hk ((su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.strictMono.id_le k)
    have hv_bound : ∀ u ∈ v.support, ∀ i : Fin u.arity,
        (u.slot i).2 + 1 + (base (u.slot i).1).radius ≤ s + 2 := fun u hu i => by
      have hslot1 : (u.slot i).2 + 1 + (base (u.slot i).1).radius ≤
          Finset.univ.sup (fun j : Fin u.arity =>
            (u.slot j).2 + 1 + (base (u.slot j).1).radius) :=
        Finset.le_sup (f := fun j : Fin u.arity =>
          (u.slot j).2 + 1 + (base (u.slot j).1).radius) (Finset.mem_univ i)
      have hslot2 :
          Finset.univ.sup (fun j : Fin u.arity =>
            (u.slot j).2 + 1 + (base (u.slot j).1).radius) ≤ Kmax :=
        (Finset.le_sup (f := fun w' : SU3TimeIndexedCylinderTest =>
          Finset.univ.sup fun j : Fin w'.arity =>
            (w'.slot j).2 + 1 + (base (w'.slot j).1).radius) hu).trans (le_max_left _ _)
      omega
    have hw_bound : ∀ u ∈ w.support, ∀ i : Fin u.arity,
        (u.slot i).2 + 1 + (base (u.slot i).1).radius ≤ s + 2 := fun u hu i => by
      have hslot1 : (u.slot i).2 + 1 + (base (u.slot i).1).radius ≤
          Finset.univ.sup (fun j : Fin u.arity =>
            (u.slot j).2 + 1 + (base (u.slot j).1).radius) :=
        Finset.le_sup (f := fun j : Fin u.arity =>
          (u.slot j).2 + 1 + (base (u.slot j).1).radius) (Finset.mem_univ i)
      have hslot2 :
          Finset.univ.sup (fun j : Fin u.arity =>
            (u.slot j).2 + 1 + (base (u.slot j).1).radius) ≤ Kmax :=
        (Finset.le_sup (f := fun w' : SU3TimeIndexedCylinderTest =>
          Finset.univ.sup fun j : Fin w'.arity =>
            (w'.slot j).2 + 1 + (base (w'.slot j).1).radius) hu).trans (le_max_right _ _)
      omega
    have hv_step := su3CylinderCutoffPosHalfObs_shift_step base v s hv_bound
    have hw_step := su3CylinderCutoffPosHalfObs_shift_step base w s hw_bound
    let μGibbs : Measure (FourDimensionalGroupLinks SU3Matrix (2 * (s + 2))) :=
      ((su3FiniteWilsonProbability (2 * (s + 2)) (β s) (hβ s) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * (s + 2)))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * (s + 2))))
    let fv := su3CylinderCutoffPosHalfObs rawPos v s
    let fw := su3CylinderCutoffPosHalfObs rawPos w s
    change
      (∫ links, (su3CylinderCutoffPosHalfObs rawPos w s).toFun links *
          (su3CylinderCutoffPosHalfObs rawPos (su3CylinderShift v) s).toFun
            (su3SiteTimeReflectLinks (2 * (s + 2)) links) ∂μGibbs) =
      (∫ links, (su3CylinderCutoffPosHalfObs rawPos (su3CylinderShift w) s).toFun links *
          (su3CylinderCutoffPosHalfObs rawPos v s).toFun
            (su3SiteTimeReflectLinks (2 * (s + 2)) links) ∂μGibbs)
    let g : FourDimensionalGroupLinks SU3Matrix (2 * (s + 2)) → ℝ :=
      fun links =>
        fw.toFun links *
          fv.toFun (su3SiteTimeReflectLinks (2 * (s + 2)) (su3TimeShiftInvLinks (2 * (s + 2)) links))
    have hlhs :
        (fun links => (su3CylinderCutoffPosHalfObs rawPos w s).toFun links *
          (su3CylinderCutoffPosHalfObs rawPos (su3CylinderShift v) s).toFun
            (su3SiteTimeReflectLinks (2 * (s + 2)) links)) = g := by
      funext links
      dsimp only [g, fw, fv]
      rw [hv_step (su3SiteTimeReflectLinks (2 * (s + 2)) links),
        su3TimeShiftLinks_timeReflect_intertwine]
    have hrhs :
        (fun links => (su3CylinderCutoffPosHalfObs rawPos (su3CylinderShift w) s).toFun links *
          (su3CylinderCutoffPosHalfObs rawPos v s).toFun
            (su3SiteTimeReflectLinks (2 * (s + 2)) links)) =
        (fun links => g (su3TimeShiftLinks (2 * (s + 2)) links)) := by
      funext links
      dsimp only [g, fw, fv]
      rw [hw_step links, su3TimeShiftInvLinks_left_inv]
    rw [hlhs, hrhs]
    exact (su3_wilson_gibbs_timeShift_expectation_invariant (2 * (s + 2)) (β s) (hβ s) g).symm
  have h1' :
      Tendsto
        (fun k : ℕ =>
          let s := (su3HeterogeneousNormMomentSource β hβ rawPos).diagonal.subsequence k
          (su3SiteHyperplaneOSGramData (s + 2) (β s) (hβ s)).gram
            (su3CylinderCutoffPosHalfObs rawPos (su3CylinderShift w) s)
            (su3CylinderCutoffPosHalfObs rawPos v s))
        atTop
        (𝓝 ((su3HeterogeneousContinuumOSGramData β hβ rawPos).gram (su3CylinderShift v) w)) :=
    h1.congr' (Filter.eventually_atTop.2 ⟨Kmax, heq_tail⟩)
  exact tendsto_nhds_unique h1' h2

/-- Uniform `2^n`-orbit bound on `su3HeterogeneousContinuumOSGramData` for `su3CylinderShift`. -/
theorem su3_shift_coherent_continuum_orbit_bound
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (rawPos : ∀ k : ℕ, ℕ → SU3PosHalfObservable (k + 2))
    (v : SU3CylinderTestSpace) :
    ∃ C : ℝ, ∀ n : ℕ,
      (su3HeterogeneousContinuumOSGramData β hβ rawPos).gram
          (su3CylinderShift^[2 ^ n] v) (su3CylinderShift^[2 ^ n] v) ≤ C := by
  refine ⟨(su3CylinderBound v) ^ 2, fun n => ?_⟩
  let μInf := su3HeterogeneousContinuumGlobalMeasure β hβ rawPos
  change ∫ x : ℕ → ℝ,
      su3CylinderRefEval (su3CylinderShift^[2 ^ n] v) x *
        su3CylinderPosEval (su3CylinderShift^[2 ^ n] v) x ∂μInf ≤ (su3CylinderBound v) ^ 2
  have hpt : ∀ x : ℕ → ℝ,
      su3CylinderRefEval (su3CylinderShift^[2 ^ n] v) x *
        su3CylinderPosEval (su3CylinderShift^[2 ^ n] v) x ≤ (su3CylinderBound v) ^ 2 := by
    intro x
    calc
      _ ≤ |su3CylinderRefEval (su3CylinderShift^[2 ^ n] v) x *
            su3CylinderPosEval (su3CylinderShift^[2 ^ n] v) x| := le_abs_self _
      _ = |su3CylinderRefEval (su3CylinderShift^[2 ^ n] v) x| *
            |su3CylinderPosEval (su3CylinderShift^[2 ^ n] v) x| := abs_mul _ _
      _ ≤ su3CylinderBound v * su3CylinderBound v :=
          mul_le_mul (su3CylinderRefEval_shift_iterate_abs_le (2 ^ n) v x)
            (su3CylinderPosEval_shift_iterate_abs_le (2 ^ n) v x)
            (abs_nonneg _) (su3CylinderBound_nonneg v)
      _ = (su3CylinderBound v) ^ 2 := (sq _).symm
  have hint :
      Integrable
        (fun x : ℕ → ℝ =>
          su3CylinderRefEval (su3CylinderShift^[2 ^ n] v) x *
            su3CylinderPosEval (su3CylinderShift^[2 ^ n] v) x)
        μInf := by
    refine Integrable.of_bound
      ((su3CylinderRefEval_continuous _).mul (su3CylinderPosEval_continuous _)).measurable.aestronglyMeasurable
      ((su3CylinderBound v) ^ 2)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ su3CylinderBound v * su3CylinderBound v :=
          mul_le_mul (su3CylinderRefEval_shift_iterate_abs_le (2 ^ n) v x)
            (su3CylinderPosEval_shift_iterate_abs_le (2 ^ n) v x)
            (abs_nonneg _) (su3CylinderBound_nonneg v)
      _ = (su3CylinderBound v) ^ 2 := (sq _).symm
  calc
    ∫ x : ℕ → ℝ, _ ∂μInf ≤ ∫ _ : ℕ → ℝ, (su3CylinderBound v) ^ 2 ∂μInf :=
      integral_mono hint (integrable_const _) hpt
    _ = (su3CylinderBound v) ^ 2 := by simp

/-- **Unconditional same-object continuum OS contraction** for the one-step lattice shift
`su3CylinderShift` on the literal `SU(3)` heterogeneous continuum measure
`su3HeterogeneousContinuumGlobalMeasure β hβ (su3ShiftCoherentRawPos base)`. -/
theorem su3_shift_coherent_continuum_contraction_step
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable)
    (v : SU3CylinderTestSpace) :
    (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).gram
        (su3CylinderShift v) (su3CylinderShift v) ≤
      (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).gram v v :=
  os_gram_contraction_of_symm_of_orbit_bound
    (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base))
    su3CylinderShift
    (su3_shift_coherent_continuum_shift_symm β hβ base)
    (su3_shift_coherent_continuum_orbit_bound β hβ (su3ShiftCoherentRawPos base))
    v

/-- **Unconditional same-object continuum OS contraction** for every discrete lattice time
`t : ℕ` (`su3CylinderShift ^ₗ t`). -/
theorem su3_shift_coherent_continuum_contraction
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable)
    (t : ℕ) (v : SU3CylinderTestSpace) :
    (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).gram
        ((su3CylinderShift ^ t) v) ((su3CylinderShift ^ t) v) ≤
      (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).gram v v := by
  induction t generalizing v with
  | zero =>
      simp
  | succ t ih =>
      rw [pow_succ']
      exact (su3_shift_coherent_continuum_contraction_step β hβ base _).trans (ih v)

/-- Unconditionally inhabited discrete OS contraction semigroup on the completed Hilbert space
`(su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert`. -/
noncomputable def su3ContinuumHilbertSemigroup
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ) :
    (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert →L[ℝ]
      (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert :=
  (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).hilbertTranslation
    (su3CylinderShift ^ t)
    (su3_shift_coherent_continuum_contraction β hβ base t)

theorem su3ContinuumHilbertSemigroup_zero
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) :
    su3ContinuumHilbertSemigroup β hβ base 0 =
      ContinuousLinearMap.id ℝ
        (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert :=
  (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).hilbertTranslation_zero
    (fun t => su3CylinderShift ^ t)
    (su3_shift_coherent_continuum_contraction β hβ base)
    (fun v => by simp)

theorem su3ContinuumHilbertSemigroup_add
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (s t : ℕ) :
    su3ContinuumHilbertSemigroup β hβ base (s + t) =
      (su3ContinuumHilbertSemigroup β hβ base s).comp
        (su3ContinuumHilbertSemigroup β hβ base t) :=
  (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).hilbertTranslation_add
    (fun k => su3CylinderShift ^ k)
    (su3_shift_coherent_continuum_contraction β hβ base)
    (fun a b v => by
      change (su3CylinderShift ^ (a + b)) v = (su3CylinderShift ^ a) ((su3CylinderShift ^ b) v)
      rw [pow_add]
      rfl)
    s t

/-- Each discrete time step of `su3ContinuumHilbertSemigroup` is a contraction of norm `≤ 1`. -/
theorem su3ContinuumHilbertSemigroup_norm_le
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x : (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert) :
    ‖su3ContinuumHilbertSemigroup β hβ base t x‖ ≤ ‖x‖ := by
  let data := su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_le
        (continuous_norm.comp (su3ContinuumHilbertSemigroup β hβ base t).continuous)
        continuous_norm
  | ih q =>
      change ‖data.hilbertTranslation (su3CylinderShift ^ t)
          (su3_shift_coherent_continuum_contraction β hβ base t)
          (UniformSpace.Completion.coe' q)‖ ≤
        ‖(UniformSpace.Completion.coe' q : data.Hilbert)‖
      rw [data.hilbertTranslation_coe]
      rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact data.quotientTranslation_norm_le _ _ q

/-- Each discrete time step of `su3ContinuumHilbertSemigroup` is symmetric on the
completed OS Hilbert space. -/
theorem su3ContinuumHilbertSemigroup_symm
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x y : (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert) :
    ⟪su3ContinuumHilbertSemigroup β hβ base t x, y⟫_ℝ =
      ⟪x, su3ContinuumHilbertSemigroup β hβ base t y⟫_ℝ := by
  let data := su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq
        (Continuous.inner (su3ContinuumHilbertSemigroup β hβ base t).continuous continuous_const)
        (Continuous.inner continuous_id continuous_const)
  | ih qx =>
      induction y using UniformSpace.Completion.induction_on with
      | hp =>
          exact isClosed_eq
            (Continuous.inner continuous_const continuous_id)
            (Continuous.inner continuous_const (su3ContinuumHilbertSemigroup β hβ base t).continuous)
      | ih qy =>
          change ⟪data.hilbertTranslation (su3CylinderShift ^ t)
                (su3_shift_coherent_continuum_contraction β hβ base t)
                (UniformSpace.Completion.coe' qx),
              (UniformSpace.Completion.coe' qy : data.Hilbert)⟫_ℝ =
            ⟪(UniformSpace.Completion.coe' qx : data.Hilbert),
              data.hilbertTranslation (su3CylinderShift ^ t)
                (su3_shift_coherent_continuum_contraction β hβ base t)
                (UniformSpace.Completion.coe' qy)⟫_ℝ
          rw [data.hilbertTranslation_coe, data.hilbertTranslation_coe]
          rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
          refine Quotient.inductionOn₂ qx qy fun u v => ?_
          change data.gram ((su3CylinderShift ^ t) u) v = data.gram u ((su3CylinderShift ^ t) v)
          induction t generalizing u v with
          | zero => rfl
          | succ t iht =>
              rw [pow_succ]
              change data.gram ((su3CylinderShift ^ t) (su3CylinderShift u)) v =
                data.gram u ((su3CylinderShift ^ t) (su3CylinderShift v))
              rw [iht (su3CylinderShift u) v, su3_shift_coherent_continuum_shift_symm]
              congr 1
              change (su3CylinderShift * su3CylinderShift ^ t) v =
                (su3CylinderShift ^ t * su3CylinderShift) v
              rw [← pow_succ, pow_succ']

/-- Even discrete time steps `2 * t` are positive operators on the completed OS Hilbert space. -/
theorem su3ContinuumHilbertSemigroup_even_nonneg
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (base : ℕ → SU3WindowObservable) (t : ℕ)
    (x : (su3HeterogeneousContinuumOSGramData β hβ (su3ShiftCoherentRawPos base)).Hilbert) :
    0 ≤ ⟪x, su3ContinuumHilbertSemigroup β hβ base (2 * t) x⟫_ℝ := by
  have heq : 2 * t = t + t := two_mul t
  rw [heq, su3ContinuumHilbertSemigroup_add, ContinuousLinearMap.comp_apply]
  rw [← su3ContinuumHilbertSemigroup_symm β hβ base t]
  exact real_inner_self_nonneg

end HeterogeneousContinuumOSGramAndContraction

end RequestProject.YangMills
