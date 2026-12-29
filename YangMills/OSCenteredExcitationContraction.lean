import Mathlib
import YangMills.OSCenteredExcitationSector

/-!
# Uniform Operator-Norm Contraction from Dense Iterated Orbit Decay

This module upgrades pointwise/per-vector exponential decay of a symmetric discrete
semigroup on a dense subset of a real inner product space (such as the centered
range `OSGramData.centeredRawVector` in `vacuumOrthogonalSubmodule Ω`) to a
uniform operator-norm contraction on the entire Hilbert sector.

## Mechanism

For any symmetric continuous linear operator `S : H →L[ℝ] H` on a real inner
product space `H` and any `v : H`, repeated Cauchy–Schwarz gives

  `(‖S v‖ ^ 2) ^ (2 ^ n) ≤ (‖v‖ ^ 2) ^ (2 ^ n - 1) * ⟪v, (S^[2 ^ (n + 1)]) v⟫_ℝ`

for every `n : ℕ`. If `0 ≤ λ` and a fixed vector `v` satisfies a `v`-dependent
diagonal orbit bound `∃ C, ∀ n, ⟪v, (S^[2 ^ (n + 1)]) v⟫_ℝ ≤ C * (λ ^ 2) ^ (2 ^ n)`,
taking the `2^n`-th root limit kills the `v`-dependent constant `C` and forces
`‖S v‖ ≤ λ * ‖v‖`. Extending from a dense subset `D ⊆ H` by continuity yields
`‖S‖ ≤ λ`, and semigroup composition yields `‖T t‖ ≤ λ ^ t` for all `t : ℕ`.

## Source attribution

- Osterwalder–Schrader reflection positivity and transfer semigroup:
  K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's functions*,
  Comm. Math. Phys. 31 (1973), 83–112, DOI: `10.1007/BF01645738`;
  Comm. Math. Phys. 42 (1975), 281–305, DOI: `10.1007/BF01608978`.
- Glimm–Jaffe repeated Cauchy–Schwarz contraction argument (see also
  `os_gram_iterated_cauchy_schwarz_pow` in
  `LiteralSU3HeterogeneousContinuumContraction.lean` and
  `dense_half_rate_forces_spectral_window_zero` in
  `HalfRateSpectralNoPollution.lean`):
  J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*,
  2nd ed., Springer (1987), ISBN: `978-0-387-96477-5`.
- The Hilbert-space specialization, dense-subset continuity extension, and
  uniform semigroup norm bounds below are DASHI formalizations.
-/

namespace RequestProject.YangMills

open Filter
open scoped Topology InnerProductSpace

section GenericHilbertRepeatedCauchySchwarz

/-- Iterate symmetry for any symmetric continuous linear operator on a real inner product space. -/
theorem symmetric_clm_iterate_symm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H)
    (hSymm : ∀ x y : H, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (m : ℕ) (x y : H) :
    ⟪(S^[m]) x, y⟫_ℝ = ⟪x, (S^[m]) y⟫_ℝ := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      rw [hSymm ((S^[m]) x) y, ih x (S y)]

/-- Quadratic inner-product identity `‖(S^[m]) x‖ ^ 2 = ⟪x, (S^[2 * m]) x⟫_ℝ` for symmetric `S`. -/
theorem symmetric_clm_iterate_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H)
    (hSymm : ∀ x y : H, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (m : ℕ) (x : H) :
    ‖(S^[m]) x‖ ^ 2 = ⟪x, (S^[2 * m]) x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, symmetric_clm_iterate_symm S hSymm m]
  rw [← Function.iterate_add_apply, two_mul]

/-- Repeated Cauchy–Schwarz step along powers of two:
`(‖S v‖ ^ 2) ^ (2 ^ n) ≤ (‖v‖ ^ 2) ^ (2 ^ n - 1) * ‖(S^[2 ^ n]) v‖ ^ 2`. -/
theorem symmetric_clm_iterated_cauchy_schwarz_pow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H)
    (hSymm : ∀ x y : H, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (v : H) (n : ℕ) :
    (‖S v‖ ^ 2) ^ (2 ^ n) ≤ (‖v‖ ^ 2) ^ (2 ^ n - 1) * ‖(S^[2 ^ n]) v‖ ^ 2 := by
  have hstep : ∀ m : ℕ,
      (‖(S^[m]) v‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖(S^[2 * m]) v‖ ^ 2 := by
    intro m
    rw [symmetric_clm_iterate_norm_sq S hSymm m v]
    have hcs := abs_real_inner_le_norm v ((S^[2 * m]) v)
    have hsq : ⟪v, (S^[2 * m]) v⟫_ℝ ^ 2 ≤ (‖v‖ * ‖(S^[2 * m]) v‖) ^ 2 := by
      have habs : |⟪v, (S^[2 * m]) v⟫_ℝ| ^ 2 ≤ (‖v‖ * ‖(S^[2 * m]) v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
      simpa [sq_abs] using habs
    simpa [mul_pow] using hsq
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hv0 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
      have hs1 : 0 ≤ ‖S v‖ ^ 2 := sq_nonneg _
      have hpow_nonneg : 0 ≤ (‖S v‖ ^ 2) ^ (2 ^ n) := pow_nonneg hs1 _
      have hsq :
          ((‖S v‖ ^ 2) ^ (2 ^ n)) ^ 2 ≤
            ((‖v‖ ^ 2) ^ (2 ^ n - 1) * ‖(S^[2 ^ n]) v‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ hpow_nonneg ih 2
      have hpow_eq :
          (‖S v‖ ^ 2) ^ (2 ^ (n + 1)) = ((‖S v‖ ^ 2) ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ 2 n, pow_mul]
      have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hexp : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by
        rw [pow_succ]
        omega
      have hmul_step :
          (‖v‖ ^ 2) ^ (2 * (2 ^ n - 1)) * (‖(S^[2 ^ n]) v‖ ^ 2) ^ 2 ≤
            (‖v‖ ^ 2) ^ (2 * (2 ^ n - 1)) *
              (‖v‖ ^ 2 * ‖(S^[2 * 2 ^ n]) v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hstep (2 ^ n)) (pow_nonneg hv0 _)
      rw [hpow_eq]
      calc
        ((‖S v‖ ^ 2) ^ (2 ^ n)) ^ 2
            ≤ ((‖v‖ ^ 2) ^ (2 ^ n - 1) * ‖(S^[2 ^ n]) v‖ ^ 2) ^ 2 := hsq
        _ = (‖v‖ ^ 2) ^ (2 * (2 ^ n - 1)) * (‖(S^[2 ^ n]) v‖ ^ 2) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ n - 1) 2]
        _ ≤ (‖v‖ ^ 2) ^ (2 * (2 ^ n - 1)) *
              (‖v‖ ^ 2 * ‖(S^[2 * 2 ^ n]) v‖ ^ 2) := hmul_step
        _ = (‖v‖ ^ 2) ^ (2 ^ (n + 1) - 1) * ‖(S^[2 ^ (n + 1)]) v‖ ^ 2 := by
              rw [← mul_assoc, ← pow_succ, hexp, Nat.mul_comm 2 (2 ^ n), ← pow_succ]

/-- Inner-product form of repeated Cauchy–Schwarz for symmetric `S : H →L[ℝ] H`:
`(‖S v‖ ^ 2) ^ (2 ^ n) ≤ (‖v‖ ^ 2) ^ (2 ^ n - 1) * ⟪v, (S^[2 ^ (n + 1)]) v⟫_ℝ`. -/
theorem symmetric_clm_iterated_inner_pow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H)
    (hSymm : ∀ x y : H, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (v : H) (n : ℕ) :
    (‖S v‖ ^ 2) ^ (2 ^ n) ≤
      (‖v‖ ^ 2) ^ (2 ^ n - 1) * ⟪v, (S^[2 ^ (n + 1)]) v⟫_ℝ := by
  have h := symmetric_clm_iterated_cauchy_schwarz_pow S hSymm v n
  rw [symmetric_clm_iterate_norm_sq S hSymm (2 ^ n) v] at h
  rwa [show 2 * 2 ^ n = 2 ^ (n + 1) by rw [pow_succ, mul_comm]] at h

/-- Pointwise norm scaling on a single vector `v` from an arbitrary `v`-dependent exponential
bound on the dyadic diagonal matrix elements `⟪v, (S^[2 ^ (n + 1)]) v⟫_ℝ`. -/
theorem symmetric_clm_norm_le_of_orbit_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H)
    (hSymm : ∀ x y : H, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (lam : ℝ) (hlam : 0 ≤ lam) (v : H)
    (hOrbit : ∃ C : ℝ, ∀ n : ℕ, ⟪v, (S^[2 ^ (n + 1)]) v⟫_ℝ ≤ C * (lam ^ 2) ^ (2 ^ n)) :
    ‖S v‖ ≤ lam * ‖v‖ := by
  rcases hOrbit with ⟨C, hC⟩
  have hsq : ‖S v‖ ^ 2 ≤ (lam * ‖v‖) ^ 2 := by
    rcases eq_or_lt_of_le (sq_nonneg ‖v‖) with hzero | hvpos
    · have h1 := symmetric_clm_iterated_inner_pow S hSymm v 1
      rw [← hzero] at h1
      simp only [pow_one, Nat.reduceSub, zero_mul] at h1
      have hSq0 : ‖S v‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (‖S v‖ ^ 2)]) (sq_nonneg _)
      rw [hSq0]
      exact sq_nonneg _
    · rcases eq_or_lt_of_le hlam with rfl | hlamPos
      · have h0 := symmetric_clm_iterated_inner_pow S hSymm v 0
        have hC0 := hC 0
        simp only [pow_zero, pow_one, Nat.sub_self, zero_pow (Nat.succ_ne_zero 1), mul_zero,
          one_mul] at h0 hC0
        have hSq0 : ‖S v‖ ^ 2 = 0 := le_antisymm (h0.trans hC0) (sq_nonneg _)
        rw [hSq0]
        simp
      · by_contra hgt
        push_neg at hgt
        have hden_pos : 0 < lam ^ 2 * ‖v‖ ^ 2 := mul_pos (sq_pos_of_pos hlamPos) hvpos
        let ρ : ℝ := ‖S v‖ ^ 2 / (lam ^ 2 * ‖v‖ ^ 2)
        have hlamv : (lam * ‖v‖) ^ 2 = lam ^ 2 * ‖v‖ ^ 2 := mul_pow lam ‖v‖ 2
        have hρ : 1 < ρ := (one_lt_div hden_pos).2 (by rwa [← hlamv])
        have htend : Tendsto (fun n : ℕ => ρ ^ n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hρ
        obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.1 htend (C / ‖v‖ ^ 2 + 1)).exists
        have hpow_cs := symmetric_clm_iterated_inner_pow S hSymm v n
        have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hv0_pow : 0 ≤ (‖v‖ ^ 2) ^ (2 ^ n - 1) := pow_nonneg (sq_nonneg _) _
        have hpow_le :
            (‖S v‖ ^ 2) ^ (2 ^ n) ≤ (‖v‖ ^ 2) ^ (2 ^ n - 1) * (C * (lam ^ 2) ^ (2 ^ n)) :=
          hpow_cs.trans (mul_le_mul_of_nonneg_left (hC n) hv0_pow)
        have hden_pow_pos : 0 < (lam ^ 2 * ‖v‖ ^ 2) ^ (2 ^ n) := pow_pos hden_pos _
        have hρ_le : ρ ^ (2 ^ n) ≤ C / ‖v‖ ^ 2 := by
          rw [div_pow, div_le_div_iff₀ hden_pow_pos hvpos]
          calc
            (‖S v‖ ^ 2) ^ (2 ^ n) * ‖v‖ ^ 2
                ≤ ((‖v‖ ^ 2) ^ (2 ^ n - 1) * (C * (lam ^ 2) ^ (2 ^ n))) * ‖v‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
            _ = C * ((lam ^ 2) ^ (2 ^ n) * ((‖v‖ ^ 2) ^ (2 ^ n - 1) * ‖v‖ ^ 2)) := by ring
            _ = C * (lam ^ 2 * ‖v‖ ^ 2) ^ (2 ^ n) := by
                  rw [← pow_succ, Nat.sub_add_cancel h2n_pos, mul_pow]
        have hmono : ρ ^ n ≤ ρ ^ (2 ^ n) :=
          pow_le_pow_right₀ hρ.le (Nat.lt_two_pow_self.le)
        linarith
  nlinarith [norm_nonneg (S v), norm_nonneg v, mul_nonneg hlam (norm_nonneg v)]

/-- Continuity extension from a dense subset `D ⊆ H`: if every vector in `D` satisfies a
dyadic diagonal orbit decay bound with rate `lam` (with vector-dependent prefactor `C_v`),
then `‖S‖ ≤ lam` globally on `H`. -/
theorem symmetric_clm_opNorm_le_of_dense_orbit_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H)
    (hSymm : ∀ x y : H, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (D : Set H) (hDense : Dense D)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hOrbit : ∀ v ∈ D, ∃ C : ℝ, ∀ n : ℕ, ⟪v, (S^[2 ^ (n + 1)]) v⟫_ℝ ≤ C * (lam ^ 2) ^ (2 ^ n)) :
    ‖S‖ ≤ lam := by
  have hDenseLe : ∀ v ∈ D, ‖S v‖ ≤ lam * ‖v‖ := fun v hv =>
    symmetric_clm_norm_le_of_orbit_bound S hSymm lam hlam v (hOrbit v hv)
  have hClosed : IsClosed {x : H | ‖S x‖ ≤ lam * ‖x‖} :=
    isClosed_le (continuous_norm.comp S.continuous) (continuous_const.mul continuous_norm)
  have hAll : ∀ x : H, ‖S x‖ ≤ lam * ‖x‖ := by
    intro x
    have hx : x ∈ ({x : H | ‖S x‖ ≤ lam * ‖x‖} : Set H) := by
      have hsub : closure D ⊆ {x : H | ‖S x‖ ≤ lam * ‖x‖} :=
        closure_minimal hDenseLe hClosed
      rw [hDense.closure_eq] at hsub
      exact hsub (Set.mem_univ x)
    exact hx
  exact S.opNorm_le_bound hlam hAll

/-- Semigroup operator-norm decay on `H`: given a discrete semigroup `T : ℕ → H →L[ℝ] H`
whose step `T 1` is symmetric and satisfies `T-orbit` bounds on a dense subset `D ⊆ H`,
every step `T t` satisfies `‖T t‖ ≤ lam ^ t`, `‖T t x‖ ≤ lam ^ t * ‖x‖`, and
`|⟪x, T t y⟫_ℝ| ≤ lam ^ t * ‖x‖ * ‖y‖` for all `x, y : H`. -/
theorem symmetric_semigroup_opNorm_le_of_dense_orbit_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ℕ → H →L[ℝ] H)
    (hZero : T 0 = ContinuousLinearMap.id ℝ H)
    (hAdd : ∀ s t : ℕ, T (s + t) = (T s).comp (T t))
    (hSymm1 : ∀ x y : H, ⟪T 1 x, y⟫_ℝ = ⟪x, T 1 y⟫_ℝ)
    (D : Set H) (hDense : Dense D)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hOrbit : ∀ v ∈ D, ∃ C : ℝ, ∀ n : ℕ, ⟪v, T (2 ^ (n + 1)) v⟫_ℝ ≤ C * (lam ^ 2) ^ (2 ^ n))
    (t : ℕ) :
    ‖T t‖ ≤ lam ^ t := by
  have hIter : ∀ m : ℕ, (T 1)^[m] = fun x => T m x := by
    intro m
    funext x
    induction m with
    | zero =>
        simp [hZero]
    | succ m ih =>
        rw [Function.iterate_succ_apply', ih, show m + 1 = 1 + m by omega, hAdd 1 m]
        rfl
  have hStep1 : ‖T 1‖ ≤ lam := by
    refine symmetric_clm_opNorm_le_of_dense_orbit_bound (T 1) hSymm1 D hDense lam hlam ?_
    intro v hv
    obtain ⟨C, hC⟩ := hOrbit v hv
    refine ⟨C, fun n => ?_⟩
    rw [hIter (2 ^ (n + 1))]
    exact hC n
  induction t with
  | zero =>
      rw [hZero, pow_zero]
      exact (ContinuousLinearMap.id ℝ H).opNorm_le_bound (by norm_num) (fun x => by simp)
  | succ t ih =>
      rw [hAdd t 1, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ih hStep1 (norm_nonneg _) (pow_nonneg hlam t))

end GenericHilbertRepeatedCauchySchwarz

end RequestProject.YangMills
