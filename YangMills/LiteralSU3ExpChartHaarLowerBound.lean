import YangMills.LiteralSU3HaarBallLowerBound

/-!
# Quantitative Literal SU(3) One-Link Haar-Ball Lower Bound via 8D Exponential Chart

External source attribution:
* K. G. Wilson, "Confinement of Quarks",
  Physical Review D 10 (1974), 2445--2459.
  DOI: 10.1103/PhysRevD.10.2445.
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
  2nd ed., Graduate Texts in Mathematics 222, Springer, 2015.
  DOI: 10.1007/978-3-319-13467-3
  (exponential parameterization of compact matrix Lie groups and Lie algebra `su(3)`).
* Mathlib unitary C*-algebra exponential chart `Unitary.openPartialHomeomorph`
  (`Mathlib.Analysis.CStarAlgebra.Unitary.Connected`) and Hermitian matrix spectral theorem
  `Matrix.IsHermitian.spectral_theorem` (`Mathlib.Analysis.Matrix.Spectrum`).

DASHI formalization boundary:
1. Constructs an explicit 8-dimensional real linear parameterization `su3HermMatrix` of
   traceless Hermitian `3 × 3` complex matrices (`i • su(3) ≅ Fin 8 → ℝ`) and its left-inverse
   coordinate map `su3CoordsOfMatrix`.
2. Defines the literal `SU(3)` exponential chart `su3ExpChart : (Fin 8 → ℝ) → SU3Matrix`
   via `selfAdjoint.expUnitary` and `Matrix.toEuclideanCLM`, proving `det = 1` from the
   Hermitian spectral theorem.
3. Defines the local inverse `su3LogCoords : SU3Matrix → (Fin 8 → ℝ)` via
   `Unitary.argSelfAdjoint`, proving both `su3ExpChart (su3LogCoords U) = U` with
   `‖su3LogCoords U‖_∞ ≤ 2` on `su3ClassCostBall (1 / 6)` (using `|∑ λᵢ| < π < 2π` to
   force `trace = 0`), and `su3LogCoords (su3ExpChart v) = v` on the `L²`-operator ball
   of radius `π`.
4. Proves the global unitary Lipschitz bound `‖exp(iH₁) - exp(iH₂)‖_op ≤ ‖H₁ - H₂‖_op`
   via unitary power telescoping `U^n - V^n` and the exponential power-series tail bound,
   yielding `su3ClassCost ((su3ExpChart w)⁻¹ * su3ExpChart v) ≤ 9 * ‖v - w‖_∞^2`.
5. Covers `[-2, 2]^8` by `N^8` subcubes (`N = ⌊12 / √r⌋ + 1`) and compares Haar volumes via
   left-invariance of `compactGroupNativeHaar SU3Matrix`, proving the quantitative one-link
   8D lower bound `su3HaarBallLowerCoeff * r^4 ≤ (compactGroupNativeHaar SU3Matrix (su3ClassCostBall r)).toReal`
   for all `0 < r ≤ 1 / 6` with explicit `su3HaarBallLowerCoeff > 0`.
6. Keeps Wilson Peierls/RG, `β → ∞` uniformity, physical-time `C₀`/generator, continuum mass
   gap, `D1`/`E1`/`D2`/`N1`, and Clay promotion fail-closed and unassumed.
-/

namespace RequestProject.YangMills

open Complex MeasureTheory NormedSpace

/-- Operator algebra on `ℂ^3` used as the C*-algebra carrier for `SU(3)` exponential charts. -/
abbrev SU3Op := EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)

/-- Star-algebra equivalence identifying `3 × 3` complex matrices with operators on `ℂ^3`. -/
noncomputable abbrev su3ToOp : Matrix (Fin 3) (Fin 3) ℂ ≃⋆ₐ[ℂ] SU3Op :=
  Matrix.toEuclideanCLM

private lemma su3_basis_vec_norm (j : Fin 3) :
    ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin 3))‖ = 1 := by
  have hsq :
      ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ)]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin 3))]

/-- Operator-norm squared is bounded above by the Frobenius norm squared. -/
theorem su3_op_norm_sq_le_frobenius_sq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖su3ToOp M‖ ^ 2 ≤ su3FrobeniusSq M := by
  have hfrob : 0 ≤ su3FrobeniusSq M := by
    unfold su3FrobeniusSq
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hop : ‖su3ToOp M‖ ≤ Real.sqrt (su3FrobeniusSq M) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt hfrob]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ) (su3ToOp M x),
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ) x]
    have hrow : ∀ i : Fin 3,
        ‖(su3ToOp M x) i‖ ^ 2 ≤
          (∑ j : Fin 3, ((M i j).re ^ 2 + (M i j).im ^ 2)) * (∑ j : Fin 3, ‖x j‖ ^ 2) := by
      intro i
      have hent : (su3ToOp M x) i = ∑ j : Fin 3, M i j * x j := by
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      rw [hent]
      have htri : ‖∑ j : Fin 3, M i j * x j‖ ≤ ∑ j : Fin 3, ‖M i j‖ * ‖x j‖ := by
        calc ‖∑ j : Fin 3, M i j * x j‖
            ≤ ∑ j : Fin 3, ‖M i j * x j‖ := norm_sum_le _ _
          _ = ∑ j : Fin 3, ‖M i j‖ * ‖x j‖ := by
              refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      have hsq1 :
          ‖∑ j : Fin 3, M i j * x j‖ ^ 2 ≤ (∑ j : Fin 3, ‖M i j‖ * ‖x j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs :
          (∑ j : Fin 3, ‖M i j‖ * ‖x j‖) ^ 2 ≤
            (∑ j : Fin 3, ‖M i j‖ ^ 2) * (∑ j : Fin 3, ‖x j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖x j‖)
      have hnorm :
          (∑ j : Fin 3, ‖M i j‖ ^ 2) =
            ∑ j : Fin 3, ((M i j).re ^ 2 + (M i j).im ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [← hnorm]
      exact hsq1.trans hcs
    calc (∑ i : Fin 3, ‖(su3ToOp M x) i‖ ^ 2)
        ≤ ∑ i : Fin 3,
            (∑ j : Fin 3, ((M i j).re ^ 2 + (M i j).im ^ 2)) * (∑ j : Fin 3, ‖x j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin 3, ∑ j : Fin 3, ((M i j).re ^ 2 + (M i j).im ^ 2)) *
            (∑ j : Fin 3, ‖x j‖ ^ 2) := by
          rw [← Finset.sum_mul]
      _ = su3FrobeniusSq M * ∑ j : Fin 3, ‖x j‖ ^ 2 := rfl
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [Real.sq_sqrt hfrob] at hsq
  exact hsq

/-- Frobenius norm squared is bounded above by `3` times the operator-norm squared. -/
theorem su3_frobenius_sq_le_three_mul_op_norm_sq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3FrobeniusSq M ≤ 3 * ‖su3ToOp M‖ ^ 2 := by
  have hcol : ∀ j : Fin 3,
      (∑ i : Fin 3, ((M i j).re ^ 2 + (M i j).im ^ 2)) ≤ ‖su3ToOp M‖ ^ 2 := by
    intro j
    let ej : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
    have hej : ‖ej‖ = 1 := su3_basis_vec_norm j
    have hact : ∀ i : Fin 3, (su3ToOp M ej) i = M i j := by
      intro i
      simp [ej, Matrix.ofLp_toEuclideanCLM, Matrix.col_apply]
    have hnormSq :
        (∑ i : Fin 3, ((M i j).re ^ 2 + (M i j).im ^ 2)) = ‖su3ToOp M ej‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hact i, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hnormSq]
    have hle : ‖su3ToOp M ej‖ ≤ ‖su3ToOp M‖ * ‖ej‖ := (su3ToOp M).le_opNorm ej
    rw [hej, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  unfold su3FrobeniusSq
  rw [Finset.sum_comm]
  calc (∑ j : Fin 3, ∑ i : Fin 3, ((M i j).re ^ 2 + (M i j).im ^ 2))
      ≤ ∑ _j : Fin 3, ‖su3ToOp M‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = 3 * ‖su3ToOp M‖ ^ 2 := by simp [Finset.sum_const]

private lemma su3_entry_norm_le_op_norm (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    ‖M i j‖ ≤ ‖su3ToOp M‖ := by
  let ej : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := su3_basis_vec_norm j
  have hact : (su3ToOp M ej) i = M i j := by
    simp [ej, Matrix.ofLp_toEuclideanCLM, Matrix.col_apply]
  have h1 : ‖M i j‖ ^ 2 ≤ ‖su3ToOp M ej‖ ^ 2 := by
    rw [← hact, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ)]
    exact Finset.single_le_sum (f := fun k => ‖(su3ToOp M ej) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖su3ToOp M ej‖ ≤ ‖su3ToOp M‖ := by
    simpa [hej] using (su3ToOp M).le_opNorm ej
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2))

private def su3HermMatrixFun (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => (v 6 : ℂ)
    | 1, 1 => (v 7 : ℂ)
    | 2, 2 => (-(v 6 + v 7) : ℂ)
    | 0, 1 => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
    | 1, 0 => (v 0 : ℂ) - (v 1 : ℂ) * Complex.I
    | 0, 2 => (v 2 : ℂ) + (v 3 : ℂ) * Complex.I
    | 2, 0 => (v 2 : ℂ) - (v 3 : ℂ) * Complex.I
    | 1, 2 => (v 4 : ℂ) + (v 5 : ℂ) * Complex.I
    | 2, 1 => (v 4 : ℂ) - (v 5 : ℂ) * Complex.I
    | _, _ => 0

/--
Explicit 8-dimensional `ℝ`-linear embedding of `Fin 8 → ℝ` into `3 × 3` complex matrices,
parameterizing the traceless Hermitian space `i • su(3)`.
-/
def su3HermMatrix : (Fin 8 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun := su3HermMatrixFun
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su3HermMatrixFun] <;> ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su3HermMatrixFun] <;> ring

theorem su3_herm_matrix_isHermitian (v : Fin 8 → ℝ) :
    (su3HermMatrix v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su3HermMatrix, su3HermMatrixFun, Matrix.conjTranspose_apply, Complex.ext_iff]

theorem su3_herm_matrix_trace (v : Fin 8 → ℝ) :
    (su3HermMatrix v).trace = 0 := by
  unfold Matrix.trace Matrix.diag
  rw [Fin.sum_univ_three]
  simp [su3HermMatrix, su3HermMatrixFun]
  ring

theorem su3_herm_matrix_frobenius_sq_le (v : Fin 8 → ℝ) {B : ℝ}
    (hB : ∀ k : Fin 8, |v k| ≤ B) :
    su3FrobeniusSq (su3HermMatrix v) ≤ 18 * B ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg (v 0)).trans (hB 0)
  have hsq : ∀ k : Fin 8, v k ^ 2 ≤ B ^ 2 := fun k => by
    have := pow_le_pow_left₀ (abs_nonneg (v k)) (hB k) 2
    simpa [sq_abs] using this
  unfold su3FrobeniusSq
  simp only [Fin.sum_univ_three, su3HermMatrix, LinearMap.coe_mk, AddHom.coe_mk,
    su3HermMatrixFun, Matrix.of_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, neg_zero]
  have h01 : v 0 ^ 2 + v 1 ^ 2 ≤ 2 * B ^ 2 := by linarith [hsq 0, hsq 1]
  have h23 : v 2 ^ 2 + v 3 ^ 2 ≤ 2 * B ^ 2 := by linarith [hsq 2, hsq 3]
  have h45 : v 4 ^ 2 + v 5 ^ 2 ≤ 2 * B ^ 2 := by linarith [hsq 4, hsq 5]
  have h67 : v 6 ^ 2 + v 7 ^ 2 + (v 6 + v 7) ^ 2 ≤ 6 * B ^ 2 := by
    have hcross : (v 6 + v 7) ^ 2 ≤ 2 * (v 6 ^ 2 + v 7 ^ 2) := by
      nlinarith [sq_nonneg (v 6 - v 7)]
    linarith [hsq 6, hsq 7]
  nlinarith [h01, h23, h45, h67]

/-- Coordinate readout from a `3 × 3` matrix onto `Fin 8 → ℝ`. -/
def su3CoordsOfMatrix (H : Matrix (Fin 3) (Fin 3) ℂ) : Fin 8 → ℝ :=
  ![(H 0 1).re, (H 0 1).im, (H 0 2).re, (H 0 2).im,
    (H 1 2).re, (H 1 2).im, (H 0 0).re, (H 1 1).re]

theorem su3_herm_matrix_coords_eq
    {H : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : H.IsHermitian) (htr : H.trace = 0) :
    su3HermMatrix (su3CoordsOfMatrix H) = H := by
  have h00im : (H 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h11im : (H 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h22eq : H 2 2 = -(H 0 0 + H 1 1) := by
    have htr' : H 0 0 + H 1 1 + H 2 2 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc] using htr
    linear_combination htr'
  have h10eq : H 1 0 = star (H 0 1) := by
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h20eq : H 2 0 = star (H 0 2) := by
    have := congrFun (congrFun hH 2) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h21eq : H 2 1 = star (H 1 2) := by
    have := congrFun (congrFun hH 2) 1
    simpa [Matrix.conjTranspose_apply] using this.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su3HermMatrix, su3HermMatrixFun, su3CoordsOfMatrix,
      h10eq, h20eq, h21eq, h22eq, Complex.ext_iff, h00im, h11im]

theorem su3_coords_of_matrix_abs_le (H : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 8) :
    |su3CoordsOfMatrix H k| ≤ ‖su3ToOp H‖ := by
  fin_cases k
  all_goals
    dsimp [su3CoordsOfMatrix]
  · exact (Complex.abs_re_le_norm (H 0 1)).trans (su3_entry_norm_le_op_norm H 0 1)
  · exact (Complex.abs_im_le_norm (H 0 1)).trans (su3_entry_norm_le_op_norm H 0 1)
  · exact (Complex.abs_re_le_norm (H 0 2)).trans (su3_entry_norm_le_op_norm H 0 2)
  · exact (Complex.abs_im_le_norm (H 0 2)).trans (su3_entry_norm_le_op_norm H 0 2)
  · exact (Complex.abs_re_le_norm (H 1 2)).trans (su3_entry_norm_le_op_norm H 1 2)
  · exact (Complex.abs_im_le_norm (H 1 2)).trans (su3_entry_norm_le_op_norm H 1 2)
  · exact (Complex.abs_re_le_norm (H 0 0)).trans (su3_entry_norm_le_op_norm H 0 0)
  · exact (Complex.abs_re_le_norm (H 1 1)).trans (su3_entry_norm_le_op_norm H 1 1)

theorem su3_coords_of_su3_herm_matrix (v : Fin 8 → ℝ) :
    su3CoordsOfMatrix (su3HermMatrix v) = v := by
  ext k
  fin_cases k <;> simp [su3CoordsOfMatrix, su3HermMatrix, su3HermMatrixFun]

private noncomputable def su3MatrixToSelfAdjoint
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    selfAdjoint SU3Op :=
  ⟨su3ToOp H, by
    change star (su3ToOp H) = su3ToOp H
    rw [← map_star, Matrix.star_eq_conjTranspose, hH.eq]⟩

private noncomputable def su3MatrixToUnitary (U : SU3Matrix) : unitary SU3Op :=
  ⟨su3ToOp U.1, by
    rw [Unitary.mem_iff]
    constructor
    · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff').mp U.prop.1, map_one]
    · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff).mp U.prop.1, map_one]⟩

private lemma su3_exp_diagonal_op (μ : Fin 3 → ℂ) :
    NormedSpace.exp (su3ToOp (Matrix.diagonal μ)) =
      su3ToOp (Matrix.diagonal (fun i => Complex.exp (μ i))) := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  let E : Fin 3 → SU3Op := fun i => su3ToOp (Matrix.diagonal (Pi.single i (1 : ℂ)))
  have hdiag_decomp : ∀ ν : Fin 3 → ℂ,
      su3ToOp (Matrix.diagonal ν) = ν 0 • E 0 + ν 1 • E 1 + ν 2 • E 2 := by
    intro ν
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext m n
    fin_cases m <;> fin_cases n <;> simp [Matrix.diagonal]
  have hpow : ∀ n : ℕ,
      (su3ToOp (Matrix.diagonal μ)) ^ n =
        (μ 0 ^ n) • E 0 + (μ 1 ^ n) • E 1 + (μ 2 ^ n) • E 2 := by
    intro n
    rw [← map_pow, Matrix.diagonal_pow, hdiag_decomp]
    rfl
  have hterm : ∀ i : Fin 3,
      HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * μ i ^ n) • E i) (Complex.exp (μ i) • E i) := by
    intro i
    have h1 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * μ i ^ n) (Complex.exp (μ i)) := by
      rw [Complex.exp_eq_exp_ℂ]
      refine (NormedSpace.expSeries_div_hasSum_exp (μ i)).congr_fun fun n => ?_
      ring
    exact h1.smul_const (E i)
  have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
  have hhas :
      HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (su3ToOp (Matrix.diagonal μ)) ^ n)
        (Complex.exp (μ 0) • E 0 + Complex.exp (μ 1) • E 1 + Complex.exp (μ 2) • E 2) := by
    refine hsum.congr_fun fun n => ?_
    rw [hpow n, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [hhas.tsum_eq, hdiag_decomp (fun i => Complex.exp (μ i))]

private lemma su3_expUnitary_matrix_eq_spectral
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    su3ToOp.symm ((selfAdjoint.expUnitary (su3MatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) =
      (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) *
        Matrix.diagonal (fun i => Complex.exp (Complex.I * (hH.eigenvalues i : ℂ))) *
        star (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  let W := hH.eigenvectorUnitary
  let d : Fin 3 → ℂ := Complex.ofReal ∘ hH.eigenvalues
  have hspec : H = (W : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let w : unitary SU3Op :=
    ⟨su3ToOp (W : Matrix (Fin 3) (Fin 3) ℂ), by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff').mp W.prop, map_one]
      · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff).mp W.prop, map_one]⟩
  let wu : SU3Opˣ :=
    ⟨(w : SU3Op), star (w : SU3Op),
      Unitary.coe_mul_star_self w, Unitary.coe_star_mul_self w⟩
  have hwu_inv : ((wu⁻¹ : SU3Opˣ) : SU3Op) = star (w : SU3Op) := rfl
  have hdiag_smul : Complex.I • Matrix.diagonal d =
      Matrix.diagonal (fun i => Complex.I * d i) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hconj :
      Complex.I • su3ToOp H =
        (wu : SU3Op) * su3ToOp (Matrix.diagonal (fun i => Complex.I * d i)) * (wu⁻¹ : SU3Opˣ) := by
    calc Complex.I • su3ToOp H
        = Complex.I • (su3ToOp (W : Matrix (Fin 3) (Fin 3) ℂ) *
            su3ToOp (Matrix.diagonal d) * su3ToOp (star (W : Matrix (Fin 3) (Fin 3) ℂ))) := by
            rw [hspec, map_mul, map_mul]
      _ = (wu : SU3Op) * (Complex.I • su3ToOp (Matrix.diagonal d)) * (wu⁻¹ : SU3Opˣ) := by
            rw [hwu_inv, ← map_star]
            change Complex.I • ((su3ToOp ↑W * su3ToOp (Matrix.diagonal d)) * su3ToOp (star ↑W)) =
              (su3ToOp ↑W * (Complex.I • su3ToOp (Matrix.diagonal d))) * su3ToOp (star ↑W)
            rw [← smul_mul_assoc Complex.I (su3ToOp ↑W * su3ToOp (Matrix.diagonal d))
                (su3ToOp (star ↑W)),
              ← mul_smul_comm Complex.I (su3ToOp ↑W) (su3ToOp (Matrix.diagonal d))]
      _ = (wu : SU3Op) * su3ToOp (Matrix.diagonal (fun i => Complex.I * d i)) * (wu⁻¹ : SU3Opˣ) := by
            rw [← map_smul, hdiag_smul]
  have hexp :
      ((selfAdjoint.expUnitary (su3MatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) =
        (wu : SU3Op) *
          su3ToOp (Matrix.diagonal (fun i => Complex.exp (Complex.I * d i))) *
          (wu⁻¹ : SU3Opˣ) := by
    change NormedSpace.exp (Complex.I • su3ToOp H) = _
    rw [hconj, NormedSpace.exp_units_conj, su3_exp_diagonal_op]
  have hsymm := congrArg su3ToOp.symm hexp
  rw [map_mul, map_mul, hwu_inv, ← map_star, StarAlgEquiv.symm_apply_apply,
    StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply] at hsymm
  exact hsymm

private lemma su3_hermitian_trace_eq_sum_eigenvalues
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    H.trace = ((∑ i : Fin 3, hH.eigenvalues i : ℝ) : ℂ) := by
  let W := hH.eigenvectorUnitary
  let d : Fin 3 → ℂ := Complex.ofReal ∘ hH.eigenvalues
  have hspec : H = (W : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  calc H.trace
      = ((W : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal d *
          star (W : Matrix (Fin 3) (Fin 3) ℂ)).trace := by rw [← hspec]
    _ = (star (W : Matrix (Fin 3) (Fin 3) ℂ) * (W : Matrix (Fin 3) (Fin 3) ℂ) *
          Matrix.diagonal d).trace := by
          rw [Matrix.trace_mul_cycle (W : Matrix (Fin 3) (Fin 3) ℂ) (Matrix.diagonal d)
            (star (W : Matrix (Fin 3) (Fin 3) ℂ))]
    _ = (Matrix.diagonal d).trace := by
          rw [(Matrix.mem_unitaryGroup_iff').mp W.prop, Matrix.one_mul]
    _ = ((∑ i : Fin 3, hH.eigenvalues i : ℝ) : ℂ) := by
          simp [Matrix.trace_diagonal, d]

private lemma su3_hermitian_eigenvalues_le_op_norm
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (i : Fin 3) :
    |hH.eigenvalues i| ≤ ‖su3ToOp H‖ := by
  let W := hH.eigenvectorUnitary
  let d : Fin 3 → ℂ := Complex.ofReal ∘ hH.eigenvalues
  have hspec : H = (W : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hdiag : Matrix.diagonal d =
      star (W : Matrix (Fin 3) (Fin 3) ℂ) * H * (W : Matrix (Fin 3) (Fin 3) ℂ) := by
    calc Matrix.diagonal d
        = (star (W : Matrix (Fin 3) (Fin 3) ℂ) * (W : Matrix (Fin 3) (Fin 3) ℂ)) *
            Matrix.diagonal d * (star (W : Matrix (Fin 3) (Fin 3) ℂ) *
              (W : Matrix (Fin 3) (Fin 3) ℂ)) := by
            rw [(Matrix.mem_unitaryGroup_iff').mp W.prop, Matrix.one_mul, Matrix.mul_one]
      _ = star (W : Matrix (Fin 3) (Fin 3) ℂ) * H * (W : Matrix (Fin 3) (Fin 3) ℂ) := by
            rw [hspec]
            simp only [Matrix.mul_assoc]
  let w : unitary SU3Op :=
    ⟨su3ToOp (W : Matrix (Fin 3) (Fin 3) ℂ), by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff').mp W.prop, map_one]
      · rw [← map_star, ← map_mul, (Matrix.mem_unitaryGroup_iff).mp W.prop, map_one]⟩
  have hdiag_norm : ‖su3ToOp (Matrix.diagonal d)‖ = ‖su3ToOp H‖ := by
    rw [hdiag, map_mul, map_mul, map_star]
    change ‖(star w : unitary SU3Op) * su3ToOp H * w‖ = ‖su3ToOp H‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hent : |hH.eigenvalues i| ≤ ‖su3ToOp (Matrix.diagonal d)‖ := by
    have h1 := su3_entry_norm_le_op_norm (Matrix.diagonal d) i i
    simpa [d, Matrix.diagonal_apply_eq] using h1
  exact hent.trans_eq hdiag_norm

private lemma su3_expUnitary_det_eq
    {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    (su3ToOp.symm ((selfAdjoint.expUnitary (su3MatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op)).det =
      Complex.exp (Complex.I * H.trace) := by
  let W := hH.eigenvectorUnitary
  have htr : H.trace = ∑ i : Fin 3, (hH.eigenvalues i : ℂ) := by
    rw [su3_hermitian_trace_eq_sum_eigenvalues hH, Complex.ofReal_sum]
  rw [su3_expUnitary_matrix_eq_spectral hH, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, mul_assoc, mul_comm (∏ i, _), ← mul_assoc, ← Matrix.det_mul,
    (Matrix.mem_unitaryGroup_iff).mp W.prop, Matrix.det_one, one_mul,
    ← Complex.exp_sum, htr, Finset.mul_sum]

/--
Literal 8-dimensional `SU(3)` exponential chart `v ↦ exp(i * su3HermMatrix v)`
taking values directly in `SU3Matrix := Matrix.specialUnitaryGroup (Fin 3) ℂ`.
-/
noncomputable def su3ExpChart (v : Fin 8 → ℝ) : SU3Matrix :=
  let hH := su3_herm_matrix_isHermitian v
  let u := selfAdjoint.expUnitary (su3MatrixToSelfAdjoint hH)
  let M : Matrix (Fin 3) (Fin 3) ℂ := su3ToOp.symm (u : SU3Op)
  ⟨M, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      have hu : (u : SU3Op) * star (u : SU3Op) = 1 := Unitary.coe_mul_star_self u
      have hsymm := congrArg su3ToOp.symm hu
      rw [map_mul, map_star, map_one] at hsymm
      exact hsymm
    · rw [su3_expUnitary_det_eq hH, su3_herm_matrix_trace v, mul_zero, Complex.exp_zero]⟩

private lemma su3_expChart_op_eq (v : Fin 8 → ℝ) :
    su3ToOp (su3ExpChart v).1 =
      NormedSpace.exp (Complex.I • su3ToOp (su3HermMatrix v)) := by
  change su3ToOp (su3ToOp.symm ((selfAdjoint.expUnitary
    (su3MatrixToSelfAdjoint (su3_herm_matrix_isHermitian v)) : unitary SU3Op) : SU3Op)) = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

/-- Local logarithmic inverse of `su3ExpChart` on `SU3Matrix` using Mathlib's `Unitary.argSelfAdjoint`. -/
noncomputable def su3LogCoords (U : SU3Matrix) : Fin 8 → ℝ :=
  su3CoordsOfMatrix (su3ToOp.symm ((Unitary.argSelfAdjoint (su3MatrixToUnitary U) : selfAdjoint SU3Op) : SU3Op))

private lemma su3_small_hermitian_trace_zero
    (U : SU3Matrix) (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian)
    (hHop : ‖su3ToOp H‖ < Real.pi / 3)
    (hU_eq : su3ToOp.symm ((selfAdjoint.expUnitary (su3MatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) = U.1) :
    H.trace = 0 := by
  have hdet_one : Complex.exp (Complex.I * H.trace) = 1 := by
    rw [← su3_expUnitary_det_eq hH, hU_eq]
    exact U.prop.2
  have htr_real : H.trace = ((∑ i : Fin 3, hH.eigenvalues i : ℝ) : ℂ) :=
    su3_hermitian_trace_eq_sum_eigenvalues hH
  have hsum_zero : ∑ i : Fin 3, hH.eigenvalues i = 0 := by
    rw [htr_real] at hdet_one
    rcases Complex.exp_eq_one_iff.mp hdet_one with ⟨n, hn⟩
    have hn_real : ∑ i : Fin 3, hH.eigenvalues i = (n : ℝ) * (2 * Real.pi) := by
      have hre := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, add_zero, one_mul, Complex.intCast_re,
        Complex.intCast_im, zero_mul] at hre
      simpa using hre
    have hsum_abs : |∑ i : Fin 3, hH.eigenvalues i| < Real.pi := by
      calc |∑ i : Fin 3, hH.eigenvalues i|
          ≤ ∑ i : Fin 3, |hH.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, ‖su3ToOp H‖ :=
            Finset.sum_le_sum fun i _ => su3_hermitian_eigenvalues_le_op_norm hH i
        _ = 3 * ‖su3ToOp H‖ := by simp [Finset.sum_const]
        _ < 3 * (Real.pi / 3) := by linarith
        _ = Real.pi := by ring
    have hn0 : n = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have hge : 2 * Real.pi ≤ |∑ i : Fin 3, hH.eigenvalues i| := by
        rw [hn_real, abs_mul, abs_of_pos hpi2]
        calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
          _ ≤ |(n : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right habs hpi2.le
      linarith [Real.pi_pos]
    rw [hn_real, hn0]
    simp
  rw [htr_real, hsum_zero, Complex.ofReal_zero]

private lemma su3_pi_div_three_le_two : Real.pi / 3 ≤ 2 := by
  linarith [Real.pi_lt_d2]

/--
Every `U ∈ su3ClassCostBall (1 / 6)` lies in the image of the 8-dimensional cube `[-2, 2]^8`
under `su3ExpChart`, and `su3LogCoords U` recovers `U`.
-/
theorem su3_expChart_su3LogCoords_eq
    {U : SU3Matrix} (hU : U ∈ su3ClassCostBall ((1 : ℝ) / 6)) :
    su3ExpChart (su3LogCoords U) = U ∧ ∀ k : Fin 8, |su3LogCoords U k| ≤ 2 := by
  have hcost : su3ClassCost U < 1 / 6 := hU
  have hfrob : su3FrobeniusSq (U.1 - 1) < 1 := by
    rw [su3_frobenius_sq_sub_one_eq_six_class_cost]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : unitary SU3Op, u = su3MatrixToUnitary U := ⟨_, rfl⟩
  have hu_norm_sq : ‖(u : SU3Op) - 1‖ ^ 2 < 1 := by
    have h1 : (u : SU3Op) - 1 = su3ToOp (U.1 - 1) := by
      rw [hu]
      simp [su3MatrixToUnitary, map_sub, map_one]
    rw [h1]
    exact (su3_op_norm_sq_le_frobenius_sq (U.1 - 1)).trans_lt hfrob
  have hu_norm_lt_one : ‖(u : SU3Op) - 1‖ < 1 := by
    nlinarith [norm_nonneg ((u : SU3Op) - 1)]
  have hu_norm_lt_two : ‖(u : SU3Op) - 1‖ < 2 := hu_norm_lt_one.trans (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x : selfAdjoint SU3Op, x = Unitary.argSelfAdjoint u := ⟨_, rfl⟩
  have hx_exp : selfAdjoint.expUnitary x = u := by
    rw [hx]
    exact _root_.expUnitary_argSelfAdjoint hu_norm_lt_two
  have hx_cos : 2 * (1 - Real.cos ‖(x : SU3Op)‖) = ‖(u : SU3Op) - 1‖ ^ 2 := by
    have h := Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint hu_norm_lt_two
    rw [← hx, AddSubgroupClass.coe_norm] at h
    exact h
  have hcos_gt : (1 : ℝ) / 2 < Real.cos ‖(x : SU3Op)‖ := by linarith
  have hx_le_pi : ‖(x : SU3Op)‖ ≤ Real.pi := by
    have h := Unitary.norm_argSelfAdjoint_le_pi u
    rw [← hx, AddSubgroupClass.coe_norm] at h
    exact h
  have hx_lt_pi_div_three : ‖(x : SU3Op)‖ < Real.pi / 3 := by
    by_contra hge
    have hle : Real.pi / 3 ≤ ‖(x : SU3Op)‖ := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, Real.cos_pi_div_three] at hcos_gt
      linarith
    · have hcos_lt : Real.cos ‖(x : SU3Op)‖ < Real.cos (Real.pi / 3) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hx_le_pi hlt
      rw [Real.cos_pi_div_three] at hcos_lt
      linarith
  obtain ⟨H, hH_eq⟩ : ∃ H : Matrix (Fin 3) (Fin 3) ℂ, H = su3ToOp.symm (x : SU3Op) := ⟨_, rfl⟩
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, hH_eq, ← map_star, x.prop.star_eq]
  have hx_eq_sa : su3MatrixToSelfAdjoint hH = x := by
    ext1
    change su3ToOp H = (x : SU3Op)
    rw [hH_eq, StarAlgEquiv.apply_symm_apply]
  have hU_eq_exp : selfAdjoint.expUnitary (su3MatrixToSelfAdjoint hH) = u := by
    rw [hx_eq_sa]
    exact hx_exp
  have hH_op : ‖su3ToOp H‖ = ‖(x : SU3Op)‖ := by
    rw [hH_eq, StarAlgEquiv.apply_symm_apply]
  have hU_mat_eq :
      su3ToOp.symm ((selfAdjoint.expUnitary (su3MatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) =
        U.1 := by
    rw [hU_eq_exp, hu]
    dsimp [su3MatrixToUnitary]
    exact StarAlgEquiv.symm_apply_apply su3ToOp U.1
  have hH_trace : H.trace = 0 :=
    su3_small_hermitian_trace_zero U H hH (hH_op.trans_lt hx_lt_pi_div_three) hU_mat_eq
  have hHermEq : su3HermMatrix (su3CoordsOfMatrix H) = H :=
    su3_herm_matrix_coords_eq hH hH_trace
  have hcoords_eq : su3LogCoords U = su3CoordsOfMatrix H := by
    unfold su3LogCoords
    rw [← hu, ← hx, ← hH_eq]
  constructor
  · apply Subtype.ext
    have h1 : (su3ExpChart (su3LogCoords U)).1 =
        su3ToOp.symm ((selfAdjoint.expUnitary (su3MatrixToSelfAdjoint hH) : unitary SU3Op) : SU3Op) := by
      apply congrArg su3ToOp.symm
      apply congrArg (fun a : unitary SU3Op => (a : SU3Op))
      apply congrArg selfAdjoint.expUnitary
      ext1
      change su3ToOp (su3HermMatrix (su3LogCoords U)) = su3ToOp H
      rw [hcoords_eq, hHermEq]
    rw [h1, hU_mat_eq]
  · intro k
    rw [hcoords_eq]
    have hk := su3_coords_of_matrix_abs_le H k
    exact hk.trans (hH_op.trans_le (hx_lt_pi_div_three.le.trans su3_pi_div_three_le_two))

/-- On the operator-norm ball `‖su3ToOp (su3HermMatrix v)‖ < π`, `su3LogCoords` inverts `su3ExpChart`. -/
theorem su3_logCoords_su3ExpChart_eq
    {v : Fin 8 → ℝ} (hv : ‖su3ToOp (su3HermMatrix v)‖ < Real.pi) :
    su3LogCoords (su3ExpChart v) = v := by
  let x : selfAdjoint SU3Op := su3MatrixToSelfAdjoint (su3_herm_matrix_isHermitian v)
  have hu : su3MatrixToUnitary (su3ExpChart v) = selfAdjoint.expUnitary x := by
    ext1
    change su3ToOp (su3ToOp.symm ((selfAdjoint.expUnitary x : unitary SU3Op) : SU3Op)) = _
    rw [StarAlgEquiv.apply_symm_apply]
  have harg : Unitary.argSelfAdjoint (su3MatrixToUnitary (su3ExpChart v)) = x := by
    rw [hu]
    have hx_norm : ‖x‖ < Real.pi := by
      rw [AddSubgroupClass.coe_norm]
      exact hv
    exact _root_.argSelfAdjoint_expUnitary hx_norm
  change su3CoordsOfMatrix (su3ToOp.symm ((Unitary.argSelfAdjoint (su3MatrixToUnitary (su3ExpChart v)) : selfAdjoint SU3Op) : SU3Op)) = v
  rw [harg]
  simpa [x, su3MatrixToSelfAdjoint] using su3_coords_of_su3_herm_matrix v

private lemma su3_norm_exp_sub_one_sub_le (X : SU3Op) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) := by
    simpa using (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).of_norm
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • X ^ i = 1 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [h01] at hsplit
  have hdiff : NormedSpace.exp X - (1 + X) =
      ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    exact sub_eq_of_eq_add' hsplit.symm
  rw [hdiff]
  have hsum_norm : Summable (fun k : ℕ => ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖) := by
    have hnorm := (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)
    simpa using (summable_nat_add_iff 2).mpr hnorm
  have h1 := norm_tsum_le_tsum_norm hsum_norm
  have hreal_sum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2)) := by
    have hrx : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) := by
      simpa [Real.norm_of_nonneg (norm_nonneg X), smul_eq_mul] using
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖X‖)
    refine (hrx.mul_left (‖X‖ ^ 2)).congr fun k => ?_
    ring
  have hterm_le : ∀ k : ℕ,
      ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖ ≤
        (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)
    have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
    have hpow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (Nat.succ_pos (k + 1))
    exact mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
  have h2 := hsum_norm.tsum_le_tsum hterm_le hreal_sum
  have h3 : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2)) = ‖X‖ ^ 2 * Real.exp ‖X‖ := by
    have hrexp : Real.exp ‖X‖ = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      simp [smul_eq_mul]
    rw [hrexp, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  exact h1.trans (h2.trans_eq h3)

private lemma su3_norm_unitary_pow_sub_le (u v : unitary SU3Op) (n : ℕ) :
    ‖(u : SU3Op) ^ n - (v : SU3Op) ^ n‖ ≤ (n : ℝ) * ‖(u : SU3Op) - (v : SU3Op)‖ := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsplit : (u : SU3Op) ^ (n + 1) - (v : SU3Op) ^ (n + 1) =
        ((u : SU3Op) ^ n - (v : SU3Op) ^ n) * (u : SU3Op) +
          (v : SU3Op) ^ n * ((u : SU3Op) - (v : SU3Op)) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    let vn : unitary SU3Op := v ^ n
    have hvn : (vn : SU3Op) = (v : SU3Op) ^ n := by
      simp [vn]
    rw [hsplit]
    have htri := norm_add_le
      (((u : SU3Op) ^ n - (v : SU3Op) ^ n) * (u : SU3Op))
      ((v : SU3Op) ^ n * ((u : SU3Op) - (v : SU3Op)))
    have hvn_mul :
        ‖(v : SU3Op) ^ n * ((u : SU3Op) - (v : SU3Op))‖ = ‖(u : SU3Op) - (v : SU3Op)‖ := by
      rw [← hvn, CStarRing.norm_coe_unitary_mul]
    rw [CStarRing.norm_mul_coe_unitary, hvn_mul] at htri
    push_cast
    linarith

private lemma su3_le_of_forall_nat_div {a b C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ n : ℕ, 0 < n → a ≤ b + C / (n : ℝ)) : a ≤ b := by
  by_contra hlt
  have hgap : 0 < a - b := sub_pos.mpr (lt_of_not_ge hlt)
  let n : ℕ := Nat.floor (C / (a - b)) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_gt : C / (a - b) < (n : ℝ) := by
    dsimp [n]
    push_cast
    exact Nat.lt_floor_add_one _
  have hC_lt : C < (n : ℝ) * (a - b) := (div_lt_iff₀ hgap).mp hn_gt
  have hdiv_lt : C / (n : ℝ) < a - b :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith)
  have hnb := h n hn_pos
  linarith

private lemma su3_op_norm_exp_sub_le (A B : SU3Op)
    (hA : ∀ n : ℕ, NormedSpace.exp (((n : ℂ)⁻¹) • A) ∈ unitary SU3Op)
    (hB : ∀ n : ℕ, NormedSpace.exp (((n : ℂ)⁻¹) • B) ∈ unitary SU3Op) :
    ‖NormedSpace.exp A - NormedSpace.exp B‖ ≤ ‖A - B‖ := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  have hn_bound : ∀ n : ℕ, 0 < n →
      ‖NormedSpace.exp A - NormedSpace.exp B‖ ≤
        ‖A - B‖ + (‖A‖ ^ 2 * Real.exp ‖A‖ + ‖B‖ ^ 2 * Real.exp ‖B‖) / (n : ℝ) := by
    intro n hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let u : unitary SU3Op := ⟨NormedSpace.exp (((n : ℂ)⁻¹) • A), hA n⟩
    let vU : unitary SU3Op := ⟨NormedSpace.exp (((n : ℂ)⁻¹) • B), hB n⟩
    have hu_pow : (u : SU3Op) ^ n = NormedSpace.exp A := by
      change (NormedSpace.exp (((n : ℂ)⁻¹) • A)) ^ n = NormedSpace.exp A
      rw [← NormedSpace.exp_nsmul n (((n : ℂ)⁻¹) • A), ← Nat.cast_smul_eq_nsmul ℂ n,
        smul_smul, mul_inv_cancel₀ hnC, one_smul]
    have hv_pow : (vU : SU3Op) ^ n = NormedSpace.exp B := by
      change (NormedSpace.exp (((n : ℂ)⁻¹) • B)) ^ n = NormedSpace.exp B
      rw [← NormedSpace.exp_nsmul n (((n : ℂ)⁻¹) • B), ← Nat.cast_smul_eq_nsmul ℂ n,
        smul_smul, mul_inv_cancel₀ hnC, one_smul]
    have htele := su3_norm_unitary_pow_sub_le u vU n
    rw [hu_pow, hv_pow] at htele
    have hstep_decomp :
        (u : SU3Op) - (vU : SU3Op) =
          ((n : ℂ)⁻¹) • (A - B) +
            (NormedSpace.exp (((n : ℂ)⁻¹) • A) - (1 + ((n : ℂ)⁻¹) • A)) -
            (NormedSpace.exp (((n : ℂ)⁻¹) • B) - (1 + ((n : ℂ)⁻¹) • B)) := by
      dsimp [u, vU]
      rw [smul_sub]
      abel
    have hnorm_lin : ‖((n : ℂ)⁻¹) • (A - B)‖ = ‖A - B‖ / (n : ℝ) := by
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    have htailA := su3_norm_exp_sub_one_sub_le (((n : ℂ)⁻¹) • A)
    have htailB := su3_norm_exp_sub_one_sub_le (((n : ℂ)⁻¹) • B)
    have hnormA : ‖((n : ℂ)⁻¹) • A‖ = ‖A‖ / (n : ℝ) := by
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    have hnormB : ‖((n : ℂ)⁻¹) • B‖ = ‖B‖ / (n : ℝ) := by
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    have hexpA_le : Real.exp ‖((n : ℂ)⁻¹) • A‖ ≤ Real.exp ‖A‖ := by
      rw [hnormA]
      exact Real.exp_le_exp.mpr (div_le_self (norm_nonneg _) (by exact_mod_cast hn))
    have hexpB_le : Real.exp ‖((n : ℂ)⁻¹) • B‖ ≤ Real.exp ‖B‖ := by
      rw [hnormB]
      exact Real.exp_le_exp.mpr (div_le_self (norm_nonneg _) (by exact_mod_cast hn))
    have htailA' :
        ‖NormedSpace.exp (((n : ℂ)⁻¹) • A) - (1 + ((n : ℂ)⁻¹) • A)‖ ≤
          (‖A‖ ^ 2 * Real.exp ‖A‖) / (n : ℝ) ^ 2 := by
      calc ‖NormedSpace.exp (((n : ℂ)⁻¹) • A) - (1 + ((n : ℂ)⁻¹) • A)‖
          ≤ ‖((n : ℂ)⁻¹) • A‖ ^ 2 * Real.exp ‖((n : ℂ)⁻¹) • A‖ := htailA
        _ = (‖A‖ / (n : ℝ)) ^ 2 * Real.exp ‖((n : ℂ)⁻¹) • A‖ := by rw [hnormA]
        _ ≤ (‖A‖ / (n : ℝ)) ^ 2 * Real.exp ‖A‖ :=
            mul_le_mul_of_nonneg_left hexpA_le (sq_nonneg _)
        _ = (‖A‖ ^ 2 * Real.exp ‖A‖) / (n : ℝ) ^ 2 := by ring
    have htailB' :
        ‖NormedSpace.exp (((n : ℂ)⁻¹) • B) - (1 + ((n : ℂ)⁻¹) • B)‖ ≤
          (‖B‖ ^ 2 * Real.exp ‖B‖) / (n : ℝ) ^ 2 := by
      calc ‖NormedSpace.exp (((n : ℂ)⁻¹) • B) - (1 + ((n : ℂ)⁻¹) • B)‖
          ≤ ‖((n : ℂ)⁻¹) • B‖ ^ 2 * Real.exp ‖((n : ℂ)⁻¹) • B‖ := htailB
        _ = (‖B‖ / (n : ℝ)) ^ 2 * Real.exp ‖((n : ℂ)⁻¹) • B‖ := by rw [hnormB]
        _ ≤ (‖B‖ / (n : ℝ)) ^ 2 * Real.exp ‖B‖ :=
            mul_le_mul_of_nonneg_left hexpB_le (sq_nonneg _)
        _ = (‖B‖ ^ 2 * Real.exp ‖B‖) / (n : ℝ) ^ 2 := by ring
    have hstep_le :
        ‖(u : SU3Op) - (vU : SU3Op)‖ ≤
          ‖A - B‖ / (n : ℝ) +
            (‖A‖ ^ 2 * Real.exp ‖A‖ + ‖B‖ ^ 2 * Real.exp ‖B‖) / (n : ℝ) ^ 2 := by
      rw [hstep_decomp]
      have ht1 := norm_sub_le
        (((n : ℂ)⁻¹) • (A - B) + (NormedSpace.exp (((n : ℂ)⁻¹) • A) - (1 + ((n : ℂ)⁻¹) • A)))
        (NormedSpace.exp (((n : ℂ)⁻¹) • B) - (1 + ((n : ℂ)⁻¹) • B))
      have ht2 := norm_add_le
        (((n : ℂ)⁻¹) • (A - B))
        (NormedSpace.exp (((n : ℂ)⁻¹) • A) - (1 + ((n : ℂ)⁻¹) • A))
      rw [hnorm_lin] at ht2
      have hdiv_add :
          (‖A‖ ^ 2 * Real.exp ‖A‖) / (n : ℝ) ^ 2 + (‖B‖ ^ 2 * Real.exp ‖B‖) / (n : ℝ) ^ 2 =
            (‖A‖ ^ 2 * Real.exp ‖A‖ + ‖B‖ ^ 2 * Real.exp ‖B‖) / (n : ℝ) ^ 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep_le hnR.le
    have hcancel :
        (n : ℝ) * (‖A - B‖ / (n : ℝ) +
            (‖A‖ ^ 2 * Real.exp ‖A‖ + ‖B‖ ^ 2 * Real.exp ‖B‖) / (n : ℝ) ^ 2) =
          ‖A - B‖ + (‖A‖ ^ 2 * Real.exp ‖A‖ + ‖B‖ ^ 2 * Real.exp ‖B‖) / (n : ℝ) := by
      field_simp [hnR.ne']
    exact htele.trans (hmul.trans_eq hcancel)
  exact su3_le_of_forall_nat_div (by positivity) hn_bound

/-- Global operator-norm `1`-Lipschitz bound for `su3ExpChart` via unitary power telescoping. -/
theorem su3_expChart_op_norm_sub_le (v w : Fin 8 → ℝ) :
    ‖su3ToOp ((su3ExpChart v).1 - (su3ExpChart w).1)‖ ≤
      ‖su3ToOp (su3HermMatrix (v - w))‖ := by
  let +nondep : NormedAlgebra ℚ SU3Op := .restrictScalars ℚ ℂ SU3Op
  let H1 : selfAdjoint SU3Op := su3MatrixToSelfAdjoint (su3_herm_matrix_isHermitian v)
  let H2 : selfAdjoint SU3Op := su3MatrixToSelfAdjoint (su3_herm_matrix_isHermitian w)
  let A : SU3Op := Complex.I • (H1 : SU3Op)
  let B : SU3Op := Complex.I • (H2 : SU3Op)
  have hmem_unitary : ∀ (H : selfAdjoint SU3Op) (n : ℕ),
      NormedSpace.exp (((n : ℂ)⁻¹) • (Complex.I • (H : SU3Op))) ∈ unitary SU3Op := by
    intro H n
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, star_smul, star_smul, H.prop.star_eq, Complex.star_def,
      map_inv₀, Complex.conj_natCast, Complex.conj_I]
    ext v
    simp
  have hmain : ‖NormedSpace.exp A - NormedSpace.exp B‖ ≤ ‖A - B‖ :=
    su3_op_norm_exp_sub_le A B (hmem_unitary H1) (hmem_unitary H2)
  have hAeq : NormedSpace.exp A = su3ToOp (su3ExpChart v).1 := by
    simp [su3_expChart_op_eq, H1, su3MatrixToSelfAdjoint, A]
  have hBeq : NormedSpace.exp B = su3ToOp (su3ExpChart w).1 := by
    simp [su3_expChart_op_eq, H2, su3MatrixToSelfAdjoint, B]
  have hAB : ‖A - B‖ = ‖su3ToOp (su3HermMatrix (v - w))‖ := by
    have hdiff : A - B = Complex.I • su3ToOp (su3HermMatrix (v - w)) := by
      simp [A, B, H1, H2, su3MatrixToSelfAdjoint, map_sub, smul_sub]
    rw [hdiff, norm_smul, Complex.norm_I, one_mul]
  rw [hAeq, hBeq, hAB, ← map_sub] at hmain
  exact hmain

/--
Quantitative Frobenius-distance bound on `SU(3)` from `ℓ^∞` coordinate separation
in the 8-dimensional exponential chart.
-/
theorem su3_expChart_frobenius_sq_sub_le
    (v w : Fin 8 → ℝ) {B : ℝ} (hB : ∀ k : Fin 8, |v k - w k| ≤ B) :
    su3FrobeniusSq ((su3ExpChart v).1 - (su3ExpChart w).1) ≤ 54 * B ^ 2 := by
  calc su3FrobeniusSq ((su3ExpChart v).1 - (su3ExpChart w).1)
      ≤ 3 * ‖su3ToOp ((su3ExpChart v).1 - (su3ExpChart w).1)‖ ^ 2 :=
        su3_frobenius_sq_le_three_mul_op_norm_sq _
    _ ≤ 3 * ‖su3ToOp (su3HermMatrix (v - w))‖ ^ 2 := by
        gcongr
        exact su3_expChart_op_norm_sub_le v w
    _ ≤ 3 * su3FrobeniusSq (su3HermMatrix (v - w)) := by
        gcongr
        exact su3_op_norm_sq_le_frobenius_sq _
    _ ≤ 3 * (18 * B ^ 2) := by
        gcongr
        exact su3_herm_matrix_frobenius_sq_le (v - w) fun k => by simpa using hB k
    _ = 54 * B ^ 2 := by ring

theorem su3_expChart_left_translate_mem
    (v w : Fin 8 → ℝ) {r : ℝ} (hr : 0 < r)
    (hvw : ∀ k : Fin 8, |v k - w k| < Real.sqrt r / 3) :
    su3ExpChart v ∈ (fun U : SU3Matrix => su3ExpChart w * U) '' su3ClassCostBall r := by
  refine ⟨(su3ExpChart w)⁻¹ * su3ExpChart v, ?_, by group⟩
  change su3ClassCost ((su3ExpChart w)⁻¹ * su3ExpChart v) < r
  have hcost :
      6 * su3ClassCost ((su3ExpChart w)⁻¹ * su3ExpChart v) =
        su3FrobeniusSq ((su3ExpChart v).1 - (su3ExpChart w).1) := by
    rw [← su3_frobenius_sq_sub_one_eq_six_class_cost]
    have hmul :
        (((su3ExpChart w)⁻¹ * su3ExpChart v).1 - 1) =
          (su3ExpChart w)⁻¹.1 * ((su3ExpChart v).1 - (su3ExpChart w).1) := by
      change (su3ExpChart w)⁻¹.1 * (su3ExpChart v).1 - 1 =
        (su3ExpChart w)⁻¹.1 * ((su3ExpChart v).1 - (su3ExpChart w).1)
      have hleft : (su3ExpChart w)⁻¹.1 * (su3ExpChart w).1 = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (su3ExpChart w).prop.1
      rw [mul_sub, hleft]
    rw [hmul]
    -- Re-use unitary left-invariance of Frobenius norm squared via `((U⁻¹) * M)ᴴ * ((U⁻¹) * M) = Mᴴ * M`.
    have hunit : (su3ExpChart w)⁻¹.1 * (su3ExpChart w).1 = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (su3ExpChart w).prop.1
    have hunit' : (su3ExpChart w).1 * (su3ExpChart w)⁻¹.1 = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp (su3ExpChart w).prop.1
    have htr :
        ((Matrix.conjTranspose ((su3ExpChart w)⁻¹.1 * ((su3ExpChart v).1 - (su3ExpChart w).1))) *
          ((su3ExpChart w)⁻¹.1 * ((su3ExpChart v).1 - (su3ExpChart w).1))).trace =
          ((Matrix.conjTranspose ((su3ExpChart v).1 - (su3ExpChart w).1)) *
            ((su3ExpChart v).1 - (su3ExpChart w).1)).trace := by
      have hinv_conj : Matrix.conjTranspose ((su3ExpChart w)⁻¹.1) = (su3ExpChart w).1 := by
        have h : ((su3ExpChart w)⁻¹).1 = Matrix.conjTranspose (su3ExpChart w).1 := rfl
        rw [h, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.conjTranspose_mul, hinv_conj, Matrix.mul_assoc,
        ← Matrix.mul_assoc (su3ExpChart w).1 (su3ExpChart w)⁻¹.1 _, hunit', Matrix.one_mul]
    have hfrobenius_eq_trace : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
        su3FrobeniusSq M = ((Matrix.conjTranspose M * M).trace).re := by
      intro M
      unfold su3FrobeniusSq Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfrobenius_eq_trace, htr, ← hfrobenius_eq_trace]
  obtain ⟨k0, -, hk0⟩ :=
    Finset.exists_max_image Finset.univ (fun k : Fin 8 => |v k - w k|) Finset.univ_nonempty
  let δ : ℝ := |v k0 - w k0|
  have hδ_lt : δ < Real.sqrt r / 3 := hvw k0
  have hδ_max : ∀ k : Fin 8, |v k - w k| ≤ δ := fun k => hk0 k (Finset.mem_univ k)
  have hδ0 : 0 ≤ δ := (abs_nonneg (v 0 - w 0)).trans (hδ_max 0)
  have hfrob_le : su3FrobeniusSq ((su3ExpChart v).1 - (su3ExpChart w).1) ≤ 54 * δ ^ 2 :=
    su3_expChart_frobenius_sq_sub_le v w hδ_max
  have hδ_sq : δ ^ 2 < r / 9 := by
    have hsq := sq_lt_sq' (by linarith) hδ_lt
    calc δ ^ 2 < (Real.sqrt r / 3) ^ 2 := hsq
      _ = (Real.sqrt r) ^ 2 / 9 := by ring
      _ = r / 9 := by rw [Real.sq_sqrt hr.le]
  linarith

private lemma su3_one_dim_grid_cover (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 2) :
    ∃ k : Fin N, |x - (-2 + (2 * (k : ℝ) + 1) * (2 / (N : ℝ)))| ≤ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let y : ℝ := x + 2
  have hy0 : 0 ≤ y := by linarith [(abs_le.mp hx).1]
  have hy4 : y ≤ 4 := by linarith [(abs_le.mp hx).2]
  let idx : ℕ := min (Nat.floor (y * (N : ℝ) / 4)) (N - 1)
  have hidx_lt : idx < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.one_pos)
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  have hlow : (idx : ℝ) * (4 / (N : ℝ)) ≤ y := by
    have hle : idx ≤ Nat.floor (y * (N : ℝ) / 4) := min_le_left _ _
    have hcast : (idx : ℝ) ≤ (Nat.floor (y * (N : ℝ) / 4) : ℝ) := Nat.cast_le.mpr hle
    have hfl : (Nat.floor (y * (N : ℝ) / 4) : ℝ) ≤ y * (N : ℝ) / 4 :=
      Nat.floor_le (by positivity)
    have hcomb : (idx : ℝ) ≤ y * (N : ℝ) / 4 := hcast.trans hfl
    calc (idx : ℝ) * (4 / (N : ℝ))
        ≤ (y * (N : ℝ) / 4) * (4 / (N : ℝ)) := by gcongr
      _ = y := by field_simp [hNpos.ne']
  have hhigh : y ≤ ((idx : ℝ) + 1) * (4 / (N : ℝ)) := by
    by_cases hmin : Nat.floor (y * (N : ℝ) / 4) ≤ N - 1
    · have hidx_eq : idx = Nat.floor (y * (N : ℝ) / 4) := min_eq_left hmin
      rw [hidx_eq]
      have hlt : y * (N : ℝ) / 4 < (Nat.floor (y * (N : ℝ) / 4) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      calc y = (y * (N : ℝ) / 4) * (4 / (N : ℝ)) := by field_simp [hNpos.ne']
        _ ≤ ((Nat.floor (y * (N : ℝ) / 4) : ℝ) + 1) * (4 / (N : ℝ)) := by gcongr
    · have hmin' : N - 1 ≤ Nat.floor (y * (N : ℝ) / 4) := le_of_not_ge hmin
      have hidx_eq : idx = N - 1 := min_eq_right hmin'
      rw [hidx_eq]
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hN)]
        ring
      rw [hN1]
      calc y ≤ 4 := hy4
        _ = (N : ℝ) * (4 / (N : ℝ)) := by field_simp [hNpos.ne']
  have hlow2 : (2 * (idx : ℝ)) * (2 / (N : ℝ)) ≤ y := by
    linarith [show (2 * (idx : ℝ)) * (2 / (N : ℝ)) = (idx : ℝ) * (4 / (N : ℝ)) by ring]
  have hhigh2 : y ≤ (2 * (idx : ℝ) + 2) * (2 / (N : ℝ)) := by
    linarith [show (2 * (idx : ℝ) + 2) * (2 / (N : ℝ)) = ((idx : ℝ) + 1) * (4 / (N : ℝ)) by ring]
  have hdiff : x - (-2 + (2 * (idx : ℝ) + 1) * (2 / (N : ℝ))) =
      y - (2 * (idx : ℝ)) * (2 / (N : ℝ)) - 2 / (N : ℝ) := by
    dsimp [y]
    ring
  have hupper : (2 * (idx : ℝ) + 2) * (2 / (N : ℝ)) =
      (2 * (idx : ℝ)) * (2 / (N : ℝ)) + 2 * (2 / (N : ℝ)) := by ring
  rw [hdiff, abs_le]
  constructor <;> linarith

/-- Explicit positive prefactor for the quantitative 8D `SU(3)` Haar-ball lower bound. -/
noncomputable def su3HaarBallLowerCoeff : ℝ :=
  (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
    MeasureTheory.Measure SU3Matrix) (su3ClassCostBall ((1 : ℝ) / 6))).toReal / (13 : ℝ) ^ 8

theorem su3_haar_ball_lower_coeff_pos : 0 < su3HaarBallLowerCoeff := by
  unfold su3HaarBallLowerCoeff
  exact div_pos (su3_class_cost_ball_haar_toReal_pos (by norm_num)) (by positivity)

/--
Genuine quantitative one-link `SU(3)` Haar-ball lower bound:
for all `0 < r ≤ 1 / 6`,
`su3HaarBallLowerCoeff * r ^ 4 ≤ (compactGroupNativeHaar SU3Matrix (su3ClassCostBall r)).toReal`.
-/
theorem su3_class_cost_ball_haar_quantitative_lower_bound
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ (1 : ℝ) / 6) :
    su3HaarBallLowerCoeff * r ^ 4 ≤
      (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
        MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)).toReal := by
  let μ : MeasureTheory.Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
      MeasureTheory.Measure SU3Matrix)
  let N : ℕ := Nat.floor (12 / Real.sqrt r) + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hN_gt : 12 / Real.sqrt r < (N : ℝ) := by
    dsimp [N]
    push_cast
    exact Nat.lt_floor_add_one _
  have hstep_lt : 2 / (N : ℝ) < Real.sqrt r / 3 := by
    have h1 : 12 < (N : ℝ) * Real.sqrt r := (div_lt_iff₀ hsqrt_pos).mp hN_gt
    have h2 : 6 < (N : ℝ) * Real.sqrt r := by linarith
    rw [div_lt_div_iff₀ hNposR (by norm_num : (0 : ℝ) < 3)]
    linarith
  let gridPt : (Fin 8 → Fin N) → (Fin 8 → ℝ) := fun α k =>
    -2 + (2 * ((α k : ℕ) : ℝ) + 1) * (2 / (N : ℝ))
  have hcover :
      su3ClassCostBall ((1 : ℝ) / 6) ⊆
        ⋃ α : (Fin 8 → Fin N),
          (fun U : SU3Matrix => su3ExpChart (gridPt α) * U) '' su3ClassCostBall r := by
    intro U hU
    obtain ⟨hUeq, hcoords⟩ := su3_expChart_su3LogCoords_eq hU
    have hidx : ∀ k : Fin 8, ∃ j : Fin N,
        |su3LogCoords U k - (-2 + (2 * ((j : ℕ) : ℝ) + 1) * (2 / (N : ℝ)))| ≤ 2 / (N : ℝ) :=
      fun k => su3_one_dim_grid_cover N hNpos (hcoords k)
    choose α hα using hidx
    refine Set.mem_iUnion.mpr ⟨α, ?_⟩
    rw [← hUeq]
    exact su3_expChart_left_translate_mem (su3LogCoords U) (gridPt α) hr0
      fun k => (hα k).trans_lt hstep_lt
  have htrans_eq : ∀ α : (Fin 8 → Fin N),
      μ ((fun U : SU3Matrix => su3ExpChart (gridPt α) * U) '' su3ClassCostBall r) =
        μ (su3ClassCostBall r) := by
    intro α
    let g : SU3Matrix := su3ExpChart (gridPt α)
    have himg :
        (fun U : SU3Matrix => g * U) '' su3ClassCostBall r =
          (fun U : SU3Matrix => g⁻¹ * U) ⁻¹' su3ClassCostBall r := by
      ext U
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨V, hV, rfl⟩
        simpa using hV
      · intro hU
        exact ⟨g⁻¹ * U, hU, by group⟩
    rw [himg]
    have hmeas_mul : Measurable (fun U : SU3Matrix => g⁻¹ * U) :=
      continuous_const.mul continuous_id |>.measurable
    have hleft := compact_group_native_haar_left_invariant SU3Matrix g⁻¹
    rw [← MeasureTheory.Measure.map_apply hmeas_mul (isOpen_su3_class_cost_ball r).measurableSet]
    exact congrArg (fun ν => ν (su3ClassCostBall r)) hleft
  have hmeas_le :
      μ (su3ClassCostBall ((1 : ℝ) / 6)) ≤
        ((N : ENNReal) ^ 8) * μ (su3ClassCostBall r) := by
    calc μ (su3ClassCostBall ((1 : ℝ) / 6))
        ≤ μ (⋃ α : (Fin 8 → Fin N),
            (fun U : SU3Matrix => su3ExpChart (gridPt α) * U) '' su3ClassCostBall r) :=
          MeasureTheory.measure_mono hcover
      _ ≤ ∑ α : (Fin 8 → Fin N),
            μ ((fun U : SU3Matrix => su3ExpChart (gridPt α) * U) '' su3ClassCostBall r) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ = ∑ _α : (Fin 8 → Fin N), μ (su3ClassCostBall r) := by
          refine Finset.sum_congr rfl fun α _ => htrans_eq α
      _ = ((Fintype.card (Fin 8 → Fin N) : ℕ) : ENNReal) * μ (su3ClassCostBall r) := by
          simp [Finset.sum_const]
      _ = ((N : ENNReal) ^ 8) * μ (su3ClassCostBall r) := by
          simp [Fintype.card_fin]
  have hreal_le :
      (μ (su3ClassCostBall ((1 : ℝ) / 6))).toReal ≤
        ((N : ℝ) ^ 8) * (μ (su3ClassCostBall r)).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (MeasureTheory.measure_ne_top _ _))
      hmeas_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h1
  have hsqrt_lt_one : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hN_le : (N : ℝ) ≤ 13 / Real.sqrt r := by
    have hfl : (Nat.floor (12 / Real.sqrt r) : ℝ) ≤ 12 / Real.sqrt r :=
      Nat.floor_le (by positivity)
    have hone : (1 : ℝ) ≤ 1 / Real.sqrt r := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
    have h13 : 12 / Real.sqrt r + 1 / Real.sqrt r = 13 / Real.sqrt r := by ring
    dsimp [N]
    push_cast
    linarith
  have hN8_le : (N : ℝ) ^ 8 ≤ (13 : ℝ) ^ 8 / r ^ 4 := by
    have hpow := pow_le_pow_left₀ hNposR.le hN_le 8
    have hsqrt8 : (Real.sqrt r) ^ 8 = r ^ 4 := by
      calc (Real.sqrt r) ^ 8 = ((Real.sqrt r) ^ 2) ^ 4 := by ring
        _ = r ^ 4 := by rw [Real.sq_sqrt hr0.le]
    calc (N : ℝ) ^ 8 ≤ (13 / Real.sqrt r) ^ 8 := hpow
      _ = (13 : ℝ) ^ 8 / (Real.sqrt r) ^ 8 := by rw [div_pow]
      _ = (13 : ℝ) ^ 8 / r ^ 4 := by rw [hsqrt8]
  have hr4_pos : 0 < r ^ 4 := pow_pos hr0 4
  have hm_nonneg : 0 ≤ (μ (su3ClassCostBall r)).toReal := ENNReal.toReal_nonneg
  have hcomb :
      (μ (su3ClassCostBall ((1 : ℝ) / 6))).toReal ≤
        ((13 : ℝ) ^ 8 / r ^ 4) * (μ (su3ClassCostBall r)).toReal :=
    hreal_le.trans (mul_le_mul_of_nonneg_right hN8_le hm_nonneg)
  unfold su3HaarBallLowerCoeff
  change ((μ (su3ClassCostBall ((1 : ℝ) / 6))).toReal / (13 : ℝ) ^ 8) * r ^ 4 ≤
    (μ (su3ClassCostBall r)).toReal
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (13 : ℝ) ^ 8)]
  have hcomb' : (μ (su3ClassCostBall ((1 : ℝ) / 6))).toReal * r ^ 4 ≤
      (13 : ℝ) ^ 8 * (μ (su3ClassCostBall r)).toReal := by
    calc (μ (su3ClassCostBall ((1 : ℝ) / 6))).toReal * r ^ 4
        ≤ (((13 : ℝ) ^ 8 / r ^ 4) * (μ (su3ClassCostBall r)).toReal) * r ^ 4 :=
          mul_le_mul_of_nonneg_right hcomb hr4_pos.le
      _ = (13 : ℝ) ^ 8 * (μ (su3ClassCostBall r)).toReal := by
          field_simp [hr4_pos.ne']
  linarith

/--
Quantitative finite-torus `SU(3)` Wilson partition lower bound obtained by substituting
`su3_class_cost_ball_haar_quantitative_lower_bound` into `su3_finite_torus_partition_lower_bound`,
with explicit volume dependence `L^4` preserved.
-/
theorem su3_finite_torus_partition_quantitative_lower_bound
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ (1 : ℝ) / 6) :
    (su3HaarBallLowerCoeff * r ^ 4) ^ (4 * L ^ 4) *
      Real.exp (-(96 * β * (L ^ 4 : ℝ) * r)) ≤
      su3WilsonPartition L β := by
  have h1 :
      (su3HaarBallLowerCoeff * r ^ 4) ^ (4 * L ^ 4) ≤
        (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
          MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)).toReal ^ (4 * L ^ 4) := by
    refine pow_le_pow_left₀ (mul_nonneg su3_haar_ball_lower_coeff_pos.le (pow_nonneg hr0.le 4))
      (su3_class_cost_ball_haar_quantitative_lower_bound hr0 hr1) _
  have h2 :
      (su3HaarBallLowerCoeff * r ^ 4) ^ (4 * L ^ 4) *
        Real.exp (-(96 * β * (L ^ 4 : ℝ) * r)) ≤
        (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
          MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)).toReal ^ (4 * L ^ 4) *
          Real.exp (-(96 * β * (L ^ 4 : ℝ) * r)) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  exact h2.trans (su3_finite_torus_partition_lower_bound L β hβ r)

/-- Existential summary form of `su3_class_cost_ball_haar_quantitative_lower_bound`. -/
theorem su3_class_cost_ball_haar_exists_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        c * r ^ 4 ≤
          (((compactGroupNativeHaar SU3Matrix : MeasureTheory.ProbabilityMeasure SU3Matrix) :
            MeasureTheory.Measure SU3Matrix) (su3ClassCostBall r)).toReal :=
  ⟨su3HaarBallLowerCoeff, su3_haar_ball_lower_coeff_pos, (1 : ℝ) / 6, by norm_num,
    fun _ hr0 hr1 => su3_class_cost_ball_haar_quantitative_lower_bound hr0 hr1⟩

end RequestProject.YangMills
