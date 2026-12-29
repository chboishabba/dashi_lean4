import YangMills.LiteralSU3SiteHyperplaneOSGram
import YangMills.LiteralSU3ExpChartHaarLowerBound
import YangMills.LiteralSU3LocalPlaquetteSuppression

/-!
# Literal SU(3) Even-Torus Exponential Weak-Coupling Plaquette Suppression via Chessboard RP

## Source Attribution
- **External sources:**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (finite-lattice site-hyperplane reflection positivity and chessboard inequality on
    even periodic tori `(ZMod (2 * M))^4`).
  - J. Fröhlich, R. Israel, E. H. Lieb, and B. Simon, "Phase Transitions and Reflection
    Positivity. I. General Theory and Long Range Lattice Models",
    *Communications in Mathematical Physics* 62 (1978), 1–34,
    DOI `10.1007/BF01940327`
    (general circle chessboard / doubling-map argument for arbitrary even period `2 * M`).
  - K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (4D lattice Wilson plaquette action and compact-group Haar measure).
  - B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
    2nd ed., Graduate Texts in Mathematics 222, Springer, 2015,
    DOI `10.1007/978-3-319-13467-3`
    (8D `su(3)` exponential chart feeding `YangMills.LiteralSU3ExpChartHaarLowerBound`).
- **DASHI formalization & exact scope boundary:**
  - Reuses the exact literal `SU3Matrix` carrier, `su3ClassCost`, `fourDimensionalClassAction`,
    `su3FiniteWilsonProbability`, `su3WilsonPartition`, the 8D exponential-chart partition
    lower bound `su3_finite_torus_partition_quantitative_lower_bound` (from commit `fc9ee9ad7`),
    and the site-hyperplane OS reflection-positivity / Gram Cauchy–Schwarz infrastructure
    (`YangMills.LiteralSU3SiteHyperplaneOSRP`, `YangMills.LiteralSU3SiteHyperplaneOSGram`).
  - **What is proved here (uniform in ALL even tori `L = 2 * M ≥ 2`, ALL `β ≥ 1`, ALL `ε > 0`):**
    1. Two abstract finite-circle chessboard inequalities:
       - `abs_chessboard_full_circle` (`c 1 ^ (2 * M) ≤ c (2 * M)`),
       - `abs_chessboard_even_sublattice` (`c 1 ^ (M + 1) ≤ c M` for idempotent events).
    2. Iterated 4D site-hyperplane chessboard replication starting from a single plaquette
       `p₀ = (0, 0, 1)`:
       - along directions `0` and `1` (full `2 * M` slabs via temporal-plaquette reflection),
       - along directions `2` and `3` (`M` even slices `{0, 2, ..., 2*(M-1)}` via spatial-plaquette
         reflection with boundary-idempotent overlap),
       yielding `4 * M ^ 4` disjoint replicated plaquettes in exponent
       `K = 4 * M ^ 2 * (M + 1) ^ 2 ≤ 16 * M ^ 4`.
    3. Distributing `1 / su3WilsonPartition (2 * M) β` over the `4 * M ^ 4` reflected copies
       via `su3_finite_torus_partition_quantitative_lower_bound` at `r = 1 / (6 * β)` cancels
       `M ^ 4` identically and yields the exponential high-cost bound:
       `P_{2M,β}(su3ClassCost (P_p) ≥ ε) ≤ su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 4))`
       where `su3WeakCouplingEntropyCoeff β = (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 * β) ^ 64`
       is polynomial (`O(β^64)`) in `β` and independent of `M`.
  - **What is NOT claimed:** odd-`L` exponential Peierls bounds, `β → ∞` renormalization
    group, physical-time `C₀`/generator, continuum mass gap, `D1`/`E1`/`D2`/`N1`, or Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

section AbstractChessboard

private theorem prod_nat_bij
    (s t : Finset ℕ) (f g : ℕ → ℝ) (i : ℕ → ℕ)
    (hi : ∀ a ∈ s, i a ∈ t)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, i a₁ = i a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ t, ∃ a ∈ s, i a = b)
    (hfg : ∀ a ∈ s, f a = g (i a)) :
    (∏ a ∈ s, f a) = ∏ b ∈ t, g b :=
  Finset.prod_bij (fun a _ => i a) hi (fun a₁ ha₁ a₂ ha₂ h => hinj a₁ ha₁ a₂ ha₂ h)
    (fun b hb => let ⟨a, ha, hab⟩ := hsurj b hb; ⟨a, ha, hab⟩) hfg

private lemma zmod_natCast_add_eq (N a b c : ℕ) (h : a + b = c) :
    (a : ZMod N) + (b : ZMod N) = (c : ZMod N) := by
  have h' : ((a + b : ℕ) : ZMod N) = (c : ZMod N) := congrArg Nat.cast h
  simpa [Nat.cast_add] using h'

private theorem prod_mul_prod_eq_union_of_idem {ι : Type*} [DecidableEq ι]
    (S₁ S₂ : Finset ι) (f : ι → ℝ) (hf : ∀ x, f x * f x = f x) :
    (∏ x ∈ S₁, f x) * (∏ x ∈ S₂, f x) = ∏ x ∈ S₁ ∪ S₂, f x := by
  have h1 : S₁ = (S₁ \ S₂) ∪ (S₁ ∩ S₂) := (Finset.sdiff_union_inter S₁ S₂).symm
  have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) := Finset.disjoint_sdiff_inter S₁ S₂
  have h2 : S₂ = (S₁ ∩ S₂) ∪ (S₂ \ S₁) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hd2 : Disjoint (S₁ ∩ S₂) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr (by intro x h1 h2; simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto)
  have hU : S₁ ∪ S₂ = (S₁ \ S₂) ∪ ((S₁ ∩ S₂) ∪ (S₂ \ S₁)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdU : Disjoint (S₁ \ S₂) ((S₁ ∩ S₂) ∪ (S₂ \ S₁)) :=
    Finset.disjoint_left.mpr (by intro x h1 h2; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h1 h2; tauto)
  have hA : (∏ x ∈ S₁, f x) = (∏ x ∈ S₁ \ S₂, f x) * (∏ x ∈ S₁ ∩ S₂, f x) := by
    rw [← Finset.prod_union hd1, ← h1]
  have hB : (∏ x ∈ S₂, f x) = (∏ x ∈ S₁ ∩ S₂, f x) * (∏ x ∈ S₂ \ S₁, f x) := by
    rw [← Finset.prod_union hd2, ← h2]
  calc
    (∏ x ∈ S₁, f x) * (∏ x ∈ S₂, f x)
      = ((∏ x ∈ S₁ \ S₂, f x) * (∏ x ∈ S₁ ∩ S₂, f x)) *
          ((∏ x ∈ S₁ ∩ S₂, f x) * (∏ x ∈ S₂ \ S₁, f x)) := by rw [hA, hB]
    _ = (∏ x ∈ S₁ \ S₂, f x) *
          (((∏ x ∈ S₁ ∩ S₂, f x) * (∏ x ∈ S₁ ∩ S₂, f x)) * (∏ x ∈ S₂ \ S₁, f x)) := by ring
    _ = (∏ x ∈ S₁ \ S₂, f x) * ((∏ x ∈ S₁ ∩ S₂, (f x * f x)) * (∏ x ∈ S₂ \ S₁, f x)) := by
          rw [Finset.prod_mul_distrib]
    _ = (∏ x ∈ S₁ \ S₂, f x) * ((∏ x ∈ S₁ ∩ S₂, f x) * (∏ x ∈ S₂ \ S₁, f x)) := by
          simp_rw [hf]
    _ = ∏ x ∈ S₁ ∪ S₂, f x := by
          rw [hU, Finset.prod_union hdU, Finset.prod_union hd2]

/-- General even-circle chessboard inequality (Fröhlich–Israel–Lieb–Simon 1978):
if `c 0 = 1`, `c ≥ 0`, `c m ^ 2 ≤ c (2 * m)` for `m ≤ M`, and
`c m ^ 2 ≤ c (2 * M) * c (2 * m - 2 * M)` for `M ≤ m ≤ 2 * M`,
then `c 1 ^ (2 * M) ≤ c (2 * M)`. -/
private theorem abs_chessboard_full_circle
    (M : ℕ) (hM : 0 < M) (c : ℕ → ℝ)
    (hc0 : c 0 = 1)
    (hc_nonneg : ∀ m, m ≤ 2 * M → 0 ≤ c m)
    (hc_lower : ∀ m, m ≤ M → c m ^ 2 ≤ c (2 * m))
    (hc_upper : ∀ m, M ≤ m → m ≤ 2 * M → c m ^ 2 ≤ c (2 * M) * c (2 * m - 2 * M)) :
    c 1 ^ (2 * M) ≤ c (2 * M) := by
  by_cases hcZ : c (2 * M) = 0
  · have hzero : ∀ d m, 1 ≤ m → m ≤ 2 * M → 2 * M - m ≤ d → c m = 0 := by
      intro d
      induction d with
      | zero =>
        intro m hm1 hm2 hd
        have hmEq : m = 2 * M := by omega
        rw [hmEq, hcZ]
      | succ d ih =>
        intro m hm1 hm2 hd
        by_cases hge : M ≤ m
        · have hsq := hc_upper m hge hm2
          rw [hcZ, zero_mul] at hsq
          have hnonneg := hc_nonneg m hm2
          nlinarith
        · have hlt : m < M := Nat.lt_of_not_le hge
          have h2le : 2 * m ≤ 2 * M := by omega
          have hdiff : 2 * M - 2 * m ≤ d := by omega
          have hc2 := ih (2 * m) (by omega) h2le hdiff
          have hsq := hc_lower m hlt.le
          rw [hc2] at hsq
          have hnonneg := hc_nonneg m hm2
          nlinarith
    have hc1 : c 1 = 0 := hzero (2 * M - 1) 1 (by omega) (by omega) (le_refl _)
    rw [hc1, zero_pow (by omega), hcZ]
  · have hcpos : 0 < c (2 * M) :=
      lt_of_le_of_ne (hc_nonneg (2 * M) (le_refl _)) (Ne.symm hcZ)
    let R : ℕ → ℝ := fun m => c m ^ (2 * M) / c (2 * M) ^ m
    have hR0 : R 0 = 1 := by simp [R, hc0]
    have hR_nonneg : ∀ m, m ≤ 2 * M → 0 ≤ R m := fun m hm =>
      div_nonneg (pow_nonneg (hc_nonneg m hm) _) (pow_nonneg hcpos.le _)
    let T : ℕ → ℕ := fun m => if m ≤ M then 2 * m else 2 * m - 2 * M
    have hT_le : ∀ m, m ≤ 2 * M → T m ≤ 2 * M := by
      intro m hm
      dsimp [T]
      split_ifs <;> omega
    have hR_step : ∀ m, m ≤ 2 * M → R m ^ 2 ≤ R (T m) := by
      intro m hm
      dsimp [T]
      split_ifs with hle
      · have hsq := hc_lower m hle
        have hpow : c m ^ (4 * M) ≤ c (2 * m) ^ (2 * M) := by
          have h1 : c m ^ (4 * M) = (c m ^ 2) ^ (2 * M) := by rw [← pow_mul, mul_comm 2 (2 * M)]; ring
          rw [h1]
          exact pow_le_pow_left₀ (sq_nonneg _) hsq (2 * M)
        dsimp [R]
        rw [div_pow, ← pow_mul, ← pow_mul, show m * 2 = 2 * m from mul_comm m 2,
          show 2 * M * 2 = 4 * M from by ring]
        exact div_le_div_of_nonneg_right hpow (pow_nonneg hcpos.le _)
      · have hge : M ≤ m := (Nat.lt_of_not_le hle).le
        have hsq := hc_upper m hge hm
        have hpow : c m ^ (4 * M) ≤ (c (2 * M) * c (2 * m - 2 * M)) ^ (2 * M) := by
          have h1 : c m ^ (4 * M) = (c m ^ 2) ^ (2 * M) := by rw [← pow_mul, mul_comm 2 (2 * M)]; ring
          rw [h1]
          exact pow_le_pow_left₀ (sq_nonneg _) hsq (2 * M)
        dsimp [R]
        rw [div_pow, ← pow_mul, ← pow_mul, show 2 * M * 2 = 4 * M from by ring,
          show m * 2 = 2 * m from mul_comm m 2]
        have hsplit : c (2 * M) ^ (2 * m) =
            c (2 * M) ^ (2 * M) * c (2 * M) ^ (2 * m - 2 * M) := by
          rw [← pow_add, show 2 * M + (2 * m - 2 * M) = 2 * m by omega]
        rw [hsplit]
        calc
          c m ^ (4 * M) / (c (2 * M) ^ (2 * M) * c (2 * M) ^ (2 * m - 2 * M))
            ≤ (c (2 * M) * c (2 * m - 2 * M)) ^ (2 * M) /
                (c (2 * M) ^ (2 * M) * c (2 * M) ^ (2 * m - 2 * M)) :=
              div_le_div_of_nonneg_right hpow (mul_nonneg (pow_nonneg hcpos.le _)
                (pow_nonneg hcpos.le _))
          _ = c (2 * m - 2 * M) ^ (2 * M) / c (2 * M) ^ (2 * m - 2 * M) := by
              rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hcpos.ne')]
    let S : Finset ℕ := Finset.range (2 * M + 1)
    have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨m_max, hm_mem, hm_max⟩ := Finset.exists_max_image S R hSne
    have hm_le : m_max ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
    have hRmax_ge1 : 1 ≤ R m_max := by
      rw [← hR0]
      exact hm_max 0 (Finset.mem_range.mpr (by omega))
    have hRmax_step : R m_max ^ 2 ≤ R m_max :=
      (hR_step m_max hm_le).trans (hm_max (T m_max)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_le m_max hm_le))))
    have hRmax_le1 : R m_max ≤ 1 := by
      nlinarith
    have hR1 : R 1 ≤ 1 :=
      (hm_max 1 (Finset.mem_range.mpr (by omega))).trans hRmax_le1
    dsimp [R] at hR1
    rw [pow_one] at hR1
    exact (div_le_one hcpos).mp hR1

/-- Even-sublattice idempotent chessboard inequality (with `M + 1` exponent):
if `c 0 = 1`, `c ≥ 0`, `c m ^ 2 ≤ c (2 * m)` for `2 * m ≤ M`, and
`c m ^ 2 ≤ c M * c (2 * m - M - 1)` for `M < 2 * m` (`m ≤ M`),
then `c 1 ^ (M + 1) ≤ c M`. -/
private theorem abs_chessboard_even_sublattice
    (M : ℕ) (hM : 0 < M) (c : ℕ → ℝ)
    (hc0 : c 0 = 1)
    (hc_nonneg : ∀ m, m ≤ M → 0 ≤ c m)
    (hc_lower : ∀ m, 2 * m ≤ M → c m ^ 2 ≤ c (2 * m))
    (hc_upper : ∀ m, M < 2 * m → m ≤ M → c m ^ 2 ≤ c M * c (2 * m - M - 1)) :
    c 1 ^ (M + 1) ≤ c M := by
  by_cases hcZ : c M = 0
  · have hzero : ∀ d m, 1 ≤ m → m ≤ M → M - m ≤ d → c m = 0 := by
      intro d
      induction d with
      | zero =>
        intro m hm1 hm2 hd
        have hgt : M < 2 * m := by omega
        have hsq := hc_upper m hgt hm2
        rw [hcZ, zero_mul] at hsq
        have hnonneg := hc_nonneg m hm2
        nlinarith
      | succ d ih =>
        intro m hm1 hm2 hd
        by_cases hgt : M < 2 * m
        · have hsq := hc_upper m hgt hm2
          rw [hcZ, zero_mul] at hsq
          have hnonneg := hc_nonneg m hm2
          nlinarith
        · have hle : 2 * m ≤ M := Nat.le_of_not_lt hgt
          have hdiff : M - 2 * m ≤ d := by omega
          have hc2 := ih (2 * m) (by omega) hle hdiff
          have hsq := hc_lower m hle
          rw [hc2] at hsq
          have hnonneg := hc_nonneg m hm2
          nlinarith
    have hc1 : c 1 = 0 := hzero (M - 1) 1 (by omega) (by omega) (le_refl _)
    rw [hc1, zero_pow (by omega), hcZ]
  · have hcpos : 0 < c M :=
      lt_of_le_of_ne (hc_nonneg M (le_refl _)) (Ne.symm hcZ)
    let R : ℕ → ℝ := fun m => c m ^ (M + 1) / c M ^ m
    have hR0 : R 0 = 1 := by simp [R, hc0]
    let T : ℕ → ℕ := fun m => if 2 * m ≤ M then 2 * m else 2 * m - M - 1
    have hT_le : ∀ m, m ≤ M → T m ≤ M := by
      intro m hm
      dsimp [T]
      split_ifs <;> omega
    have hR_step : ∀ m, m ≤ M → R m ^ 2 ≤ R (T m) := by
      intro m hm
      dsimp [T]
      split_ifs with hle
      · have hsq := hc_lower m hle
        have hpow : c m ^ (2 * (M + 1)) ≤ c (2 * m) ^ (M + 1) := by
          have h1 : c m ^ (2 * (M + 1)) = (c m ^ 2) ^ (M + 1) := by
            rw [← pow_mul, mul_comm 2 (M + 1)]
          rw [h1]
          exact pow_le_pow_left₀ (sq_nonneg _) hsq (M + 1)
        dsimp [R]
        rw [div_pow, ← pow_mul, ← pow_mul, show m * 2 = 2 * m from mul_comm m 2,
          show (M + 1) * 2 = 2 * (M + 1) from mul_comm (M + 1) 2]
        exact div_le_div_of_nonneg_right hpow (pow_nonneg hcpos.le _)
      · have hgt : M < 2 * m := Nat.lt_of_not_le hle
        have hsq := hc_upper m hgt hm
        have hpow : c m ^ (2 * (M + 1)) ≤ (c M * c (2 * m - M - 1)) ^ (M + 1) := by
          have h1 : c m ^ (2 * (M + 1)) = (c m ^ 2) ^ (M + 1) := by
            rw [← pow_mul, mul_comm 2 (M + 1)]
          rw [h1]
          exact pow_le_pow_left₀ (sq_nonneg _) hsq (M + 1)
        dsimp [R]
        rw [div_pow, ← pow_mul, ← pow_mul, show (M + 1) * 2 = 2 * (M + 1) from mul_comm (M + 1) 2,
          show m * 2 = 2 * m from mul_comm m 2]
        have hsplit : c M ^ (2 * m) = c M ^ (M + 1) * c M ^ (2 * m - M - 1) := by
          rw [← pow_add, show M + 1 + (2 * m - M - 1) = 2 * m by omega]
        rw [hsplit]
        calc
          c m ^ (2 * (M + 1)) / (c M ^ (M + 1) * c M ^ (2 * m - M - 1))
            ≤ (c M * c (2 * m - M - 1)) ^ (M + 1) /
                (c M ^ (M + 1) * c M ^ (2 * m - M - 1)) :=
              div_le_div_of_nonneg_right hpow (mul_nonneg (pow_nonneg hcpos.le _)
                (pow_nonneg hcpos.le _))
          _ = c (2 * m - M - 1) ^ (M + 1) / c M ^ (2 * m - M - 1) := by
              rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hcpos.ne')]
    let S : Finset ℕ := Finset.range (M + 1)
    have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨m_max, hm_mem, hm_max⟩ := Finset.exists_max_image S R hSne
    have hm_le : m_max ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
    have hRmax_ge1 : 1 ≤ R m_max := by
      rw [← hR0]
      exact hm_max 0 (Finset.mem_range.mpr (by omega))
    have hRmax_step : R m_max ^ 2 ≤ R m_max :=
      (hR_step m_max hm_le).trans (hm_max (T m_max)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_le m_max hm_le))))
    have hRmax_le1 : R m_max ≤ 1 := by nlinarith
    have hR1 : R 1 ≤ 1 :=
      (hm_max 1 (Finset.mem_range.mpr (by omega))).trans hRmax_le1
    dsimp [R] at hR1
    rw [pow_one] at hR1
    exact (div_le_one hcpos).mp hR1

end AbstractChessboard

section SymmetryAndCauchySchwarz

private noncomputable def su3CBWilsonProb
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    Measure (FourDimensionalGroupLinks SU3Matrix L) :=
  ((su3FiniteWilsonProbability L β hβ :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
    Measure (FourDimensionalGroupLinks SU3Matrix L))

private noncomputable def su3CBHaar (L : ℕ) [NeZero L] :
    Measure (FourDimensionalGroupLinks SU3Matrix L) :=
  ((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
    Measure (FourDimensionalGroupLinks SU3Matrix L))

private def su3CBCoordPermLinks
    (L : ℕ)
    (eCoord : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    FourDimensionalGroupLinks SU3Matrix L :=
  fun x μ => links (eCoord (x, μ)).1 (eCoord (x, μ)).2

private noncomputable def su3CBCoordPermEquiv
    (L : ℕ)
    (eCoord : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4)) :
    FourDimensionalGroupLinks SU3Matrix L ≃ᵐ FourDimensionalGroupLinks SU3Matrix L where
  toFun := su3CBCoordPermLinks L eCoord
  invFun := su3CBCoordPermLinks L eCoord.symm
  left_inv links := by funext x μ; simp [su3CBCoordPermLinks]
  right_inv links := by funext x μ; simp [su3CBCoordPermLinks]
  measurable_toFun := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact (measurable_pi_apply (eCoord (x, μ)).2).comp (measurable_pi_apply (eCoord (x, μ)).1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact (measurable_pi_apply (eCoord.symm (x, μ)).2).comp
      (measurable_pi_apply (eCoord.symm (x, μ)).1)

private theorem su3CB_coordPermEquiv_apply
    (L : ℕ)
    (eCoord : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3CBCoordPermEquiv L eCoord links x μ =
      links (eCoord (x, μ)).1 (eCoord (x, μ)).2 := rfl

private theorem su3CB_haar_coordPerm_measurePreserving
    (L : ℕ) [NeZero L]
    (eCoord : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4)) :
    MeasurePreserving (su3CBCoordPermEquiv L eCoord)
      (su3CBHaar L) (su3CBHaar L) := by
  change MeasurePreserving (su3CBCoordPermLinks L eCoord) (su3CBHaar L) (su3CBHaar L)
  dsimp [su3CBHaar]
  rw [four_dimensional_native_haar_eq_product_haar_closed SU3Matrix L]
  let Coord := FourDimensionalTorusSite L × Fin 4
  let h : Measure SU3Matrix :=
    ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) : Measure SU3Matrix)
  haveI : IsProbabilityMeasure h := inferInstance
  let eFlat : FourDimensionalGroupLinks SU3Matrix L ≃ᵐ (Coord → SU3Matrix) :=
    (MeasurableEquiv.curry (FourDimensionalTorusSite L) (Fin 4) SU3Matrix).symm
  have heFlat : MeasurePreserving eFlat
      ((fourDimensionalProductLinkHaar SU3Matrix L :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))
      (Measure.pi (fun _ : Coord => h)) := by
    refine ⟨eFlat.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hprod_coe :
        ((fourDimensionalProductLinkHaar SU3Matrix L :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)) =
        Measure.pi (fun _ : FourDimensionalTorusSite L => Measure.pi (fun _ : Fin 4 => h)) := by
      ext t ht
      simp [fourDimensionalProductLinkHaar, ProbabilityMeasure.pi, h]
    rw [hprod_coe, Measure.map_apply eFlat.measurable (MeasurableSet.univ_pi hs)]
    have hpre :
        eFlat ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun x : FourDimensionalTorusSite L =>
            Set.univ.pi (fun μ : Fin 4 => s (x, μ))) := by
      ext links
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun hx x μ => hx (x, μ), fun hx ⟨x, μ⟩ => hx x μ⟩
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ x : FourDimensionalTorusSite L,
        (Measure.pi (fun _ : Fin 4 => h)) (Set.univ.pi (fun μ : Fin 4 => s (x, μ))) =
          ∏ μ : Fin 4, h (s (x, μ)) := fun x => Measure.pi_pi _ _
    simp_rw [hinner]
    exact (Fintype.prod_prod_type' (fun x μ => h (s (x, μ)))).symm
  let ePerm : (Coord → SU3Matrix) ≃ᵐ (Coord → SU3Matrix) :=
    { toFun := fun f q => f (eCoord q)
      invFun := fun f q => f (eCoord.symm q)
      left_inv := fun f => by funext q; simp
      right_inv := fun f => by funext q; simp
      measurable_toFun := measurable_pi_lambda _ fun q => measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun q => measurable_pi_apply _ }
  have hePerm : MeasurePreserving ePerm
      (Measure.pi (fun _ : Coord => h)) (Measure.pi (fun _ : Coord => h)) := by
    have hfun : (⇑ePerm : (Coord → SU3Matrix) → (Coord → SU3Matrix)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Coord => SU3Matrix) eCoord.symm) := by
      funext f q
      simp only [ePerm, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
        Equiv.piCongrLeft_apply, Equiv.symm_symm, eq_rec_constant]
      rfl
    exact hfun ▸ measurePreserving_piCongrLeft (fun _ => h) eCoord.symm
  have hcomp : su3CBCoordPermLinks L eCoord = eFlat.symm ∘ ePerm ∘ eFlat := by
    funext links x μ
    simp only [Function.comp_apply, eFlat, MeasurableEquiv.symm_symm]
    rw [MeasurableEquiv.curry_apply]
    rfl
  rw [hcomp]
  exact heFlat.symm.comp (hePerm.comp heFlat)

private theorem su3CB_wilson_expectation_invariant
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (T : FourDimensionalGroupLinks SU3Matrix L ≃ᵐ FourDimensionalGroupLinks SU3Matrix L)
    (hHaar : MeasurePreserving T (su3CBHaar L) (su3CBHaar L))
    (hAct : ∀ links,
      fourDimensionalClassAction L su3ClassCost (T links) β =
        fourDimensionalClassAction L su3ClassCost links β)
    (f : FourDimensionalGroupLinks SU3Matrix L → ℝ) :
    (∫ links, f (T links) ∂su3CBWilsonProb L β hβ) =
      ∫ links, f links ∂su3CBWilsonProb L β hβ := by
  have htilted (g : FourDimensionalGroupLinks SU3Matrix L → ℝ) :
      (∫ links, g links ∂su3CBWilsonProb L β hβ) =
        (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * g links
          ∂su3CBHaar L) /
          (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
            ∂su3CBHaar L) := by
    change (∫ links, g links
      ∂((su3CBHaar L).tilted
        (fun links => -(fourDimensionalClassAction L su3ClassCost links β)))) = _
    rw [MeasureTheory.integral_tilted]
    simp only [smul_eq_mul]
    simp_rw [div_mul_eq_mul_div]
    rw [MeasureTheory.integral_div]
  rw [htilted (fun links => f (T links)), htilted f]
  congr 1
  have hpre :
      (fun links =>
        Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * f (T links)) =
      (fun links =>
        (Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * f links)) ∘ T := by
    funext links
    simp [Function.comp_apply, hAct links]
  rw [hpre]
  exact hHaar.integral_comp'
    (fun links => Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * f links)

private def su3CBSiteTranslateEquiv (L : ℕ) (a : FourDimensionalTorusSite L) :
    (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4) :=
  Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 4))

private theorem su3CB_siteTranslateEquiv_apply
    {L : ℕ} (a : FourDimensionalTorusSite L) (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3CBSiteTranslateEquiv L a (x, μ) = (x + a, μ) := rfl

private theorem su3CB_shift_add_right
    {L : ℕ} (x a : FourDimensionalTorusSite L) (ρ : Fin 4) :
    fourDimensionalShift (x + a) ρ = fourDimensionalShift x ρ + a := by
  ext α
  by_cases hα : α = ρ
  · subst hα; simp [fourDimensionalShift, add_assoc, add_comm, add_left_comm]
  · simp [fourDimensionalShift, hα]

private theorem su3CB_plaquette_siteTranslate
    {L : ℕ} (a : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette (su3CBCoordPermEquiv L (su3CBSiteTranslateEquiv L a) links) x μ ν =
      fourDimensionalPlaquette links (x + a) μ ν := by
  unfold fourDimensionalPlaquette
  simp only [su3CB_coordPermEquiv_apply, su3CB_siteTranslateEquiv_apply]
  rw [su3CB_shift_add_right x a μ, su3CB_shift_add_right x a ν]

private theorem su3CB_action_siteTranslate_invariant
    (L : ℕ) [NeZero L] (a : FourDimensionalTorusSite L) (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    fourDimensionalClassAction L su3ClassCost
      (su3CBCoordPermEquiv L (su3CBSiteTranslateEquiv L a) links) β =
      fourDimensionalClassAction L su3ClassCost links β := by
  unfold fourDimensionalClassAction
  refine congrArg (β * ·) ?_
  refine Finset.sum_equiv
    (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 4 × Fin 4))) ?_ ?_
  · intro p
    simp only [fourDimensionalPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.prodCongr_apply, Prod.map_snd, Equiv.refl_apply]
  · intro p _
    exact congrArg su3ClassCost (su3CB_plaquette_siteTranslate a links p.1 p.2.1 p.2.2)

private def su3CBAxisSiteMap (L : ℕ) (π : Equiv.Perm (Fin 4))
    (x : FourDimensionalTorusSite L) : FourDimensionalTorusSite L :=
  fun α => x (π.symm α)

private def su3CBAxisSiteEquiv (L : ℕ) (π : Equiv.Perm (Fin 4)) :
    FourDimensionalTorusSite L ≃ FourDimensionalTorusSite L where
  toFun := su3CBAxisSiteMap L π
  invFun := fun x α => x (π α)
  left_inv := fun x => by funext α; simp [su3CBAxisSiteMap]
  right_inv := fun x => by funext α; simp [su3CBAxisSiteMap]

private def su3CBAxisCoordEquiv (L : ℕ) (π : Equiv.Perm (Fin 4)) :
    (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4) :=
  Equiv.prodCongr (su3CBAxisSiteEquiv L π) π

private theorem su3CB_axisCoordEquiv_apply
    {L : ℕ} (π : Equiv.Perm (Fin 4)) (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3CBAxisCoordEquiv L π (x, μ) = (su3CBAxisSiteMap L π x, π μ) := rfl

private theorem su3CB_axisSiteMap_shift
    {L : ℕ} (π : Equiv.Perm (Fin 4)) (x : FourDimensionalTorusSite L) (ρ : Fin 4) :
    su3CBAxisSiteMap L π (fourDimensionalShift x ρ) =
      fourDimensionalShift (su3CBAxisSiteMap L π x) (π ρ) := by
  ext α
  dsimp [su3CBAxisSiteMap, fourDimensionalShift]
  by_cases hα : α = π ρ
  · subst hα
    rw [π.symm_apply_apply, Function.update_self, Function.update_self]
  · have hsymm : π.symm α ≠ ρ := by
      intro h
      exact hα (by simpa using congrArg π h)
    rw [Function.update_of_ne hsymm, Function.update_of_ne hα]
    rfl

private theorem su3CB_plaquette_axisPerm
    {L : ℕ} (π : Equiv.Perm (Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette (su3CBCoordPermEquiv L (su3CBAxisCoordEquiv L π) links) x μ ν =
      fourDimensionalPlaquette links (su3CBAxisSiteMap L π x) (π μ) (π ν) := by
  unfold fourDimensionalPlaquette
  simp only [su3CB_coordPermEquiv_apply, su3CB_axisCoordEquiv_apply]
  rw [su3CB_axisSiteMap_shift π x μ, su3CB_axisSiteMap_shift π x ν]

private theorem su3CB_plaquette_swap_axes
    {G : Type*} [Group G] {L : ℕ}
    (links : FourDimensionalGroupLinks G L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette links x ν μ =
      (fourDimensionalPlaquette links x μ ν)⁻¹ := by
  unfold fourDimensionalPlaquette
  group

private theorem su3CB_action_axisPerm_invariant
    (L : ℕ) [NeZero L] (π : Equiv.Perm (Fin 4)) (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    fourDimensionalClassAction L su3ClassCost
      (su3CBCoordPermEquiv L (su3CBAxisCoordEquiv L π) links) β =
      fourDimensionalClassAction L su3ClassCost links β := by
  unfold fourDimensionalClassAction
  refine congrArg (β * ·) ?_
  refine Finset.sum_bij'
    (fun p _ =>
      (su3CBAxisSiteEquiv L π p.1,
        if π p.2.1 < π p.2.2 then (π p.2.1, π p.2.2) else (π p.2.2, π p.2.1)))
    (fun q _ =>
      ((su3CBAxisSiteEquiv L π).symm q.1,
        if π.symm q.2.1 < π.symm q.2.2 then (π.symm q.2.1, π.symm q.2.2)
        else (π.symm q.2.2, π.symm q.2.1)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hμν : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (fun e => hμν.ne (π.injective e.symm))
  · intro q hq
    have hαβ : q.2.1 < q.2.2 := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (fun e => hαβ.ne (π.symm.injective e.symm))
  · intro p hp
    have hμν : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp).2
    by_cases h : π p.2.1 < π p.2.2
    · refine Prod.ext ((su3CBAxisSiteEquiv L π).left_inv p.1) ?_
      simp [h, hμν]
    · refine Prod.ext ((su3CBAxisSiteEquiv L π).left_inv p.1) ?_
      simp [h, not_lt_of_gt hμν]
  · intro q hq
    have hαβ : q.2.1 < q.2.2 := (Finset.mem_filter.mp hq).2
    by_cases h : π.symm q.2.1 < π.symm q.2.2
    · refine Prod.ext ((su3CBAxisSiteEquiv L π).right_inv q.1) ?_
      simp [h, hαβ]
    · refine Prod.ext ((su3CBAxisSiteEquiv L π).right_inv q.1) ?_
      simp [h, not_lt_of_gt hαβ]
  · intro p _
    rw [su3CB_plaquette_axisPerm]
    dsimp only [su3CBAxisSiteEquiv, Equiv.coe_fn_mk]
    split_ifs with h
    · rfl
    · rw [su3CB_plaquette_swap_axes links (su3CBAxisSiteMap L π p.1) (π p.2.2) (π p.2.1)]
      exact (su3_class_cost_inv _).symm

private theorem su3CB_pos_half_observable_cauchy_schwarz
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β)
    (F G : SU3PosHalfObservable M) :
    (∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂su3CBWilsonProb (2 * M) β hβ) ^ 2 ≤
      (∫ links, F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
        ∂su3CBWilsonProb (2 * M) β hβ) *
      (∫ links, G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
        ∂su3CBWilsonProb (2 * M) β hβ) := by
  let data := su3SiteHyperplaneOSGramData M β hβ
  letI : InnerProductSpace ℝ data.PreHilbert := data.preHilbertInnerProductSpace
  have hcs := su3_site_hyperplane_os_gram_cauchy_schwarz M β hβ F G
  have hsq :
      (@inner ℝ data.PreHilbert _ (Submodule.Quotient.mk F) (Submodule.Quotient.mk G)) ^ 2 ≤
        ‖(Submodule.Quotient.mk F : data.PreHilbert)‖ ^ 2 *
          ‖(Submodule.Quotient.mk G : data.PreHilbert)‖ ^ 2 := by
    have h0 : 0 ≤ ‖(Submodule.Quotient.mk F : data.PreHilbert)‖ *
        ‖(Submodule.Quotient.mk G : data.PreHilbert)‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      (@inner ℝ data.PreHilbert _ (Submodule.Quotient.mk F) (Submodule.Quotient.mk G)) ^ 2
        = |@inner ℝ data.PreHilbert _ (Submodule.Quotient.mk F) (Submodule.Quotient.mk G)| ^ 2 :=
            (sq_abs _).symm
      _ ≤ (‖(Submodule.Quotient.mk F : data.PreHilbert)‖ *
            ‖(Submodule.Quotient.mk G : data.PreHilbert)‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖(Submodule.Quotient.mk F : data.PreHilbert)‖ ^ 2 *
            ‖(Submodule.Quotient.mk G : data.PreHilbert)‖ ^ 2 := mul_pow _ _ _
  have hnorm_sq : ∀ H : SU3PosHalfObservable M,
      ‖(Submodule.Quotient.mk H : data.PreHilbert)‖ ^ 2 =
        @inner ℝ data.PreHilbert _ (Submodule.Quotient.mk H) (Submodule.Quotient.mk H) := by
    intro H
    exact (real_inner_self_eq_norm_sq (Submodule.Quotient.mk H : data.PreHilbert)).symm
  rw [hnorm_sq F, hnorm_sq G] at hsq
  exact hsq

private theorem su3CB_plaquette_posOrBdry_depends
    (M : ℕ) [NeZero M]
    {l₁ l₂ : FourDimensionalGroupLinks SU3Matrix (2 * M)}
    (hEq : ∀ q, isSU3PosOrBdryCoord M q → l₁ q.1 q.2 = l₂ q.1 q.2)
    {p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4}
    (hlt : p.2.1 < p.2.2)
    (hp : isSU3PosPlaquette M p ∨ isSU3BdryPlaquette M p) :
    fourDimensionalPlaquette l₁ p.1 p.2.1 p.2.2 =
      fourDimensionalPlaquette l₂ p.1 p.2.1 p.2.2 := by
  rcases hp with hpos | hbdry
  · exact su3_plaquette_pos_depends_on_posOrBdry M hEq hlt hpos
  · exact su3_plaquette_bdry_depends_on_bdry M
      (fun q hq => hEq q (Or.inr hq)) hlt hbdry

end SymmetryAndCauchySchwarz

section FourAxisReplication

private noncomputable def su3PlaqCostEvent
    (L : ℕ) (ε : ℝ)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) : ℝ :=
  if ε ≤ su3ClassCost (fourDimensionalPlaquette links x μ ν) then 1 else 0

private theorem su3PlaqCostEvent_bounds
    (L : ℕ) (ε : ℝ) (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    0 ≤ su3PlaqCostEvent L ε x μ ν links ∧
      su3PlaqCostEvent L ε x μ ν links ≤ 1 := by
  dsimp [su3PlaqCostEvent]
  split_ifs <;> norm_num

private theorem su3PlaqCostEvent_idem
    (L : ℕ) (ε : ℝ) (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3PlaqCostEvent L ε x μ ν links * su3PlaqCostEvent L ε x μ ν links =
      su3PlaqCostEvent L ε x μ ν links := by
  dsimp [su3PlaqCostEvent]
  split_ifs <;> norm_num

private theorem su3PlaqCostEvent_measurable
    (L : ℕ) (ε : ℝ) (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    Measurable (su3PlaqCostEvent L ε x μ ν) := by
  have hplaq : Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      su3ClassCost (fourDimensionalPlaquette links x μ ν)) := by
    refine su3_class_cost_measurable.comp ?_
    unfold fourDimensionalPlaquette
    have heval : ∀ y ρ, Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L => links y ρ) :=
      fun y ρ => (measurable_pi_apply ρ).comp (measurable_pi_apply y)
    exact (((heval x μ).mul (heval (fourDimensionalShift x μ) ν)).mul
      (heval (fourDimensionalShift x ν) μ).inv).mul (heval x ν).inv
  exact Measurable.ite (measurableSet_Ici.preimage hplaq) measurable_const measurable_const

private noncomputable def su3PlaqCostProd
    {ι : Type*} (L : ℕ) (ε : ℝ)
    (S : Finset ι) (toPlaq : ι → FourDimensionalTorusSite L × Fin 4 × Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) : ℝ :=
  ∏ i ∈ S, su3PlaqCostEvent L ε (toPlaq i).1 (toPlaq i).2.1 (toPlaq i).2.2 links

private theorem su3PlaqCostProd_bounds
    {ι : Type*} (L : ℕ) (ε : ℝ)
    (S : Finset ι) (toPlaq : ι → FourDimensionalTorusSite L × Fin 4 × Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    0 ≤ su3PlaqCostProd L ε S toPlaq links ∧
      su3PlaqCostProd L ε S toPlaq links ≤ 1 := by
  unfold su3PlaqCostProd
  refine ⟨Finset.prod_nonneg fun i _ => (su3PlaqCostEvent_bounds L ε _ _ _ _).1, ?_⟩
  exact Finset.prod_le_one (fun i _ => (su3PlaqCostEvent_bounds L ε _ _ _ _).1)
    (fun i _ => (su3PlaqCostEvent_bounds L ε _ _ _ _).2)

private theorem su3PlaqCostProd_measurable
    {ι : Type*} (L : ℕ) (ε : ℝ)
    (S : Finset ι) (toPlaq : ι → FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Measurable (su3PlaqCostProd L ε S toPlaq) := by
  unfold su3PlaqCostProd
  exact Finset.measurable_prod S fun i _ =>
    su3PlaqCostEvent_measurable L ε (toPlaq i).1 (toPlaq i).2.1 (toPlaq i).2.2

private noncomputable def su3PlaqCostProdPosObs
    (M : ℕ) [NeZero M] (ε : ℝ) {ι : Type*}
    (S : Finset ι) (toPlaq : ι → FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)
    (hSupp : ∀ i ∈ S, (toPlaq i).2.1 < (toPlaq i).2.2 ∧
      (isSU3PosPlaquette M (toPlaq i) ∨ isSU3BdryPlaquette M (toPlaq i))) :
    SU3PosHalfObservable M where
  toFun := su3PlaqCostProd (2 * M) ε S toPlaq
  measurable := su3PlaqCostProd_measurable (2 * M) ε S toPlaq
  bounded := ⟨1, fun links => by
    have hbd := su3PlaqCostProd_bounds (2 * M) ε S toPlaq links
    rw [abs_of_nonneg hbd.1]
    exact hbd.2⟩
  supported := fun l₁ l₂ hEq => by
    unfold su3PlaqCostProd
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hlt, hpos⟩ := hSupp i hi
    simp only [su3PlaqCostEvent]
    rw [su3CB_plaquette_posOrBdry_depends M hEq hlt hpos]

private theorem su3PlaqCostEvent_siteTranslate
    {L : ℕ} (ε : ℝ) (a : FourDimensionalTorusSite L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3PlaqCostEvent L ε x μ ν
        (su3CBCoordPermEquiv L (su3CBSiteTranslateEquiv L a) links) =
      su3PlaqCostEvent L ε (x + a) μ ν links := by
  simp only [su3PlaqCostEvent, su3CB_plaquette_siteTranslate]

private theorem su3PlaqCostEvent_axisPerm
    {L : ℕ} (ε : ℝ) (π : Equiv.Perm (Fin 4))
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3PlaqCostEvent L ε x μ ν
        (su3CBCoordPermEquiv L (su3CBAxisCoordEquiv L π) links) =
      su3PlaqCostEvent L ε (su3CBAxisSiteMap L π x) (π μ) (π ν) links := by
  simp only [su3PlaqCostEvent, su3CB_plaquette_axisPerm]

private theorem su3PlaqCostEvent_swap_dir
    {L : ℕ} (ε : ℝ) (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3PlaqCostEvent L ε x ν μ links = su3PlaqCostEvent L ε x μ ν links := by
  rw [su3PlaqCostEvent, su3PlaqCostEvent, su3CB_plaquette_swap_axes, su3_class_cost_inv]

private noncomputable def slice01
    (M : ℕ) [NeZero M] (ε : ℝ) (S₁ : Finset (ZMod (2 * M)))
    (k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  ∏ s ∈ S₁, su3PlaqCostEvent (2 * M) ε
    (fun α => if α = 0 then k else if α = 1 then s else 0) 0 1 links

private theorem slice01_bounds (M : ℕ) [NeZero M] (ε : ℝ)
    (S₁ : Finset (ZMod (2 * M))) (k : ZMod (2 * M))
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    0 ≤ slice01 M ε S₁ k links ∧ slice01 M ε S₁ k links ≤ 1 := by
  unfold slice01
  exact ⟨Finset.prod_nonneg fun s _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1,
    Finset.prod_le_one (fun s _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1)
      (fun s _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).2)⟩

private theorem slice01_timeReflect
    (M : ℕ) [NeZero M] (ε : ℝ) (S₁ : Finset (ZMod (2 * M)))
    (k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    slice01 M ε S₁ k (su3SiteTimeReflectLinks (2 * M) links) =
      slice01 M ε S₁ (-k - 1) links := by
  unfold slice01
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [su3PlaqCostEvent]
  have htr := su3_plaquette_cost_timeReflect_temporal (2 * M) links
    (fun α => if α = 0 then k else if α = 1 then s else 0) (by decide : (1 : Fin 4) ≠ 0)
  have hupd :
      Function.update (fun α : Fin 4 => if α = 0 then k else if α = 1 then s else 0) 0
          (-(if (0 : Fin 4) = 0 then k else if (0 : Fin 4) = 1 then s else 0) - 1) =
        (fun α : Fin 4 => if α = 0 then -k - 1 else if α = 1 then s else 0) := by
    ext α
    fin_cases α <;> simp
  rw [htr, hupd]

private def slice01_axis0ShiftSite (M : ℕ) (a : ZMod (2 * M)) :
    FourDimensionalTorusSite (2 * M) :=
  fun α => if α = 0 then a else 0

private theorem slice01_translate0
    (M : ℕ) [NeZero M] (ε : ℝ) (S₁ : Finset (ZMod (2 * M)))
    (a k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    slice01 M ε S₁ k
        (su3CBCoordPermEquiv (2 * M)
          (su3CBSiteTranslateEquiv (2 * M) (slice01_axis0ShiftSite M a)) links) =
      slice01 M ε S₁ (k + a) links := by
  unfold slice01
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [su3PlaqCostEvent_siteTranslate]
  have hsite :
      (fun α : Fin 4 => if α = 0 then k else if α = 1 then s else 0) +
          slice01_axis0ShiftSite M a =
        (fun α : Fin 4 => if α = 0 then k + a else if α = 1 then s else 0) := by
    ext α
    fin_cases α <;> simp [slice01_axis0ShiftSite]
  rw [hsite]

private theorem su3_replicate_along_axis0_temporal
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    (S₁ : Finset (ZMod (2 * M))) :
    (∫ links, slice01 M ε S₁ 0 links ∂su3CBWilsonProb (2 * M) β hβ) ^ (2 * M) ≤
      ∫ links, (∏ k : ZMod (2 * M), slice01 M ε S₁ k links)
        ∂su3CBWilsonProb (2 * M) β hβ := by
  have hM : 0 < M := NeZero.pos M
  let c : ℕ → ℝ := fun m =>
    ∫ links, (∏ j ∈ Finset.range m, slice01 M ε S₁ (j : ZMod (2 * M)) links)
      ∂su3CBWilsonProb (2 * M) β hβ
  have hc0 : c 0 = 1 := by
    dsimp [c]
    letI : IsProbabilityMeasure (su3CBWilsonProb (2 * M) β hβ) := by
      dsimp [su3CBWilsonProb]; infer_instance
    simp [MeasureTheory.integral_const, probReal_univ]
  have hc_nonneg : ∀ m, m ≤ 2 * M → 0 ≤ c m := fun m _ => by
    dsimp [c]
    exact MeasureTheory.integral_nonneg fun links =>
      Finset.prod_nonneg fun j _ => (slice01_bounds M ε S₁ _ links).1
  let mkPosObs : ∀ (J : Finset ℕ), (∀ j ∈ J, j < M) → SU3PosHalfObservable M := fun J hJ =>
    su3PlaqCostProdPosObs M ε (J ×ˢ S₁)
      (fun p => (fun α => if α = 0 then (p.1 : ZMod (2 * M)) else if α = 1 then p.2 else 0,
        0, 1))
      (fun p hp => by
        dsimp only
        refine ⟨show (0 : Fin 4) < 1 by decide, Or.inl (Or.inl ⟨rfl, ?_⟩)⟩
        have hj : p.1 < M := hJ p.1 (Finset.mem_product.mp hp).1
        have hj2M : p.1 < 2 * M := by omega
        dsimp only
        simp only [↓reduceIte]
        rw [ZMod.val_natCast_of_lt hj2M]
        exact hj)
  have hc_lower : ∀ m, m ≤ M → c m ^ 2 ≤ c (2 * m) := by
    intro m hm
    let F : SU3PosHalfObservable M := mkPosObs (Finset.range m) (fun j hj => by
      have := Finset.mem_range.mp hj; omega)
    let G : SU3PosHalfObservable M :=
      { toFun := fun _ => 1
        measurable := measurable_const
        bounded := ⟨1, fun _ => by norm_num⟩
        supported := fun _ _ _ => rfl }
    have hcs := su3CB_pos_half_observable_cauchy_schwarz M β hβ F G
    have hLHS :
        (∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = c m := by
      dsimp only [c]
      refine integral_congr_ae (ae_of_all _ fun links => ?_)
      dsimp only [F, G, mkPosObs, su3PlaqCostProdPosObs, su3PlaqCostProd, slice01]
      rw [mul_one, Finset.prod_product]
    have hG_norm :
        (∫ links, G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = 1 := by
      dsimp [G]
      letI : IsProbabilityMeasure (su3CBWilsonProb (2 * M) β hβ) := by
        dsimp [su3CBWilsonProb]; infer_instance
      simp [MeasureTheory.integral_const, probReal_univ]
    have hF_norm :
        (∫ links, F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = c (2 * m) := by
      let eTrans := su3CBCoordPermEquiv (2 * M)
        (su3CBSiteTranslateEquiv (2 * M) (slice01_axis0ShiftSite M (m : ZMod (2 * M))))
      have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ eTrans
        (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
        (su3CB_action_siteTranslate_invariant (2 * M) _ β)
        (fun links => F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links))
      rw [← hinv]
      dsimp only [c]
      refine integral_congr_ae (ae_of_all _ fun links => ?_)
      dsimp only [F, mkPosObs, su3PlaqCostProdPosObs, su3PlaqCostProd]
      rw [Finset.prod_product, Finset.prod_product]
      change (∏ j ∈ Finset.range m, slice01 M ε S₁ (j : ZMod (2 * M)) (eTrans links)) *
          (∏ j ∈ Finset.range m, slice01 M ε S₁ (j : ZMod (2 * M))
            (su3SiteTimeReflectLinks (2 * M) (eTrans links))) =
        ∏ j ∈ Finset.range (2 * m), slice01 M ε S₁ (j : ZMod (2 * M)) links
      have hleft :
          (∏ j ∈ Finset.range m, slice01 M ε S₁ (j : ZMod (2 * M)) (eTrans links)) =
            ∏ j ∈ Finset.Ico m (2 * m), slice01 M ε S₁ (j : ZMod (2 * M)) links := by
        have heq : ∀ j ∈ Finset.range m,
            slice01 M ε S₁ (j : ZMod (2 * M)) (eTrans links) =
              slice01 M ε S₁ ((j + m : ℕ) : ZMod (2 * M)) links := by
          intro j _
          dsimp [eTrans]
          rw [slice01_translate0]
          refine congrArg (fun z => slice01 M ε S₁ z links) ?_
          exact zmod_natCast_add_eq (2 * M) j m (j + m) rfl
        rw [Finset.prod_congr rfl heq]
        exact prod_nat_bij (Finset.range m) (Finset.Ico m (2 * m)) _ _ (fun j => j + m)
          (fun j hj => Finset.mem_Ico.mpr
            ⟨by dsimp only; omega, by dsimp only; have := Finset.mem_range.mp hj; omega⟩)
          (fun j₁ _ j₂ _ h => by dsimp only at h; omega)
          (fun k hk => ⟨k - m, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
            by dsimp only; have := Finset.mem_Ico.mp hk; omega⟩)
          (fun _ _ => rfl)
      have hright :
          (∏ j ∈ Finset.range m, slice01 M ε S₁ (j : ZMod (2 * M))
              (su3SiteTimeReflectLinks (2 * M) (eTrans links))) =
            ∏ j ∈ Finset.range m, slice01 M ε S₁ (j : ZMod (2 * M)) links := by
        have htr : ∀ j ∈ Finset.range m,
            slice01 M ε S₁ (j : ZMod (2 * M)) (su3SiteTimeReflectLinks (2 * M) (eTrans links)) =
              slice01 M ε S₁ (((m - 1 - j : ℕ) : ZMod (2 * M))) links := by
          intro j hj
          have hj_lt : j < m := Finset.mem_range.mp hj
          dsimp [eTrans]
          rw [slice01_timeReflect, slice01_translate0]
          refine congrArg (fun z => slice01 M ε S₁ z links) ?_
          have hadd := zmod_natCast_add_eq (2 * M) (m - 1 - j) (j + 1) m (by omega)
          push_cast at hadd
          linear_combination -hadd
        rw [Finset.prod_congr rfl htr]
        exact prod_nat_bij (Finset.range m) (Finset.range m) _ _ (fun j => m - 1 - j)
          (fun j hj => Finset.mem_range.mpr
            (by dsimp only; have := Finset.mem_range.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h => by
            dsimp only at h
            have h1 := Finset.mem_range.mp hj₁
            have h2 := Finset.mem_range.mp hj₂
            omega)
          (fun k hk => ⟨m - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
            by dsimp only; have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ => rfl)
      rw [hleft, hright, mul_comm]
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_range] at h1
        rw [Finset.mem_Ico] at h2
        omega
      rw [← Finset.prod_union hdisj, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m)
        (by omega : m ≤ 2 * m)]
    rw [hLHS, hF_norm, hG_norm, mul_one] at hcs
    exact hcs
  have hc_upper : ∀ m, M ≤ m → m ≤ 2 * M → c m ^ 2 ≤ c (2 * M) * c (2 * m - 2 * M) := by
    intro m hm1 hm2
    let F : SU3PosHalfObservable M := mkPosObs (Finset.range M) (fun j hj => Finset.mem_range.mp hj)
    let G : SU3PosHalfObservable M := mkPosObs (Finset.Ico (2 * M - m) M) (fun j hj =>
      (Finset.mem_Ico.mp hj).2)
    have hcs := su3CB_pos_half_observable_cauchy_schwarz M β hβ F G
    have hLHS :
        (∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = c m := by
      dsimp only [c]
      refine integral_congr_ae (ae_of_all _ fun links => ?_)
      dsimp only [F, G, mkPosObs, su3PlaqCostProdPosObs, su3PlaqCostProd]
      rw [Finset.prod_product, Finset.prod_product]
      change (∏ j ∈ Finset.range M, slice01 M ε S₁ (j : ZMod (2 * M)) links) *
          (∏ j ∈ Finset.Ico (2 * M - m) M, slice01 M ε S₁ (j : ZMod (2 * M))
            (su3SiteTimeReflectLinks (2 * M) links)) =
        ∏ j ∈ Finset.range m, slice01 M ε S₁ (j : ZMod (2 * M)) links
      have hGref :
          (∏ j ∈ Finset.Ico (2 * M - m) M, slice01 M ε S₁ (j : ZMod (2 * M))
              (su3SiteTimeReflectLinks (2 * M) links)) =
            ∏ j ∈ Finset.Ico M m, slice01 M ε S₁ (j : ZMod (2 * M)) links := by
        have htr : ∀ j ∈ Finset.Ico (2 * M - m) M,
            slice01 M ε S₁ (j : ZMod (2 * M)) (su3SiteTimeReflectLinks (2 * M) links) =
              slice01 M ε S₁ (((2 * M - 1 - j : ℕ) : ZMod (2 * M))) links := by
          intro j hj
          have hj_lt : j < M := (Finset.mem_Ico.mp hj).2
          rw [slice01_timeReflect]
          refine congrArg (fun z => slice01 M ε S₁ z links) ?_
          have hadd := zmod_natCast_add_eq (2 * M) (2 * M - 1 - j) (j + 1) (2 * M) (by omega)
          rw [ZMod.natCast_self] at hadd
          push_cast at hadd
          linear_combination -hadd
        rw [Finset.prod_congr rfl htr]
        exact prod_nat_bij (Finset.Ico (2 * M - m) M) (Finset.Ico M m) _ _ (fun j => 2 * M - 1 - j)
          (fun j hj => Finset.mem_Ico.mpr
            ⟨by dsimp only; have := Finset.mem_Ico.mp hj; omega,
             by dsimp only; have := Finset.mem_Ico.mp hj; omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h => by
            dsimp only at h
            have h1 := Finset.mem_Ico.mp hj₁
            have h2 := Finset.mem_Ico.mp hj₂
            omega)
          (fun k hk => ⟨2 * M - 1 - k, Finset.mem_Ico.mpr
            ⟨by have := Finset.mem_Ico.mp hk; omega,
             by have := Finset.mem_Ico.mp hk; omega⟩,
            by dsimp only; have := Finset.mem_Ico.mp hk; omega⟩)
          (fun _ _ => rfl)
      rw [hGref]
      have hdisj : Disjoint (Finset.range M) (Finset.Ico M m) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_range] at h1
        rw [Finset.mem_Ico] at h2
        omega
      rw [← Finset.prod_union hdisj, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le M) hm1]
    have hF_norm :
        (∫ links, F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = c (2 * M) := by
      dsimp only [c]
      refine integral_congr_ae (ae_of_all _ fun links => ?_)
      dsimp only [F, mkPosObs, su3PlaqCostProdPosObs, su3PlaqCostProd]
      rw [Finset.prod_product, Finset.prod_product]
      change (∏ j ∈ Finset.range M, slice01 M ε S₁ (j : ZMod (2 * M)) links) *
          (∏ j ∈ Finset.range M, slice01 M ε S₁ (j : ZMod (2 * M))
            (su3SiteTimeReflectLinks (2 * M) links)) =
        ∏ j ∈ Finset.range (2 * M), slice01 M ε S₁ (j : ZMod (2 * M)) links
      have hFref :
          (∏ j ∈ Finset.range M, slice01 M ε S₁ (j : ZMod (2 * M))
              (su3SiteTimeReflectLinks (2 * M) links)) =
            ∏ j ∈ Finset.Ico M (2 * M), slice01 M ε S₁ (j : ZMod (2 * M)) links := by
        have htr : ∀ j ∈ Finset.range M,
            slice01 M ε S₁ (j : ZMod (2 * M)) (su3SiteTimeReflectLinks (2 * M) links) =
              slice01 M ε S₁ (((2 * M - 1 - j : ℕ) : ZMod (2 * M))) links := by
          intro j hj
          have hj_lt : j < M := Finset.mem_range.mp hj
          rw [slice01_timeReflect]
          refine congrArg (fun z => slice01 M ε S₁ z links) ?_
          have hadd := zmod_natCast_add_eq (2 * M) (2 * M - 1 - j) (j + 1) (2 * M) (by omega)
          rw [ZMod.natCast_self] at hadd
          push_cast at hadd
          linear_combination -hadd
        rw [Finset.prod_congr rfl htr]
        exact prod_nat_bij (Finset.range M) (Finset.Ico M (2 * M)) _ _ (fun j => 2 * M - 1 - j)
          (fun j hj => Finset.mem_Ico.mpr
            ⟨by dsimp only; have := Finset.mem_range.mp hj; omega,
             by dsimp only; have := Finset.mem_range.mp hj; omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h => by
            dsimp only at h
            have h1 := Finset.mem_range.mp hj₁
            have h2 := Finset.mem_range.mp hj₂
            omega)
          (fun k hk => ⟨2 * M - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
            by dsimp only; have := Finset.mem_Ico.mp hk; omega⟩)
          (fun _ _ => rfl)
      rw [hFref]
      have hdisj : Disjoint (Finset.range M) (Finset.Ico M (2 * M)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_range] at h1
        rw [Finset.mem_Ico] at h2
        omega
      rw [← Finset.prod_union hdisj, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le M) (by omega)]
    have hG_norm :
        (∫ links, G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = c (2 * m - 2 * M) := by
      let aShift : ZMod (2 * M) := (m : ZMod (2 * M))
      let eTrans := su3CBCoordPermEquiv (2 * M)
        (su3CBSiteTranslateEquiv (2 * M) (slice01_axis0ShiftSite M aShift))
      have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ eTrans
        (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
        (su3CB_action_siteTranslate_invariant (2 * M) _ β)
        (fun links => G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links))
      rw [← hinv]
      dsimp only [c]
      refine integral_congr_ae (ae_of_all _ fun links => ?_)
      dsimp only [G, mkPosObs, su3PlaqCostProdPosObs, su3PlaqCostProd]
      rw [Finset.prod_product, Finset.prod_product]
      change (∏ j ∈ Finset.Ico (2 * M - m) M, slice01 M ε S₁ (j : ZMod (2 * M)) (eTrans links)) *
          (∏ j ∈ Finset.Ico (2 * M - m) M, slice01 M ε S₁ (j : ZMod (2 * M))
            (su3SiteTimeReflectLinks (2 * M) (eTrans links))) =
        ∏ j ∈ Finset.range (2 * m - 2 * M), slice01 M ε S₁ (j : ZMod (2 * M)) links
      have hGleft :
          (∏ j ∈ Finset.Ico (2 * M - m) M, slice01 M ε S₁ (j : ZMod (2 * M)) (eTrans links)) =
            ∏ j ∈ Finset.range (m - M), slice01 M ε S₁ (j : ZMod (2 * M)) links := by
        have heq : ∀ j ∈ Finset.Ico (2 * M - m) M,
            slice01 M ε S₁ (j : ZMod (2 * M)) (eTrans links) =
              slice01 M ε S₁ ((j + m - 2 * M : ℕ) : ZMod (2 * M)) links := by
          intro j hj
          have hj' := Finset.mem_Ico.mp hj
          dsimp [eTrans]
          rw [slice01_translate0]
          refine congrArg (fun z => slice01 M ε S₁ z links) ?_
          have hadd := zmod_natCast_add_eq (2 * M) (j + m - 2 * M) (2 * M) (j + m) (by omega)
          rw [ZMod.natCast_self, add_zero] at hadd
          push_cast at hadd
          exact hadd.symm
        rw [Finset.prod_congr rfl heq]
        exact prod_nat_bij (Finset.Ico (2 * M - m) M) (Finset.range (m - M)) _ _
          (fun j => j + m - 2 * M)
          (fun j hj => Finset.mem_range.mpr
            (by dsimp only; have := Finset.mem_Ico.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h => by
            dsimp only at h
            have h1 := Finset.mem_Ico.mp hj₁
            have h2 := Finset.mem_Ico.mp hj₂
            omega)
          (fun k hk => ⟨k + 2 * M - m, Finset.mem_Ico.mpr
            ⟨by have := Finset.mem_range.mp hk; omega,
             by have := Finset.mem_range.mp hk; omega⟩,
            by dsimp only; have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ => rfl)
      have hGright :
          (∏ j ∈ Finset.Ico (2 * M - m) M, slice01 M ε S₁ (j : ZMod (2 * M))
              (su3SiteTimeReflectLinks (2 * M) (eTrans links))) =
            ∏ j ∈ Finset.Ico (m - M) (2 * m - 2 * M),
              slice01 M ε S₁ (j : ZMod (2 * M)) links := by
        have htr : ∀ j ∈ Finset.Ico (2 * M - m) M,
            slice01 M ε S₁ (j : ZMod (2 * M)) (su3SiteTimeReflectLinks (2 * M) (eTrans links)) =
              slice01 M ε S₁ (((m - 1 - j : ℕ) : ZMod (2 * M))) links := by
          intro j hj
          have hj' := Finset.mem_Ico.mp hj
          dsimp [eTrans]
          rw [slice01_timeReflect, slice01_translate0]
          refine congrArg (fun z => slice01 M ε S₁ z links) ?_
          have hadd := zmod_natCast_add_eq (2 * M) (m - 1 - j) (j + 1) m (by omega)
          push_cast at hadd
          linear_combination -hadd
        rw [Finset.prod_congr rfl htr]
        exact prod_nat_bij (Finset.Ico (2 * M - m) M) (Finset.Ico (m - M) (2 * m - 2 * M)) _ _
          (fun j => m - 1 - j)
          (fun j hj => Finset.mem_Ico.mpr
            ⟨by dsimp only; have := Finset.mem_Ico.mp hj; omega,
             by dsimp only; have := Finset.mem_Ico.mp hj; omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h => by
            dsimp only at h
            have h1 := Finset.mem_Ico.mp hj₁
            have h2 := Finset.mem_Ico.mp hj₂
            omega)
          (fun k hk => ⟨m - 1 - k, Finset.mem_Ico.mpr
            ⟨by have := Finset.mem_Ico.mp hk; omega,
             by have := Finset.mem_Ico.mp hk; omega⟩,
            by dsimp only; have := Finset.mem_Ico.mp hk; omega⟩)
          (fun _ _ => rfl)
      rw [hGleft, hGright]
      have hdisj : Disjoint (Finset.range (m - M)) (Finset.Ico (m - M) (2 * m - 2 * M)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_range] at h1
        rw [Finset.mem_Ico] at h2
        omega
      rw [← Finset.prod_union hdisj, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (m - M)) (by omega)]
    rw [hLHS, hF_norm, hG_norm] at hcs
    exact hcs
  have hcb := abs_chessboard_full_circle M hM c hc0 hc_nonneg hc_lower hc_upper
  have hrange1 : c 1 = ∫ links, slice01 M ε S₁ 0 links ∂su3CBWilsonProb (2 * M) β hβ := by
    dsimp [c]
    simp
  have hrange2M : c (2 * M) = ∫ links, (∏ k : ZMod (2 * M), slice01 M ε S₁ k links)
      ∂su3CBWilsonProb (2 * M) β hβ := by
    dsimp [c]
    congr 1
    funext links
    refine (Finset.prod_bij (fun j _ => (j : ZMod (2 * M)))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv)
      (fun k _ => ⟨k.val, Finset.mem_range.mpr (ZMod.val_lt k), ZMod.natCast_zmod_val k⟩)
      (fun _ _ => rfl))
  rw [← hrange1, ← hrange2M]
  exact hcb

private noncomputable def sliceSpatial
    (M : ℕ) [NeZero M] (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (S_perp : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  ∏ q ∈ S_perp, su3PlaqCostEvent (2 * M) ε
    (fun α => if α = 0 then k else if α = 1 then q.1 else if α = 2 then q.2.1 else q.2.2)
    μ₀ ν₀ links

private theorem sliceSpatial_bounds (M : ℕ) [NeZero M] (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (S_perp : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    0 ≤ sliceSpatial M ε μ₀ ν₀ S_perp k links ∧
      sliceSpatial M ε μ₀ ν₀ S_perp k links ≤ 1 := by
  unfold sliceSpatial
  exact ⟨Finset.prod_nonneg fun q _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1,
    Finset.prod_le_one (fun q _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1)
      (fun q _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).2)⟩

private theorem sliceSpatial_idem (M : ℕ) [NeZero M] (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (S_perp : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    sliceSpatial M ε μ₀ ν₀ S_perp k links * sliceSpatial M ε μ₀ ν₀ S_perp k links =
      sliceSpatial M ε μ₀ ν₀ S_perp k links := by
  unfold sliceSpatial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => su3PlaqCostEvent_idem _ _ _ _ _ _

private theorem sliceSpatial_timeReflect
    (M : ℕ) [NeZero M] (ε : ℝ) {μ₀ ν₀ : Fin 4} (hμ₀ : μ₀ ≠ 0) (hν₀ : ν₀ ≠ 0)
    (S_perp : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    sliceSpatial M ε μ₀ ν₀ S_perp k (su3SiteTimeReflectLinks (2 * M) links) =
      sliceSpatial M ε μ₀ ν₀ S_perp (-k) links := by
  unfold sliceSpatial
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [su3PlaqCostEvent]
  have htr := su3_plaquette_cost_timeReflect_spatial (2 * M) links
    (fun α => if α = 0 then k else if α = 1 then q.1 else if α = 2 then q.2.1 else q.2.2)
    hμ₀ hν₀
  have href :
      su3SiteTimeReflectSite (2 * M)
          (fun α : Fin 4 =>
            if α = 0 then k else if α = 1 then q.1 else if α = 2 then q.2.1 else q.2.2) =
        (fun α : Fin 4 =>
          if α = 0 then -k else if α = 1 then q.1 else if α = 2 then q.2.1 else q.2.2) := by
    ext α
    fin_cases α <;> simp [su3SiteTimeReflectSite]
  rw [htr, href]

private theorem sliceSpatial_translate0
    (M : ℕ) [NeZero M] (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (S_perp : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (a k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    sliceSpatial M ε μ₀ ν₀ S_perp k
        (su3CBCoordPermEquiv (2 * M)
          (su3CBSiteTranslateEquiv (2 * M) (slice01_axis0ShiftSite M a)) links) =
      sliceSpatial M ε μ₀ ν₀ S_perp (k + a) links := by
  unfold sliceSpatial
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [su3PlaqCostEvent_siteTranslate]
  have hsite :
      (fun α : Fin 4 =>
          if α = 0 then k else if α = 1 then q.1 else if α = 2 then q.2.1 else q.2.2) +
          slice01_axis0ShiftSite M a =
        (fun α : Fin 4 =>
          if α = 0 then k + a else if α = 1 then q.1 else if α = 2 then q.2.1 else q.2.2) := by
    ext α
    fin_cases α <;> simp [slice01_axis0ShiftSite]
  rw [hsite]

private theorem su3_replicate_along_axis0_even_spatial
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    {μ₀ ν₀ : Fin 4} (hμ₀ : μ₀ ≠ 0) (hν₀ : ν₀ ≠ 0) (hμν : μ₀ < ν₀)
    (S_perp : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))) :
    (∫ links, sliceSpatial M ε μ₀ ν₀ S_perp 0 links ∂su3CBWilsonProb (2 * M) β hβ) ^ (M + 1) ≤
      ∫ links, (∏ k ∈ Finset.range M,
        sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k : ℕ) : ZMod (2 * M)) links)
        ∂su3CBWilsonProb (2 * M) β hβ := by
  have hM : 0 < M := NeZero.pos M
  let evenNatProd : Finset ℕ → FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ := fun J links =>
    ∏ k ∈ J, sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k : ℕ) : ZMod (2 * M)) links
  let c : ℕ → ℝ := fun m =>
    ∫ links, evenNatProd (Finset.range m) links ∂su3CBWilsonProb (2 * M) β hβ
  have hc0 : c 0 = 1 := by
    dsimp [c, evenNatProd]
    letI : IsProbabilityMeasure (su3CBWilsonProb (2 * M) β hβ) := by
      dsimp [su3CBWilsonProb]; infer_instance
    simp [MeasureTheory.integral_const, probReal_univ]
  have hc_nonneg : ∀ m, m ≤ M → 0 ≤ c m := fun m _ => by
    dsimp [c, evenNatProd]
    exact MeasureTheory.integral_nonneg fun links =>
      Finset.prod_nonneg fun k _ => (sliceSpatial_bounds M ε μ₀ ν₀ S_perp _ links).1
  let mkSpatialObs : ∀ (J : Finset ℕ), (∀ k ∈ J, (k : ZMod (2 * M)).val ≤ M) →
      SU3PosHalfObservable M := fun J hJ =>
    su3PlaqCostProdPosObs M ε (J ×ˢ S_perp)
      (fun p =>
        (fun α => if α = 0 then (p.1 : ZMod (2 * M))
          else if α = 1 then p.2.1 else if α = 2 then p.2.2.1 else p.2.2.2,
         μ₀, ν₀))
      (fun p hp => by
        have hk : ((p.1 : ZMod (2 * M)).val) ≤ M := hJ p.1 (Finset.mem_product.mp hp).1
        dsimp only
        refine ⟨hμν, ?_⟩
        by_cases hk0 : (p.1 : ZMod (2 * M)).val = 0
        · refine Or.inr ⟨hμ₀, Or.inl ?_⟩
          dsimp only
          simp only [↓reduceIte]
          exact ZMod.val_injective (2 * M) (by simpa [ZMod.val_zero] using hk0)
        · by_cases hkM : (p.1 : ZMod (2 * M)).val = M
          · refine Or.inr ⟨hμ₀, Or.inr ?_⟩
            have hM2 : M < 2 * M := by omega
            dsimp only
            simp only [↓reduceIte]
            exact ZMod.val_injective (2 * M) (by simpa [ZMod.val_natCast_of_lt hM2] using hkM)
          · refine Or.inl (Or.inr ⟨hμ₀, ?_, ?_⟩)
            · dsimp only; simp only [↓reduceIte]; omega
            · dsimp only; simp only [↓reduceIte]; omega)
  have hc_lower : ∀ m, 2 * m ≤ M → c m ^ 2 ≤ c (2 * m) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [hc0]; norm_num
    · let J : Finset ℕ := (Finset.range m).image (fun k => 2 * k + 1)
      let F : SU3PosHalfObservable M := mkSpatialObs J (fun n hn => by
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hlt2M : 2 * k + 1 < 2 * M := by omega
        rw [ZMod.val_natCast_of_lt hlt2M]
        omega)
      let G : SU3PosHalfObservable M :=
        { toFun := fun _ => 1
          measurable := measurable_const
          bounded := ⟨1, fun _ => by norm_num⟩
          supported := fun _ _ _ => rfl }
      have hcs := su3CB_pos_half_observable_cauchy_schwarz M β hβ F G
      have hFeval : ∀ links, F.toFun links =
          ∏ k ∈ Finset.range m, sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k + 1 : ℕ) : ZMod (2 * M)) links := by
        intro links
        dsimp only [F, mkSpatialObs, su3PlaqCostProdPosObs, su3PlaqCostProd]
        rw [Finset.prod_product]
        change (∏ k ∈ J, sliceSpatial M ε μ₀ ν₀ S_perp (k : ZMod (2 * M)) links) = _
        exact Finset.prod_image fun k₁ _ k₂ _ h => by omega
      have hLHS :
          (∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
            ∂su3CBWilsonProb (2 * M) β hβ) = c m := by
        let eTrans := su3CBCoordPermEquiv (2 * M)
          (su3CBSiteTranslateEquiv (2 * M) (slice01_axis0ShiftSite M (1 : ZMod (2 * M))))
        have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ eTrans
          (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
          (su3CB_action_siteTranslate_invariant (2 * M) _ β)
          (fun links => evenNatProd (Finset.range m) links)
        dsimp only [c]
        rw [← hinv]
        dsimp only [evenNatProd]
        refine integral_congr_ae (ae_of_all _ fun links => ?_)
        dsimp only [G]
        rw [mul_one, hFeval]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp [eTrans]
        rw [sliceSpatial_translate0]
        refine congrArg (fun z => sliceSpatial M ε μ₀ ν₀ S_perp z links) ?_
        push_cast
        ring
      have hG_norm :
          (∫ links, G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
            ∂su3CBWilsonProb (2 * M) β hβ) = 1 := by
        dsimp [G]
        letI : IsProbabilityMeasure (su3CBWilsonProb (2 * M) β hβ) := by
          dsimp [su3CBWilsonProb]; infer_instance
        simp [MeasureTheory.integral_const, probReal_univ]
      have hF_norm :
          (∫ links, F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
            ∂su3CBWilsonProb (2 * M) β hβ) = c (2 * m) := by
        let aShift : ZMod (2 * M) := ((2 * m - 1 : ℕ) : ZMod (2 * M))
        let eTrans := su3CBCoordPermEquiv (2 * M)
          (su3CBSiteTranslateEquiv (2 * M) (slice01_axis0ShiftSite M aShift))
        have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ eTrans
          (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
          (su3CB_action_siteTranslate_invariant (2 * M) _ β)
          (fun links => F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links))
        rw [← hinv]
        dsimp only [c, evenNatProd]
        refine integral_congr_ae (ae_of_all _ fun links => ?_)
        dsimp only
        rw [hFeval, hFeval]
        have hleft :
            (∏ k ∈ Finset.range m,
                sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k + 1 : ℕ) : ZMod (2 * M)) (eTrans links)) =
              ∏ j ∈ Finset.Ico m (2 * m),
                sliceSpatial M ε μ₀ ν₀ S_perp ((2 * j : ℕ) : ZMod (2 * M)) links := by
          have heq : ∀ k ∈ Finset.range m,
              sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k + 1 : ℕ) : ZMod (2 * M)) (eTrans links) =
                sliceSpatial M ε μ₀ ν₀ S_perp ((2 * (k + m) : ℕ) : ZMod (2 * M)) links := by
            intro k _
            dsimp [eTrans]
            rw [sliceSpatial_translate0]
            refine congrArg (fun z => sliceSpatial M ε μ₀ ν₀ S_perp z links) ?_
            exact zmod_natCast_add_eq (2 * M) (2 * k + 1) (2 * m - 1) (2 * (k + m)) (by omega)
          rw [Finset.prod_congr rfl heq]
          exact prod_nat_bij (Finset.range m) (Finset.Ico m (2 * m)) _ _ (fun k => k + m)
            (fun k hk => Finset.mem_Ico.mpr
              ⟨by dsimp only; omega, by dsimp only; have := Finset.mem_range.mp hk; omega⟩)
            (fun k₁ _ k₂ _ h => by dsimp only at h; omega)
            (fun j hj => ⟨j - m, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
              by dsimp only; have := Finset.mem_Ico.mp hj; omega⟩)
            (fun _ _ => rfl)
        have hright :
            (∏ k ∈ Finset.range m,
                sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k + 1 : ℕ) : ZMod (2 * M))
                  (su3SiteTimeReflectLinks (2 * M) (eTrans links))) =
              ∏ j ∈ Finset.range m,
                sliceSpatial M ε μ₀ ν₀ S_perp ((2 * j : ℕ) : ZMod (2 * M)) links := by
          have htr : ∀ k ∈ Finset.range m,
              sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k + 1 : ℕ) : ZMod (2 * M))
                  (su3SiteTimeReflectLinks (2 * M) (eTrans links)) =
                sliceSpatial M ε μ₀ ν₀ S_perp ((2 * (m - 1 - k) : ℕ) : ZMod (2 * M)) links := by
            intro k hk
            have hk_lt : k < m := Finset.mem_range.mp hk
            dsimp [eTrans]
            rw [sliceSpatial_timeReflect M ε hμ₀ hν₀, sliceSpatial_translate0]
            refine congrArg (fun z => sliceSpatial M ε μ₀ ν₀ S_perp z links) ?_
            have hadd := zmod_natCast_add_eq (2 * M) (2 * (m - 1 - k)) (2 * k + 1) (2 * m - 1) (by omega)
            linear_combination -hadd
          rw [Finset.prod_congr rfl htr]
          exact prod_nat_bij (Finset.range m) (Finset.range m) _ _ (fun k => m - 1 - k)
            (fun k hk => Finset.mem_range.mpr
              (by dsimp only; have := Finset.mem_range.mp hk; omega))
            (fun k₁ hk₁ k₂ hk₂ h => by
              dsimp only at h
              have h1 := Finset.mem_range.mp hk₁
              have h2 := Finset.mem_range.mp hk₂
              omega)
            (fun j hj => ⟨m - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by dsimp only; have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ => rfl)
        rw [hleft, hright, mul_comm]
        have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          rw [Finset.mem_range] at h1
          rw [Finset.mem_Ico] at h2
          omega
        rw [← Finset.prod_union hdisj, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (by omega)]
      rw [hLHS, hF_norm, hG_norm, mul_one] at hcs
      exact hcs
  have hc_upper : ∀ m, M < 2 * m → m ≤ M → c m ^ 2 ≤ c M * c (2 * m - M - 1) := by
    intro m hgt hm
    let J_F : Finset ℕ := (Finset.range (M / 2 + 1)).image (fun k => 2 * k)
    let F : SU3PosHalfObservable M := mkSpatialObs J_F (fun n hn => by
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      have hk_lt : k < M / 2 + 1 := Finset.mem_range.mp hk
      have hleM : 2 * k ≤ M := by omega
      have hlt2M : 2 * k < 2 * M := by omega
      rw [ZMod.val_natCast_of_lt hlt2M]
      exact hleM)
    let J_G : Finset ℕ := (Finset.Ico ((M + 1) / 2) m).image (fun k => 2 * M - 2 * k)
    let G : SU3PosHalfObservable M := mkSpatialObs J_G (fun n hn => by
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      have hk' := Finset.mem_Ico.mp hk
      have hleM : 2 * M - 2 * k ≤ M := by omega
      have hlt2M : 2 * M - 2 * k < 2 * M := by omega
      rw [ZMod.val_natCast_of_lt hlt2M]
      exact hleM)
    have hcs := su3CB_pos_half_observable_cauchy_schwarz M β hβ F G
    have hFeval : ∀ links, F.toFun links =
        evenNatProd (Finset.range (M / 2 + 1)) links := by
      intro links
      dsimp only [F, mkSpatialObs, su3PlaqCostProdPosObs, su3PlaqCostProd, evenNatProd]
      rw [Finset.prod_product]
      change (∏ k ∈ J_F, sliceSpatial M ε μ₀ ν₀ S_perp (k : ZMod (2 * M)) links) = _
      exact Finset.prod_image fun k₁ _ k₂ _ h => by omega
    have hG_eval : ∀ links, G.toFun links =
        ∏ k ∈ Finset.Ico ((M + 1) / 2) m,
          sliceSpatial M ε μ₀ ν₀ S_perp ((2 * (M - k) : ℕ) : ZMod (2 * M)) links := by
      intro links
      dsimp only [G, mkSpatialObs, su3PlaqCostProdPosObs, su3PlaqCostProd]
      rw [Finset.prod_product]
      change (∏ k ∈ J_G, sliceSpatial M ε μ₀ ν₀ S_perp (k : ZMod (2 * M)) links) = _
      rw [Finset.prod_image (fun k₁ hk₁ k₂ hk₂ h => by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
        omega)]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      rw [show 2 * M - 2 * k = 2 * (M - k) by omega]
    have hG_ref_eval : ∀ links, G.toFun (su3SiteTimeReflectLinks (2 * M) links) =
        evenNatProd (Finset.Ico ((M + 1) / 2) m) links := by
      intro links
      rw [hG_eval]
      dsimp [evenNatProd]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      rw [sliceSpatial_timeReflect M ε hμ₀ hν₀]
      refine congrArg (fun z => sliceSpatial M ε μ₀ ν₀ S_perp z links) ?_
      have hadd := zmod_natCast_add_eq (2 * M) (2 * (M - k)) (2 * k) (2 * M) (by omega)
      rw [ZMod.natCast_self] at hadd
      exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using hadd)
    have hLHS :
        (∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = c m := by
      dsimp [c]
      refine integral_congr_ae (ae_of_all _ fun links => ?_)
      dsimp only
      rw [hFeval, hG_ref_eval]
      dsimp [evenNatProd]
      rw [prod_mul_prod_eq_union_of_idem _ _ _
        (fun k => sliceSpatial_idem M ε μ₀ ν₀ S_perp _ links)]
      have hU : Finset.range (M / 2 + 1) ∪ Finset.Ico ((M + 1) / 2) m = Finset.range m := by
        ext k
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hU]
    have hF_norm :
        (∫ links, F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = c M := by
      dsimp [c]
      refine integral_congr_ae (ae_of_all _ fun links => ?_)
      dsimp only
      rw [hFeval, hFeval]
      dsimp [evenNatProd]
      have hFref :
          (∏ k ∈ Finset.range (M / 2 + 1),
              sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k : ℕ) : ZMod (2 * M))
                (su3SiteTimeReflectLinks (2 * M) links)) =
            (sliceSpatial M ε μ₀ ν₀ S_perp 0 links) *
              ∏ k ∈ Finset.Ico (M - M / 2) M,
                sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k : ℕ) : ZMod (2 * M)) links := by
        have hrange_split : Finset.range (M / 2 + 1) = insert 0 (Finset.Ico 1 (M / 2 + 1)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hrange_split, Finset.prod_insert (by simp)]
        have h0 : sliceSpatial M ε μ₀ ν₀ S_perp ((2 * 0 : ℕ) : ZMod (2 * M))
            (su3SiteTimeReflectLinks (2 * M) links) =
            sliceSpatial M ε μ₀ ν₀ S_perp 0 links := by
          rw [Nat.mul_zero, Nat.cast_zero, sliceSpatial_timeReflect M ε hμ₀ hν₀, neg_zero]
        rw [h0]
        refine congrArg (sliceSpatial M ε μ₀ ν₀ S_perp 0 links * ·) ?_
        have htr : ∀ k ∈ Finset.Ico 1 (M / 2 + 1),
            sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k : ℕ) : ZMod (2 * M))
                (su3SiteTimeReflectLinks (2 * M) links) =
              sliceSpatial M ε μ₀ ν₀ S_perp ((2 * (M - k) : ℕ) : ZMod (2 * M)) links := by
          intro k hk
          have hk' := Finset.mem_Ico.mp hk
          rw [sliceSpatial_timeReflect M ε hμ₀ hν₀]
          refine congrArg (fun z => sliceSpatial M ε μ₀ ν₀ S_perp z links) ?_
          have hadd := zmod_natCast_add_eq (2 * M) (2 * k) (2 * (M - k)) (2 * M) (by omega)
          rw [ZMod.natCast_self] at hadd
          exact neg_eq_iff_add_eq_zero.mpr hadd
        rw [Finset.prod_congr rfl htr]
        exact prod_nat_bij (Finset.Ico 1 (M / 2 + 1)) (Finset.Ico (M - M / 2) M) _ _ (fun k => M - k)
          (fun k hk => Finset.mem_Ico.mpr
            ⟨by dsimp only; have := Finset.mem_Ico.mp hk; omega,
             by dsimp only; have := Finset.mem_Ico.mp hk; omega⟩)
          (fun k₁ hk₁ k₂ hk₂ h => by
            dsimp only at h
            have h1 := Finset.mem_Ico.mp hk₁
            have h2 := Finset.mem_Ico.mp hk₂
            omega)
          (fun j hj => ⟨M - j, Finset.mem_Ico.mpr
            ⟨by have := Finset.mem_Ico.mp hj; omega,
             by have := Finset.mem_Ico.mp hj; omega⟩,
            by dsimp only; have := Finset.mem_Ico.mp hj; omega⟩)
          (fun _ _ => rfl)
      rw [hFref]
      have h0_mem : sliceSpatial M ε μ₀ ν₀ S_perp 0 links =
          ∏ k ∈ ({0} : Finset ℕ),
            sliceSpatial M ε μ₀ ν₀ S_perp ((2 * k : ℕ) : ZMod (2 * M)) links := by
        simp
      rw [← mul_assoc, h0_mem]
      rw [prod_mul_prod_eq_union_of_idem _ _ _
        (fun k => sliceSpatial_idem M ε μ₀ ν₀ S_perp _ links)]
      rw [prod_mul_prod_eq_union_of_idem _ _ _
        (fun k => sliceSpatial_idem M ε μ₀ ν₀ S_perp _ links)]
      have hU : (Finset.range (M / 2 + 1) ∪ {0}) ∪ Finset.Ico (M - M / 2) M = Finset.range M := by
        ext k
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
        omega
      rw [hU]
    have hG_norm :
        (∫ links, G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
          ∂su3CBWilsonProb (2 * M) β hβ) = c (2 * m - M - 1) := by
      let aShift : ZMod (2 * M) := -((2 * (M - m + 1) : ℕ) : ZMod (2 * M))
      let eTrans := su3CBCoordPermEquiv (2 * M)
        (su3CBSiteTranslateEquiv (2 * M) (slice01_axis0ShiftSite M aShift))
      have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ eTrans
        (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
        (su3CB_action_siteTranslate_invariant (2 * M) _ β)
        (fun links => G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links))
      rw [← hinv]
      dsimp [c]
      refine integral_congr_ae (ae_of_all _ fun links => ?_)
      dsimp only
      rw [hG_eval, hG_ref_eval]
      dsimp [evenNatProd]
      have hGleft_map :
          (∏ k ∈ Finset.Ico ((M + 1) / 2) m,
              sliceSpatial M ε μ₀ ν₀ S_perp ((2 * (M - k) : ℕ) : ZMod (2 * M)) (eTrans links)) =
            ∏ j ∈ Finset.Ico (M - m + 1) (M - (M + 1) / 2 + 1),
              sliceSpatial M ε μ₀ ν₀ S_perp ((2 * j : ℕ) : ZMod (2 * M)) (eTrans links) := by
        exact prod_nat_bij (Finset.Ico ((M + 1) / 2) m)
          (Finset.Ico (M - m + 1) (M - (M + 1) / 2 + 1)) _ _ (fun k => M - k)
          (fun k hk => Finset.mem_Ico.mpr
            ⟨by dsimp only; have := Finset.mem_Ico.mp hk; omega,
             by dsimp only; have := Finset.mem_Ico.mp hk; omega⟩)
          (fun k₁ hk₁ k₂ hk₂ h => by
            dsimp only at h
            have h1 := Finset.mem_Ico.mp hk₁
            have h2 := Finset.mem_Ico.mp hk₂
            omega)
          (fun j hj => ⟨M - j, Finset.mem_Ico.mpr
            ⟨by have := Finset.mem_Ico.mp hj; omega,
             by have := Finset.mem_Ico.mp hj; omega⟩,
            by dsimp only; have := Finset.mem_Ico.mp hj; omega⟩)
          (fun _ _ => rfl)
      rw [hGleft_map, prod_mul_prod_eq_union_of_idem _ _ _
        (fun j => sliceSpatial_idem M ε μ₀ ν₀ S_perp _ (eTrans links))]
      have hU : Finset.Ico (M - m + 1) (M - (M + 1) / 2 + 1) ∪ Finset.Ico ((M + 1) / 2) m =
          Finset.Ico (M - m + 1) m := by
        ext j
        simp only [Finset.mem_union, Finset.mem_Ico]
        omega
      rw [hU]
      have heq : ∀ j ∈ Finset.Ico (M - m + 1) m,
          sliceSpatial M ε μ₀ ν₀ S_perp ((2 * j : ℕ) : ZMod (2 * M)) (eTrans links) =
            sliceSpatial M ε μ₀ ν₀ S_perp ((2 * (j - (M - m + 1)) : ℕ) : ZMod (2 * M)) links := by
        intro j hj
        have hj' := Finset.mem_Ico.mp hj
        dsimp [eTrans]
        rw [sliceSpatial_translate0]
        refine congrArg (fun z => sliceSpatial M ε μ₀ ν₀ S_perp z links) ?_
        have hadd := zmod_natCast_add_eq (2 * M) (2 * (j - (M - m + 1))) (2 * (M - m + 1)) (2 * j)
          (by omega)
        dsimp [aShift]
        linear_combination -hadd
      rw [Finset.prod_congr rfl heq]
      exact prod_nat_bij (Finset.Ico (M - m + 1) m) (Finset.range (2 * m - M - 1)) _ _
        (fun j => j - (M - m + 1))
        (fun j hj => Finset.mem_range.mpr
          (by dsimp only; have := Finset.mem_Ico.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          dsimp only at h
          have h1 := Finset.mem_Ico.mp hj₁
          have h2 := Finset.mem_Ico.mp hj₂
          omega)
        (fun r hr => ⟨r + (M - m + 1), Finset.mem_Ico.mpr
          ⟨by have := Finset.mem_range.mp hr; omega,
           by have := Finset.mem_range.mp hr; omega⟩,
          by dsimp only; have := Finset.mem_range.mp hr; omega⟩)
        (fun _ _ => rfl)
    rw [hLHS, hF_norm, hG_norm] at hcs
    exact hcs
  have hcb := abs_chessboard_even_sublattice M hM c hc0 hc_nonneg hc_lower hc_upper
  have hrange1 : c 1 = ∫ links, sliceSpatial M ε μ₀ ν₀ S_perp 0 links ∂su3CBWilsonProb (2 * M) β hβ := by
    dsimp [c, evenNatProd]
    simp
  rw [← hrange1]
  exact hcb

end FourAxisReplication

section MainExponentialSuppression

private theorem su3CB_exists_perm_pair
    {μ₁ ν₁ μ₂ ν₂ : Fin 4} (h₁ : μ₁ ≠ ν₁) (h₂ : μ₂ ≠ ν₂) :
    ∃ π : Equiv.Perm (Fin 4), π μ₁ = μ₂ ∧ π ν₁ = ν₂ := by
  let π₁ : Equiv.Perm (Fin 4) := Equiv.swap μ₁ μ₂
  let ν₁' : Fin 4 := π₁ ν₁
  have hν₁' : ν₁' ≠ μ₂ := by
    intro h
    apply h₁
    apply π₁.injective
    simpa [ν₁', π₁] using h.symm
  let π : Equiv.Perm (Fin 4) := (Equiv.swap ν₁' ν₂) * π₁
  refine ⟨π, ?_, ?_⟩
  · change Equiv.swap ν₁' ν₂ (π₁ μ₁) = μ₂
    have hμ : π₁ μ₁ = μ₂ := Equiv.swap_apply_left μ₁ μ₂
    rw [hμ, Equiv.swap_apply_of_ne_of_ne hν₁'.symm h₂]
  · change Equiv.swap ν₁' ν₂ (π₁ ν₁) = ν₂
    exact Equiv.swap_apply_left ν₁' ν₂

private theorem su3CB_single_plaquette_prob_eq
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    {p q : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ fourDimensionalPlaquetteSet L)
    (hq : q ∈ fourDimensionalPlaquetteSet L) :
    (∫ links, su3PlaqCostEvent L ε p.1 p.2.1 p.2.2 links ∂su3CBWilsonProb L β hβ) =
      ∫ links, su3PlaqCostEvent L ε q.1 q.2.1 q.2.2 links ∂su3CBWilsonProb L β hβ := by
  have hp_ne : p.2.1 ≠ p.2.2 := ((Finset.mem_filter.mp hp).2).ne
  have hq_ne : q.2.1 ≠ q.2.2 := ((Finset.mem_filter.mp hq).2).ne
  obtain ⟨π, hπ1, hπ2⟩ := su3CB_exists_perm_pair hp_ne hq_ne
  let a : FourDimensionalTorusSite L := q.1 - su3CBAxisSiteMap L π p.1
  have hsite : su3CBAxisSiteMap L π p.1 + a = q.1 := by dsimp [a]; abel
  have h_axis :=
    su3CB_wilson_expectation_invariant L β hβ
      (su3CBCoordPermEquiv L (su3CBAxisCoordEquiv L π))
      (su3CB_haar_coordPerm_measurePreserving L (su3CBAxisCoordEquiv L π))
      (su3CB_action_axisPerm_invariant L π β)
      (fun links => su3PlaqCostEvent L ε p.1 p.2.1 p.2.2 links)
  have h_shift :=
    su3CB_wilson_expectation_invariant L β hβ
      (su3CBCoordPermEquiv L (su3CBSiteTranslateEquiv L a))
      (su3CB_haar_coordPerm_measurePreserving L (su3CBSiteTranslateEquiv L a))
      (su3CB_action_siteTranslate_invariant L a β)
      (fun links => su3PlaqCostEvent L ε (su3CBAxisSiteMap L π p.1) q.2.1 q.2.2 links)
  have hstep1 :
      (∫ links, su3PlaqCostEvent L ε p.1 p.2.1 p.2.2 links ∂su3CBWilsonProb L β hβ) =
      ∫ links, su3PlaqCostEvent L ε (su3CBAxisSiteMap L π p.1) q.2.1 q.2.2 links
        ∂su3CBWilsonProb L β hβ := by
    rw [← h_axis]
    congr 1
    funext links
    rw [su3PlaqCostEvent_axisPerm, hπ1, hπ2]
  have hstep2 :
      (∫ links, su3PlaqCostEvent L ε (su3CBAxisSiteMap L π p.1) q.2.1 q.2.2 links
        ∂su3CBWilsonProb L β hβ) =
      ∫ links, su3PlaqCostEvent L ε q.1 q.2.1 q.2.2 links ∂su3CBWilsonProb L β hβ := by
    rw [← h_shift]
    congr 1
    funext links
    rw [su3PlaqCostEvent_siteTranslate, hsite]
  exact hstep1.trans hstep2

/-- Explicit `M`-independent polynomial entropy factor multiplying `Real.exp (-(β * ε / 4))`
in the even-torus Osterwalder–Seiler chessboard bound. -/
noncomputable def su3WeakCouplingEntropyCoeff (β : ℝ) : ℝ :=
  (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 * β) ^ 64

private noncomputable def su3CB_E_final
    (M : ℕ) [NeZero M] (ε : ℝ)
    (j₀ j₁ : ZMod (2 * M)) (k₂ k₃ : ℕ)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  su3PlaqCostEvent (2 * M) ε
    (fun α => if α = 0 then j₀ else if α = 1 then j₁
      else if α = 2 then ((2 * k₂ : ℕ) : ZMod (2 * M))
      else ((2 * k₃ : ℕ) : ZMod (2 * M))) 0 1 links

private theorem su3CB_step1
    (M : ℕ) [NeZero M] (β : ℝ) (hβ0 : 0 ≤ β) (ε : ℝ) :
    (∫ links, su3CB_E_final M ε 0 0 0 0 links ∂su3CBWilsonProb (2 * M) β hβ0) ^ (2 * M) ≤
      ∫ links, (∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ 0 0 0 links)
        ∂su3CBWilsonProb (2 * M) β hβ0 := by
  have h0 := su3_replicate_along_axis0_temporal M β hβ0 ε ({0} : Finset (ZMod (2 * M)))
  have hleft :
      (∫ links, slice01 M ε ({0} : Finset (ZMod (2 * M))) 0 links ∂su3CBWilsonProb (2 * M) β hβ0) =
        ∫ links, su3CB_E_final M ε 0 0 0 0 links ∂su3CBWilsonProb (2 * M) β hβ0 := by
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp [slice01, su3CB_E_final]
    simp
  have hright :
      (∫ links, (∏ k : ZMod (2 * M), slice01 M ε ({0} : Finset (ZMod (2 * M))) k links)
          ∂su3CBWilsonProb (2 * M) β hβ0) =
        ∫ links, (∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ 0 0 0 links)
          ∂su3CBWilsonProb (2 * M) β hβ0 := by
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    dsimp [slice01, su3CB_E_final]
    simp
  rwa [hleft, hright] at h0

private theorem su3CB_step2
    (M : ℕ) [NeZero M] (β : ℝ) (hβ0 : 0 ≤ β) (ε : ℝ) :
    (∫ links, (∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ 0 0 0 links)
        ∂su3CBWilsonProb (2 * M) β hβ0) ^ (2 * M) ≤
      ∫ links, (∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ j₁ 0 0 links)
        ∂su3CBWilsonProb (2 * M) β hβ0 := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let T := su3CBCoordPermEquiv (2 * M) (su3CBAxisCoordEquiv (2 * M) π)
  have h0 := su3_replicate_along_axis0_temporal M β hβ0 ε (Finset.univ : Finset (ZMod (2 * M)))
  have hslice_eq : ∀ (k : ZMod (2 * M)) links,
      slice01 M ε Finset.univ k (T links) =
        ∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ k 0 0 links := by
    intro k links
    dsimp [slice01, su3CB_E_final]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [su3PlaqCostEvent_axisPerm]
    have hsite :
        su3CBAxisSiteMap (2 * M) π
            (fun α : Fin 4 => if α = 0 then k else if α = 1 then s else 0) =
          (fun α : Fin 4 => if α = 0 then s else if α = 1 then k
            else if α = 2 then ((2 * 0 : ℕ) : ZMod (2 * M))
            else ((2 * 0 : ℕ) : ZMod (2 * M))) := by
      have hp0 : π.symm 0 = 1 := by decide
      have hp1 : π.symm 1 = 0 := by decide
      have hp2 : π.symm 2 = 2 := by decide
      have hp3 : π.symm 3 = 3 := by decide
      ext α
      fin_cases α <;> simp [su3CBAxisSiteMap, hp0, hp1, hp2, hp3]
    have hdir0 : π 0 = 1 := by decide
    have hdir1 : π 1 = 0 := by decide
    rw [hsite, hdir0, hdir1, su3PlaqCostEvent_swap_dir]
  have hT0 :
      (∫ links, slice01 M ε Finset.univ 0 links ∂su3CBWilsonProb (2 * M) β hβ0) =
        ∫ links, (∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ 0 0 0 links)
          ∂su3CBWilsonProb (2 * M) β hβ0 := by
    have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
      (su3CB_action_axisPerm_invariant (2 * M) π β)
      (slice01 M ε Finset.univ 0)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => hslice_eq 0 links)
  have hT1 :
      (∫ links, (∏ k : ZMod (2 * M), slice01 M ε Finset.univ k links)
          ∂su3CBWilsonProb (2 * M) β hβ0) =
        ∫ links, (∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ j₁ 0 0 links)
          ∂su3CBWilsonProb (2 * M) β hβ0 := by
    have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
      (su3CB_action_axisPerm_invariant (2 * M) π β)
      (fun links => ∏ k : ZMod (2 * M), slice01 M ε Finset.univ k links)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    refine Finset.prod_congr rfl fun k _ => hslice_eq k links
  rwa [hT0, hT1] at h0

private theorem su3CB_step3
    (M : ℕ) [NeZero M] (β : ℝ) (hβ0 : 0 ≤ β) (ε : ℝ) :
    (∫ links, (∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ j₁ 0 0 links)
        ∂su3CBWilsonProb (2 * M) β hβ0) ^ (M + 1) ≤
      ∫ links, (∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3CB_E_final M ε j₀ j₁ k₂ 0 links) ∂su3CBWilsonProb (2 * M) β hβ0 := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let T := su3CBCoordPermEquiv (2 * M) (su3CBAxisCoordEquiv (2 * M) π)
  let S_perp₂ : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)) :=
    (Finset.univ : Finset (ZMod (2 * M))) ×ˢ
      ((Finset.univ : Finset (ZMod (2 * M))) ×ˢ ({(0 : ZMod (2 * M))}))
  have h0 := su3_replicate_along_axis0_even_spatial M β hβ0 ε
    (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) < 2)
    S_perp₂
  have hslice_eq : ∀ (k : ZMod (2 * M)) links,
      sliceSpatial M ε 1 2 S_perp₂ k (T links) =
        ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then j₀ else if α = 1 then j₁ else if α = 2 then k else 0)
            0 1 links := by
    intro k links
    dsimp [sliceSpatial, S_perp₂]
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun j₁ _ => ?_
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    rw [Finset.prod_singleton, su3PlaqCostEvent_axisPerm]
    have hsite :
        su3CBAxisSiteMap (2 * M) π
            (fun α : Fin 4 => if α = 0 then k else if α = 1 then j₁
              else if α = 2 then j₀ else 0) =
          (fun α : Fin 4 => if α = 0 then j₀ else if α = 1 then j₁ else if α = 2 then k else 0) := by
      have hp0 : π.symm 0 = 2 := by decide
      have hp1 : π.symm 1 = 1 := by decide
      have hp2 : π.symm 2 = 0 := by decide
      have hp3 : π.symm 3 = 3 := by decide
      ext α
      fin_cases α <;> simp [su3CBAxisSiteMap, hp0, hp1, hp2, hp3]
    have hdir1 : π 1 = 1 := by decide
    have hdir2 : π 2 = 0 := by decide
    rw [hsite, hdir1, hdir2, su3PlaqCostEvent_swap_dir]
  have hT0 :
      (∫ links, sliceSpatial M ε 1 2 S_perp₂ 0 links ∂su3CBWilsonProb (2 * M) β hβ0) =
        ∫ links, (∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ j₁ 0 0 links)
          ∂su3CBWilsonProb (2 * M) β hβ0 := by
    have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
      (su3CB_action_axisPerm_invariant (2 * M) π β)
      (sliceSpatial M ε 1 2 S_perp₂ 0)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    rw [hslice_eq 0 links]
    simp [su3CB_E_final]
  have hT1 :
      (∫ links, (∏ k₂ ∈ Finset.range M,
          sliceSpatial M ε 1 2 S_perp₂ ((2 * k₂ : ℕ) : ZMod (2 * M)) links)
          ∂su3CBWilsonProb (2 * M) β hβ0) =
        ∫ links, (∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
          su3CB_E_final M ε j₀ j₁ k₂ 0 links) ∂su3CBWilsonProb (2 * M) β hβ0 := by
    have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
      (su3CB_action_axisPerm_invariant (2 * M) π β)
      (fun links => ∏ k₂ ∈ Finset.range M,
        sliceSpatial M ε 1 2 S_perp₂ ((2 * k₂ : ℕ) : ZMod (2 * M)) links)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    refine Finset.prod_congr rfl fun k₂ _ => ?_
    rw [hslice_eq _ links]
    simp [su3CB_E_final]
  rwa [hT0, hT1] at h0

private theorem su3CB_step4
    (M : ℕ) [NeZero M] (β : ℝ) (hβ0 : 0 ≤ β) (ε : ℝ) :
    (∫ links, (∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3CB_E_final M ε j₀ j₁ k₂ 0 links) ∂su3CBWilsonProb (2 * M) β hβ0) ^ (M + 1) ≤
      ∫ links, (∏ k₃ ∈ Finset.range M, ∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M),
        ∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ j₁ k₂ k₃ links)
        ∂su3CBWilsonProb (2 * M) β hβ0 := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let T := su3CBCoordPermEquiv (2 * M) (su3CBAxisCoordEquiv (2 * M) π)
  let evenZMod : Finset (ZMod (2 * M)) :=
    (Finset.range M).image (fun k₂ => ((2 * k₂ : ℕ) : ZMod (2 * M)))
  let S_perp₃ : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)) :=
    (Finset.univ : Finset (ZMod (2 * M))) ×ˢ
      (evenZMod ×ˢ (Finset.univ : Finset (ZMod (2 * M))))
  have h0 := su3_replicate_along_axis0_even_spatial M β hβ0 ε
    (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) < 3)
    S_perp₃
  have hslice_eq : ∀ (k : ZMod (2 * M)) links,
      sliceSpatial M ε 1 3 S_perp₃ k (T links) =
        ∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then j₀ else if α = 1 then j₁
              else if α = 2 then ((2 * k₂ : ℕ) : ZMod (2 * M)) else k)
            0 1 links := by
    intro k links
    dsimp [sliceSpatial, S_perp₃]
    rw [Finset.prod_product]
    have hinner1 : ∀ j₁ : ZMod (2 * M),
        (∏ p ∈ evenZMod ×ˢ (Finset.univ : Finset (ZMod (2 * M))),
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then k else if α = 1 then j₁ else if α = 2 then p.1 else p.2)
            1 3 (T links)) =
        ∏ k₂ ∈ Finset.range M, ∏ j₀ : ZMod (2 * M),
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then k else if α = 1 then j₁
              else if α = 2 then ((2 * k₂ : ℕ) : ZMod (2 * M)) else j₀)
            1 3 (T links) := by
      intro j₁
      rw [Finset.prod_product]
      refine Finset.prod_image fun k₁ hk₁ k₂ hk₂ h => ?_
      simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    rw [Finset.prod_congr rfl fun j₁ _ => hinner1 j₁, Finset.prod_comm]
    refine Finset.prod_congr rfl fun k₂ _ => ?_
    refine Finset.prod_congr rfl fun j₁ _ => ?_
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    rw [su3PlaqCostEvent_axisPerm]
    have hsite :
        su3CBAxisSiteMap (2 * M) π
            (fun α : Fin 4 => if α = 0 then k else if α = 1 then j₁
              else if α = 2 then ((2 * k₂ : ℕ) : ZMod (2 * M)) else j₀) =
          (fun α : Fin 4 => if α = 0 then j₀ else if α = 1 then j₁
            else if α = 2 then ((2 * k₂ : ℕ) : ZMod (2 * M)) else k) := by
      have hp0 : π.symm 0 = 3 := by decide
      have hp1 : π.symm 1 = 1 := by decide
      have hp2 : π.symm 2 = 2 := by decide
      have hp3 : π.symm 3 = 0 := by decide
      ext α
      fin_cases α <;> simp [su3CBAxisSiteMap, hp0, hp1, hp2, hp3]
    have hdir1 : π 1 = 1 := by decide
    have hdir3 : π 3 = 0 := by decide
    rw [hsite, hdir1, hdir3, su3PlaqCostEvent_swap_dir]
  have hT0 :
      (∫ links, sliceSpatial M ε 1 3 S_perp₃ 0 links ∂su3CBWilsonProb (2 * M) β hβ0) =
        ∫ links, (∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
          su3CB_E_final M ε j₀ j₁ k₂ 0 links) ∂su3CBWilsonProb (2 * M) β hβ0 := by
    have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
      (su3CB_action_axisPerm_invariant (2 * M) π β)
      (sliceSpatial M ε 1 3 S_perp₃ 0)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    rw [hslice_eq 0 links]
    simp [su3CB_E_final]
  have hT1 :
      (∫ links, (∏ k₃ ∈ Finset.range M,
          sliceSpatial M ε 1 3 S_perp₃ ((2 * k₃ : ℕ) : ZMod (2 * M)) links)
          ∂su3CBWilsonProb (2 * M) β hβ0) =
        ∫ links, (∏ k₃ ∈ Finset.range M, ∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M),
          ∏ j₀ : ZMod (2 * M), su3CB_E_final M ε j₀ j₁ k₂ k₃ links)
          ∂su3CBWilsonProb (2 * M) β hβ0 := by
    have hinv := su3CB_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3CB_haar_coordPerm_measurePreserving (2 * M) _)
      (su3CB_action_axisPerm_invariant (2 * M) π β)
      (fun links => ∏ k₃ ∈ Finset.range M,
        sliceSpatial M ε 1 3 S_perp₃ ((2 * k₃ : ℕ) : ZMod (2 * M)) links)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    refine Finset.prod_congr rfl fun k₃ _ => hslice_eq _ links
  rwa [hT0, hT1] at h0

/-- **Osterwalder–Seiler chessboard exponential high-cost plaquette bound on even tori `L = 2 * M`:**
for every `M ≥ 1`, every `β ≥ 1`, every threshold `ε > 0`, and every plaquette
`p ∈ fourDimensionalPlaquetteSet (2 * M)`,
`P_{2M,β}(su3ClassCost (P_p) ≥ ε) ≤ su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 4))`,
where the 8D `SU(3)` exponential-chart partition bound (`fc9ee9ad7`) is distributed over
`4 * M ^ 4` reflected copies so `M ^ 4` cancels identically. -/
theorem su3_wilson_even_torus_single_plaquette_exponential_suppression
    (M : ℕ) [NeZero M] (β : ℝ) (hβ1 : 1 ≤ β) {ε : ℝ} (hε : 0 < ε)
    {p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4}
    (hp : p ∈ fourDimensionalPlaquetteSet (2 * M)) :
    ((((su3FiniteWilsonProbability (2 * M) β (by linarith) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
        {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal) ≤
      su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 4)) := by
  have hβ0 : 0 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hM : 0 < M := NeZero.pos M
  let μ := su3CBWilsonProb (2 * M) β hβ0
  let p₀ : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4 := (0, 0, 1)
  have hp₀ : p₀ ∈ fourDimensionalPlaquetteSet (2 * M) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : Fin 4) < 1 by decide⟩
  let E_final := su3CB_E_final M ε
  have hprob_eq :
      (μ {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal =
        ∫ links, E_final 0 0 0 0 links ∂μ := by
    let S_p : Set (FourDimensionalGroupLinks SU3Matrix (2 * M)) :=
      {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}
    have hS_meas : MeasurableSet S_p := by
      change MeasurableSet ((fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) =>
        su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) ⁻¹' Set.Ici ε)
      refine measurableSet_Ici.preimage ?_
      refine su3_class_cost_measurable.comp ?_
      unfold fourDimensionalPlaquette
      have heval : ∀ y ρ, Measurable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) =>
          links y ρ) := fun y ρ => (measurable_pi_apply ρ).comp (measurable_pi_apply y)
      exact (((heval p.1 p.2.1).mul (heval (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
        (heval (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul (heval p.1 p.2.2).inv
    have hind : (fun links => su3PlaqCostEvent (2 * M) ε p.1 p.2.1 p.2.2 links) =
        S_p.indicator 1 := by
      funext links
      simp [su3PlaqCostEvent, Set.indicator_apply, S_p]
    have hm_int : (μ S_p).toReal =
        ∫ links, su3PlaqCostEvent (2 * M) ε p.1 p.2.1 p.2.2 links ∂μ := by
      rw [hind, MeasureTheory.integral_indicator_one hS_meas, Measure.real_def]
    rw [hm_int, su3CB_single_plaquette_prob_eq (2 * M) β hβ0 ε hp hp₀]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp [E_final, su3CB_E_final, p₀]
    congr 2
    ext α
    fin_cases α <;> simp
  let I₀ : ℝ := ∫ links, E_final 0 0 0 0 links ∂μ
  let I₁ : ℝ := ∫ links, (∏ j₀ : ZMod (2 * M), E_final j₀ 0 0 0 links) ∂μ
  let I₂ : ℝ := ∫ links, (∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M), E_final j₀ j₁ 0 0 links) ∂μ
  let I₃ : ℝ := ∫ links, (∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
    E_final j₀ j₁ k₂ 0 links) ∂μ
  let I₄ : ℝ := ∫ links, (∏ k₃ ∈ Finset.range M, ∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M),
    ∏ j₀ : ZMod (2 * M), E_final j₀ j₁ k₂ k₃ links) ∂μ
  have hI₀_nonneg : 0 ≤ I₀ := MeasureTheory.integral_nonneg fun links =>
    (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
  have hI₁_nonneg : 0 ≤ I₁ := MeasureTheory.integral_nonneg fun links =>
    Finset.prod_nonneg fun j₀ _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
  have hI₂_nonneg : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun links =>
    Finset.prod_nonneg fun j₁ _ => Finset.prod_nonneg fun j₀ _ =>
      (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
  have hI₃_nonneg : 0 ≤ I₃ := MeasureTheory.integral_nonneg fun links =>
    Finset.prod_nonneg fun k₂ _ => Finset.prod_nonneg fun j₁ _ => Finset.prod_nonneg fun j₀ _ =>
      (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
  have hstep1 : I₀ ^ (2 * M) ≤ I₁ := su3CB_step1 M β hβ0 ε
  have hstep2 : I₁ ^ (2 * M) ≤ I₂ := su3CB_step2 M β hβ0 ε
  have hstep3 : I₂ ^ (M + 1) ≤ I₃ := su3CB_step3 M β hβ0 ε
  have hstep4 : I₃ ^ (M + 1) ≤ I₄ := su3CB_step4 M β hβ0 ε
  let K : ℕ := 4 * M ^ 2 * (M + 1) ^ 2
  have hK_pos : 0 < K := by positivity
  have hI_chain : I₀ ^ K ≤ I₄ := by
    have h12 : (I₀ ^ (2 * M)) ^ (2 * M) ≤ I₂ :=
      (pow_le_pow_left₀ (pow_nonneg hI₀_nonneg _) hstep1 (2 * M)).trans hstep2
    have h123 : ((I₀ ^ (2 * M)) ^ (2 * M)) ^ (M + 1) ≤ I₃ :=
      (pow_le_pow_left₀ (pow_nonneg (pow_nonneg hI₀_nonneg _) _) h12 (M + 1)).trans hstep3
    have h1234 : (((I₀ ^ (2 * M)) ^ (2 * M)) ^ (M + 1)) ^ (M + 1) ≤ I₄ :=
      (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (pow_nonneg hI₀_nonneg _) _) _)
        h123 (M + 1)).trans hstep4
    have hpow : (((I₀ ^ (2 * M)) ^ (2 * M)) ^ (M + 1)) ^ (M + 1) = I₀ ^ K := by
      simp only [← pow_mul]
      congr 1
      dsimp [K]
      ring
    rwa [hpow] at h1234
  let Idx := Fin M × Fin M × ZMod (2 * M) × ZMod (2 * M)
  let toPlaq : Idx → FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4 := fun q =>
    (fun α => if α = 0 then q.2.2.2 else if α = 1 then q.2.2.1
      else if α = 2 then ((2 * q.2.1.val : ℕ) : ZMod (2 * M))
      else ((2 * q.1.val : ℕ) : ZMod (2 * M)), 0, 1)
  have htoPlaq_inj : Function.Injective toPlaq := by
    intro q₁ q₂ h
    have hs := congrArg Prod.fst h
    have h0 : q₁.2.2.2 = q₂.2.2.2 := by simpa [toPlaq] using congrFun hs 0
    have h1 : q₁.2.2.1 = q₂.2.2.1 := by simpa [toPlaq] using congrFun hs 1
    have h2' : ((2 * q₁.2.1.val : ℕ) : ZMod (2 * M)) =
        ((2 * q₂.2.1.val : ℕ) : ZMod (2 * M)) := by
      simpa [toPlaq] using congrFun hs 2
    have h3' : ((2 * q₁.1.val : ℕ) : ZMod (2 * M)) =
        ((2 * q₂.1.val : ℕ) : ZMod (2 * M)) := by
      simpa [toPlaq] using congrFun hs 3
    have h2 : q₁.2.1 = q₂.2.1 := by
      have hv := congrArg ZMod.val h2'
      rw [ZMod.val_natCast_of_lt (by have := q₁.2.1.isLt; omega),
        ZMod.val_natCast_of_lt (by have := q₂.2.1.isLt; omega)] at hv
      exact Fin.ext (by omega)
    have h3 : q₁.1 = q₂.1 := by
      have hv := congrArg ZMod.val h3'
      rw [ZMod.val_natCast_of_lt (by have := q₁.1.isLt; omega),
        ZMod.val_natCast_of_lt (by have := q₂.1.isLt; omega)] at hv
      exact Fin.ext (by omega)
    rcases q₁ with ⟨a1, b1, c1, d1⟩
    rcases q₂ with ⟨a2, b2, c2, d2⟩
    simp_all
  let P_final : Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :=
    (Finset.univ : Finset Idx).map ⟨toPlaq, htoPlaq_inj⟩
  have hP_sub : P_final ⊆ fourDimensionalPlaquetteSet (2 * M) := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨idx, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : Fin 4) < 1 by decide⟩
  have hP_card : P_final.card = 4 * M ^ 4 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  have hI₄_prod : ∀ links,
      (∏ k₃ ∈ Finset.range M, ∏ k₂ ∈ Finset.range M, ∏ j₁ : ZMod (2 * M),
        ∏ j₀ : ZMod (2 * M), E_final j₀ j₁ k₂ k₃ links) =
      ∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links := by
    intro links
    rw [Finset.prod_map, Function.Embedding.coeFn_mk]
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_prod_type]
    rw [← Fin.prod_univ_eq_prod_range _ M]
    refine Finset.prod_congr rfl fun k₃ _ => ?_
    rw [← Fin.prod_univ_eq_prod_range _ M]
    rfl
  have hI₄_upper :
      I₄ ≤ Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) / su3WilsonPartition (2 * M) β := by
    have hpt : ∀ links : FourDimensionalGroupLinks SU3Matrix (2 * M),
        (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) *
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) ≤
          Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) := by
      intro links
      by_cases hall : ∀ q ∈ P_final,
          ε ≤ su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2)
      · have hprod1 : (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) ≤ 1 :=
          Finset.prod_le_one (fun q _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1)
            (fun q _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).2)
        have hact : 4 * (M ^ 4 : ℝ) * β * ε ≤
            fourDimensionalClassAction (2 * M) su3ClassCost links β := by
          unfold fourDimensionalClassAction
          have hsum_sub :
              ∑ q ∈ P_final, su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2) ≤
                ∑ q ∈ fourDimensionalPlaquetteSet (2 * M),
                  su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub
              (fun q _ _ => (su3_class_cost_bounds _).1)
          have hsum_eps : (P_final.card : ℝ) * ε ≤
              ∑ q ∈ P_final, su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2) := by
            calc
              (P_final.card : ℝ) * ε = ∑ _q ∈ P_final, ε := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ q ∈ P_final, su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2) :=
                Finset.sum_le_sum fun q hq => hall q hq
          rw [hP_card] at hsum_eps
          push_cast at hsum_eps
          calc
            4 * (M ^ 4 : ℝ) * β * ε = β * (4 * (M ^ 4 : ℝ) * ε) := by ring
            _ ≤ β * ∑ q ∈ fourDimensionalPlaquetteSet (2 * M),
                  su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2) :=
                mul_le_mul_of_nonneg_left (hsum_eps.trans hsum_sub) hβ0
        have hexp : Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) ≤
            Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) :=
          Real.exp_le_exp.mpr (neg_le_neg hact)
        calc
          (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) *
              Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
            ≤ 1 * Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) :=
                mul_le_mul_of_nonneg_right hprod1 (Real.exp_pos _).le
          _ = Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)) := one_mul _
          _ ≤ Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) := hexp
      · push_neg at hall
        rcases hall with ⟨q₀, hq₀, hlt⟩
        have hq0_zero : su3PlaqCostEvent (2 * M) ε q₀.1 q₀.2.1 q₀.2.2 links = 0 := by
          simp [su3PlaqCostEvent, not_le.mpr hlt]
        have hprod0 : (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) = 0 :=
          Finset.prod_eq_zero hq₀ hq0_zero
        rw [hprod0, zero_mul]
        exact (Real.exp_pos _).le
    have htilted :
        I₄ =
          (∫ links,
            (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) *
              Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
            ∂su3CBHaar (2 * M)) / su3WilsonPartition (2 * M) β := by
      dsimp [I₄]
      simp_rw [hI₄_prod]
      change (∫ links, (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links)
        ∂((su3CBHaar (2 * M)).tilted
          (fun links => -(fourDimensionalClassAction (2 * M) su3ClassCost links β)))) = _
      rw [MeasureTheory.integral_tilted]
      have hZ :
          (∫ links, Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
            ∂su3CBHaar (2 * M)) = su3WilsonPartition (2 * M) β := rfl
      simp_rw [smul_eq_mul, hZ, div_mul_eq_mul_div, mul_comm
        (Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost _ β)))]
      rw [MeasureTheory.integral_div]
    rw [htilted]
    have hZpos : 0 < su3WilsonPartition (2 * M) β := su3_wilson_partition_pos (2 * M) β hβ0
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    letI : IsProbabilityMeasure (su3CBHaar (2 * M)) := by
      dsimp [su3CBHaar]; infer_instance
    have hint :
        Integrable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) =>
          (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) *
            Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)))
          (su3CBHaar (2 * M)) := by
      refine Integrable.of_bound ?_ (Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)))
        (ae_of_all _ fun links => by
          rw [Real.norm_of_nonneg (mul_nonneg
            (Finset.prod_nonneg fun q _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1)
            (Real.exp_pos _).le)]
          exact hpt links)
      refine (Finset.measurable_prod P_final fun q _ =>
        su3PlaqCostEvent_measurable (2 * M) ε q.1 q.2.1 q.2.2).mul
          (su3_four_dimensional_class_action_measurable (2 * M) β) |>.aestronglyMeasurable
    calc
      ∫ links, (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) *
          Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
          ∂su3CBHaar (2 * M)
        ≤ ∫ _links : FourDimensionalGroupLinks SU3Matrix (2 * M),
            Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) ∂su3CBHaar (2 * M) :=
          MeasureTheory.integral_mono hint (integrable_const _) hpt
      _ = Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) := by
          simp [MeasureTheory.integral_const, probReal_univ]
  let r : ℝ := 1 / (6 * β)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ (1 : ℝ) / 6 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpart := su3_finite_torus_partition_quantitative_lower_bound (2 * M) β hβ0 hr0 hr1
  have hc_pos : 0 < su3HaarBallLowerCoeff := su3_haar_ball_lower_coeff_pos
  have hc_le1 : su3HaarBallLowerCoeff ≤ 1 := su3_haar_ball_lower_coeff_le_one
  let Z_low : ℝ :=
    (su3HaarBallLowerCoeff * r ^ 4) ^ (4 * (2 * M) ^ 4) *
      Real.exp (-(96 * β * ((2 * M : ℕ) : ℝ) ^ 4 * r))
  have hZlow_pos : 0 < Z_low := by positivity
  let Base : ℝ := su3WeakCouplingEntropyCoeff β
  have hBase_ge1 : 1 ≤ Base := by
    dsimp [Base, su3WeakCouplingEntropyCoeff]
    have h1c : 1 ≤ (1 / su3HaarBallLowerCoeff) ^ 16 :=
      one_le_pow₀ ((one_le_div hc_pos).mpr hc_le1)
    have he64 : 1 ≤ Real.exp 64 := Real.one_le_exp (by norm_num)
    have h6β : 1 ≤ (6 * β) ^ 64 := one_le_pow₀ (by linarith)
    calc
      (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * (6 * β) ^ 64 :=
        mul_le_mul (mul_le_mul h1c he64 (by norm_num) (by positivity)) h6β
          (by norm_num) (by positivity)
  have hBase0 : 0 ≤ Base := by linarith [hBase_ge1]
  have hZlow_inv : 1 / Z_low = Base ^ (4 * M ^ 4) := by
    dsimp [Z_low, Base, su3WeakCouplingEntropyCoeff, r]
    have hexp_eval : -(96 * β * ((2 * M : ℕ) : ℝ) ^ 4 * (1 / (6 * β))) = -((256 * (M ^ 4 : ℝ))) := by
      push_cast
      field_simp [hβpos.ne']
      ring
    have hexp_eq :
        (Real.exp (-(96 * β * ((2 * M : ℕ) : ℝ) ^ 4 * (1 / (6 * β)))))⁻¹ =
          (Real.exp 64) ^ (4 * M ^ 4) := by
      rw [hexp_eval, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hpow4 : 4 * (2 * M) ^ 4 = 16 * (4 * M ^ 4) := by ring
    have hpow_c :
        ((su3HaarBallLowerCoeff * (1 / (6 * β)) ^ 4) ^ (4 * (2 * M) ^ 4))⁻¹ =
          ((1 / su3HaarBallLowerCoeff) ^ 16) ^ (4 * M ^ 4) * ((6 * β) ^ 64) ^ (4 * M ^ 4) := by
      rw [hpow4, mul_pow, mul_inv, ← pow_mul (1 / (6 * β)) 4 (16 * (4 * M ^ 4)),
        one_div, ← inv_pow, ← inv_pow, inv_inv,
        show 4 * (16 * (4 * M ^ 4)) = 64 * (4 * M ^ 4) by ring]
      simp only [one_div, ← pow_mul]
    rw [one_div, mul_inv, hpow_c, hexp_eq]
    rw [mul_pow, mul_pow]
    ring
  have hK_ge : 4 * M ^ 4 ≤ K := by
    dsimp [K]
    nlinarith
  have hK_le : K ≤ 16 * M ^ 4 := by
    dsimp [K]
    have hM1 : M + 1 ≤ 2 * M := by omega
    have hsq : (M + 1) ^ 2 ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left hM1 2
    nlinarith
  have hBase_pow : 1 / su3WilsonPartition (2 * M) β ≤ Base ^ K := by
    calc
      1 / su3WilsonPartition (2 * M) β
        ≤ 1 / Z_low := one_div_le_one_div_of_le hZlow_pos hpart
      _ = Base ^ (4 * M ^ 4) := hZlow_inv
      _ ≤ Base ^ K := pow_le_pow_right₀ hBase_ge1 hK_ge
  have hexp_pow : Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) ≤ Real.exp (-(β * ε / 4)) ^ K := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hK_real : (K : ℝ) ≤ 16 * (M ^ 4 : ℝ) := by exact_mod_cast hK_le
    have hbe : 0 ≤ β * ε := mul_nonneg hβ0 hε.le
    nlinarith
  have hZ_pos : 0 < su3WilsonPartition (2 * M) β := lt_of_lt_of_le hZlow_pos hpart
  have hcomb : I₀ ^ K ≤ (Base * Real.exp (-(β * ε / 4))) ^ K := by
    calc
      I₀ ^ K ≤ I₄ := hI_chain
      _ ≤ Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) / su3WilsonPartition (2 * M) β := hI₄_upper
      _ = Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) * (1 / su3WilsonPartition (2 * M) β) :=
            div_eq_mul_one_div _ _
      _ ≤ Real.exp (-(β * ε / 4)) ^ K * Base ^ K :=
            mul_le_mul hexp_pow hBase_pow (one_div_nonneg.mpr hZ_pos.le) (pow_nonneg (Real.exp_pos _).le _)
      _ = (Base * Real.exp (-(β * ε / 4))) ^ K := by rw [← mul_pow, mul_comm Base]
  change (μ {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal ≤
    Base * Real.exp (-(β * ε / 4))
  rw [hprob_eq]
  change I₀ ≤ Base * Real.exp (-(β * ε / 4))
  exact le_of_pow_le_pow_left₀ hK_pos.ne' (mul_nonneg hBase0 (Real.exp_pos _).le) hcomb

/-- **Even-`L` wrapper** for `su3_wilson_even_torus_single_plaquette_exponential_suppression`:
for every `L ≥ 1` with `Even L`, `1 ≤ β`, `0 < ε`, and `p ∈ fourDimensionalPlaquetteSet L`,
`P_{L,β}(su3ClassCost (P_p) ≥ ε) ≤ su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 4))`. -/
theorem su3_wilson_even_L_single_plaquette_exponential_suppression
    (L : ℕ) [NeZero L] (hEven : Even L) (β : ℝ) (hβ1 : 1 ≤ β) {ε : ℝ} (hε : 0 < ε)
    {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ fourDimensionalPlaquetteSet L) :
    ((((su3FiniteWilsonProbability L β (by linarith) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
        {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal) ≤
      su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 4)) := by
  obtain ⟨M, rfl⟩ := hEven
  haveI : NeZero M := ⟨fun hM0 => by subst hM0; exact (NeZero.ne (0 + 0)) rfl⟩
  suffices h : ∀ (L' : ℕ) [NeZero L'] (hEq : L' = 2 * M)
      {q : FourDimensionalTorusSite L' × Fin 4 × Fin 4}
      (hq : q ∈ fourDimensionalPlaquetteSet L'),
      ((((su3FiniteWilsonProbability L' β (by linarith) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L')) :
        Measure (FourDimensionalGroupLinks SU3Matrix L'))
          {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2)}).toReal) ≤
        su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 4)) from
    h (M + M) (two_mul M).symm hp
  intro L' _ hEq q hq
  subst hEq
  exact su3_wilson_even_torus_single_plaquette_exponential_suppression M β hβ1 hε hq

end MainExponentialSuppression

end RequestProject.YangMills
