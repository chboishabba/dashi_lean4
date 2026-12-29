import YangMills.LiteralSU3SiteHyperplaneOSGram
import YangMills.LiteralSU3ExpChartHaarLowerBound
import YangMills.LiteralSU3LocalPlaquetteSuppression
import YangMills.LiteralSU3ChessboardPlaquetteSuppression
import YangMills.NativeSU2WilsonConnectedWalk

/-!
# Literal SU(3) Joint Multi-Plaquette Chessboard Suppression and Peierls Contour Crossover

## Source Attribution
- **External sources:**
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`
    (finite-lattice site-hyperplane reflection positivity, chessboard estimate, and
    multi-plaquette Peierls suppression on even periodic tori `(ZMod (2 * M))^4`).
  - J. Fröhlich, R. Israel, E. H. Lieb, and B. Simon, "Phase Transitions and Reflection
    Positivity. I. General Theory and Long Range Lattice Models",
    *Communications in Mathematical Physics* 62 (1978), 1–34,
    DOI `10.1007/BF01940327`
    (heterogeneous finite-circle chessboard inequality via finite-tuple maximization).
  - R. Peierls, "On Ising's model of ferromagnetism",
    *Mathematical Proceedings of the Cambridge Philosophical Society* 32 (1936), 477–481,
    DOI `10.1017/S0305004100019174`, together with
    K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (connected contour / polymer suppression beating lattice-animal counting entropy at
    weak coupling).
  - B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
    2nd ed., Graduate Texts in Mathematics 222, Springer, 2015,
    DOI `10.1007/978-3-319-13467-3`
    (8D `su(3)` exponential chart feeding `YangMills.LiteralSU3ExpChartHaarLowerBound`).
- **DASHI formalization & exact scope boundary:**
  - Reuses the exact literal `SU3Matrix` carrier, `su3ClassCost`, `fourDimensionalClassAction`,
    `su3FiniteWilsonProbability`, `su3WilsonPartition`, `su3WeakCouplingEntropyCoeff`, the 8D
    exponential-chart partition lower bound `su3_finite_torus_partition_quantitative_lower_bound`
    (`fc9ee9ad7`), site-hyperplane OS reflection positivity / Gram Cauchy–Schwarz
    (`YangMills.LiteralSU3SiteHyperplaneOSGram`), and the lazy-walk connected lattice-contour
    counting theorem `NativeWalk.nativeConnectedPolymer_card_through_le`
    (`YangMills.NativeSU2WilsonConnectedWalk`, whose `NativePlaquetteIndex L` and
    `nativePlaquetteSet L` are definitionally `FourDimensionalTorusSite L × Fin 4 × Fin 4` and
    `fourDimensionalPlaquetteSet L`).
  - **What is proved here (uniform in ALL even tori `L = 2 * M ≥ 2`, ALL `ε > 0`, ALL `β ≥ 1`
    and explicit crossover `β ≥ su3PeierlsCrossoverBeta ε`):**
    1. Heterogeneous 1D chessboard estimates `het_chessboard_full_circle` (period `2 * M`,
       temporal directions `0, 1`) and `het_chessboard_even_finM` (exact period `M`, spatial
       even-sublattice directions `2, 3` using boundary-idempotent overlap).
    2. For ANY subset `S` of the `4 * M^4` plaquette grid `P_final`,
       `P_{2M,β}(∀ q ∈ S, ε ≤ su3ClassCost (P_q)) ≤ (su3WeakCouplingEntropyCoeff β * exp(-β * ε)) ^ S.card`.
    3. For ANY finite defect set `Γ ⊆ fourDimensionalPlaquetteSet (2 * M)` (possibly
       overlapping links or corners), partitioning `Γ` into the `6` orientations × `4` even
       transverse-coordinate parity cosets (`24` classes) and applying `24`-way generalized Hölder
       (`ENNReal.lintegral_prod_norm_pow_le`) yields:
       `P_{2M,β}(∀ p ∈ Γ, ε ≤ su3ClassCost (P_p)) ≤ (su3DefectPerPlaquetteWeight β ε) ^ Γ.card`
       where `su3DefectPerPlaquetteWeight β ε = su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 24))`.
    4. Explicit crossover coupling `su3PeierlsCrossoverBeta ε` such that for all `β ≥ su3PeierlsCrossoverBeta ε`,
       `(257 : ℝ) ^ 2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / 2`, so connected contour suppression
       beats rooted connected plaquette-contour entropy `≤ 257 ^ (2 * n)` at every size and sums
       to `≤ 2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / 257 ^ 2 < 1` uniformly in `M`.
  - **What is NOT claimed:** odd-`L` exponential Peierls bounds, `β → ∞` RG beyond this finite
    crossover, physical-time `C₀`/generator, continuum mass gap, `D1`/`E1`/`D2`/`N1`, or Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

section AbstractHetChessboard

private def hasConstArc {N : ℕ} {β : Type*} [NeZero N] (v : ZMod N → β) (c₀ : β)
    (k : ℕ) : Prop :=
  ∃ a : ZMod N, ∀ i : ℕ, i < k → v (a + (i : ZMod N)) = c₀

private lemma zmod_add_cast_eq_all {N : ℕ} [NeZero N] (a j : ZMod N) :
    ∃ i : ℕ, i < N ∧ a + (i : ZMod N) = j := by
  refine ⟨(j - a).val, ZMod.val_lt (j - a), ?_⟩
  rw [ZMod.natCast_zmod_val]
  abel

private def circleRefL (M : ℕ) {β : Type*} (u : ZMod (2 * M) → β) : ZMod (2 * M) → β :=
  fun j => if j.val < M then u j else u (-1 - j)

private def circleRefR (M : ℕ) {β : Type*} (u : ZMod (2 * M) → β) : ZMod (2 * M) → β :=
  fun j => if j.val < M then u (-1 - j) else u j

private lemma zmod_neg_one_sub_val (M : ℕ) [NeZero M] (j : ZMod (2 * M)) :
    (-1 - j : ZMod (2 * M)).val = 2 * M - 1 - j.val := by
  have hM : 0 < M := NeZero.pos M
  have hj : j.val < 2 * M := ZMod.val_lt j
  have h2 : 2 * M - 1 - j.val < 2 * M := by omega
  have hsum : ((2 * M - 1 - j.val : ℕ) : ZMod (2 * M)) + j = -1 := by
    have hadd : (2 * M - 1 - j.val) + j.val = 2 * M - 1 := by omega
    have hz : ((2 * M - 1 : ℕ) : ZMod (2 * M)) = -1 := by
      have h : ((2 * M - 1 : ℕ) : ZMod (2 * M)) + 1 = 0 := by
        have h1 : (2 * M - 1) + 1 = 2 * M := by omega
        have h1' : (((2 * M - 1) + 1 : ℕ) : ZMod (2 * M)) = ((2 * M : ℕ) : ZMod (2 * M)) :=
          congrArg Nat.cast h1
        simpa [Nat.cast_add, ZMod.natCast_self] using h1'
      exact eq_neg_of_add_eq_zero_left h
    have hcast : ((2 * M - 1 - j.val : ℕ) : ZMod (2 * M)) + ((j.val : ℕ) : ZMod (2 * M)) =
        ((2 * M - 1 : ℕ) : ZMod (2 * M)) := by
      simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod (2 * M))) hadd
    rw [ZMod.natCast_zmod_val, hz] at hcast
    exact hcast
  have heq : (-1 - j : ZMod (2 * M)) = ((2 * M - 1 - j.val : ℕ) : ZMod (2 * M)) := by
    linear_combination -hsum
  rw [heq, ZMod.val_natCast_of_lt h2]

private lemma prod_circleRef_mul {M : ℕ} [NeZero M] (f : α → ℝ) (u : ZMod (2 * M) → α) :
    (∏ j : ZMod (2 * M), f (circleRefL M u j)) *
        (∏ j : ZMod (2 * M), f (circleRefR M u j)) =
      (∏ j : ZMod (2 * M), f (u j)) ^ 2 := by
  let S_L : Finset (ZMod (2 * M)) := Finset.univ.filter (fun j : ZMod (2 * M) => j.val < M)
  let S_R : Finset (ZMod (2 * M)) := Finset.univ.filter (fun j : ZMod (2 * M) => M ≤ j.val)
  have hdisj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : S_L ∪ S_R = Finset.univ := by
    ext j
    simp only [Finset.mem_union, S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hswap : ∀ j : ZMod (2 * M), j ∈ S_L ↔ (-1 - j : ZMod (2 * M)) ∈ S_R := by
    intro j
    simp only [S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and, zmod_neg_one_sub_val]
    have hj : j.val < 2 * M := ZMod.val_lt j
    omega
  have hprodL : (∏ j : ZMod (2 * M), f (circleRefL M u j)) = (∏ j ∈ S_L, f (u j)) ^ 2 := by
    rw [← hunion, Finset.prod_union hdisj, sq]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hlt : j.val < M := (Finset.mem_filter.mp hj).2
      simp [circleRefL, hlt]
    · refine Finset.prod_bij (fun j _ => (-1 - j : ZMod (2 * M)))
        (fun j hj => by
          have hjR : M ≤ j.val := (Finset.mem_filter.mp hj).2
          simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and, zmod_neg_one_sub_val]
          have hv : j.val < 2 * M := ZMod.val_lt j
          omega)
        (fun j₁ _ j₂ _ h => by linear_combination -h)
        (fun j hj => ⟨-1 - j, (hswap j).mp hj, by ring⟩)
        (fun j hj => by
          have hjR : M ≤ j.val := (Finset.mem_filter.mp hj).2
          have hnot : ¬ j.val < M := by omega
          simp [circleRefL, hnot])
  have hprodR : (∏ j : ZMod (2 * M), f (circleRefR M u j)) = (∏ j ∈ S_R, f (u j)) ^ 2 := by
    rw [← hunion, Finset.prod_union hdisj, sq, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjR : M ≤ j.val := (Finset.mem_filter.mp hj).2
      have hnot : ¬ j.val < M := by omega
      simp [circleRefR, hnot]
    · refine Finset.prod_bij (fun j _ => (-1 - j : ZMod (2 * M)))
        (fun j hj => (hswap j).mp hj)
        (fun j₁ _ j₂ _ h => by
          calc
            j₁ = (-1 - (-1 - j₁) : ZMod (2 * M)) := by abel
            _ = -1 - (-1 - j₂) := congrArg (fun z : ZMod (2 * M) => -1 - z) h
            _ = j₂ := by abel)
        (fun j hj => ⟨-1 - j, by
          have hjR : M ≤ j.val := (Finset.mem_filter.mp hj).2
          simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and, zmod_neg_one_sub_val]
          have hv : j.val < 2 * M := ZMod.val_lt j
          omega, by ring⟩)
        (fun j hj => by
          have hlt : j.val < M := (Finset.mem_filter.mp hj).2
          simp [circleRefR, hlt])
  have hsplit : (∏ j : ZMod (2 * M), f (u j)) = (∏ j ∈ S_L, f (u j)) * (∏ j ∈ S_R, f (u j)) := by
    rw [← hunion, Finset.prod_union hdisj]
  rw [hprodL, hprodR, hsplit]
  ring

private lemma circle_arc_grow {M : ℕ} [NeZero M] {β : Type*}
    (v : ZMod (2 * M) → β) (c₀ : β) (k : ℕ) (_hk1 : 1 ≤ k) (_hk2 : k < 2 * M)
    (harc : hasConstArc v c₀ k) :
    ∃ s : ZMod (2 * M),
      hasConstArc (circleRefL M (fun j => v (j + s))) c₀ (min (2 * M) (2 * k)) := by
  have hM : 0 < M := NeZero.pos M
  rcases harc with ⟨a, ha⟩
  by_cases hge : M ≤ k
  · refine ⟨a, 0, fun i hi => ?_⟩
    have hi2M : i < 2 * M := lt_of_lt_of_le hi (min_le_left _ _)
    rw [zero_add]
    have hi' : (i : ZMod (2 * M)).val = i := ZMod.val_natCast_of_lt hi2M
    dsimp [circleRefL]
    split_ifs with hlt
    · rw [add_comm]
      exact ha i (by omega)
    · have hnv : (-1 - (i : ZMod (2 * M))).val < M := by
        rw [zmod_neg_one_sub_val, hi']
        omega
      rw [← ZMod.natCast_zmod_val (-1 - (i : ZMod (2 * M))), add_comm]
      exact ha ((-1 - (i : ZMod (2 * M))).val) (by omega)
  · have hltM : k < M := Nat.lt_of_not_le hge
    let s : ZMod (2 * M) := a - ((M - k : ℕ) : ZMod (2 * M))
    refine ⟨s, ((M - k : ℕ) : ZMod (2 * M)), fun i hi => ?_⟩
    have hi2k : i < 2 * k := lt_of_lt_of_le hi (min_le_right _ _)
    have hidx_val : (((M - k : ℕ) : ZMod (2 * M)) + (i : ZMod (2 * M))).val = M - k + i := by
      have hcast : ((M - k : ℕ) : ZMod (2 * M)) + (i : ZMod (2 * M)) =
          ((M - k + i : ℕ) : ZMod (2 * M)) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    dsimp [circleRefL]
    split_ifs with hlt
    · rw [hidx_val] at hlt
      have hik : i < k := by omega
      have hEq : (((M - k : ℕ) : ZMod (2 * M)) + (i : ZMod (2 * M))) + s =
          a + (i : ZMod (2 * M)) := by
        dsimp [s]; ring
      rw [hEq]
      exact ha i hik
    · rw [hidx_val] at hlt
      have hi_ge : k ≤ i := by omega
      let i' : ℕ := 2 * k - 1 - i
      have hi'_lt : i' < k := by omega
      have hEqNeg : -1 - (((M - k : ℕ) : ZMod (2 * M)) + (i : ZMod (2 * M))) =
          ((M - k + i' : ℕ) : ZMod (2 * M)) := by
        have h1 : (((M - k : ℕ) : ZMod (2 * M)) + (i : ZMod (2 * M))) +
            ((M - k + i' : ℕ) : ZMod (2 * M)) = -1 := by
          have hadd2 : (M - k + i) + (M - k + i') = 2 * M - 1 := by omega
          have hsum : ((M - k + i : ℕ) : ZMod (2 * M)) + ((M - k + i' : ℕ) : ZMod (2 * M)) =
              ((2 * M - 1 : ℕ) : ZMod (2 * M)) := by
            simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod (2 * M))) hadd2
          have hz : ((2 * M - 1 : ℕ) : ZMod (2 * M)) = -1 := by
            have h0 : ((2 * M - 1 : ℕ) : ZMod (2 * M)) + 1 = 0 := by
              have h1' : (2 * M - 1) + 1 = 2 * M := by omega
              have hcast1 := congrArg (Nat.cast (R := ZMod (2 * M))) h1'
              simpa [Nat.cast_add, ZMod.natCast_self] using hcast1
            exact eq_neg_of_add_eq_zero_left h0
          rw [hz] at hsum
          push_cast at hsum ⊢
          exact hsum
        linear_combination -h1
      rw [hEqNeg]
      have hEq2 : ((M - k + i' : ℕ) : ZMod (2 * M)) + s = a + (i' : ZMod (2 * M)) := by
        dsimp [s]
        push_cast
        ring
      rw [hEq2]
      exact ha i' hi'_lt

theorem het_chessboard_full_circle
    (M : ℕ) [NeZero M] {α : Type*} (Φ : (ZMod (2 * M) → α) → ℝ)
    (hnonneg : ∀ u, 0 ≤ Φ u)
    (hshift : ∀ u (a : ZMod (2 * M)), Φ (fun j => u (j + a)) = Φ u)
    (hcs : ∀ u, Φ u ^ 2 ≤ Φ (circleRefL M u) * Φ (circleRefR M u))
    (u : ZMod (2 * M) → α) :
    Φ u ^ (2 * M) ≤ ∏ j : ZMod (2 * M), Φ (fun _ => u j) := by
  classical
  have hM : 0 < M := NeZero.pos M
  let Cset : Finset α := Finset.univ.image u
  by_cases hzero : ∃ c₀ ∈ Cset, Φ (fun _ => c₀) = 0
  · rcases hzero with ⟨c₀, hc₀_mem, hc₀⟩
    have harc_zero : ∀ d k, 1 ≤ k → k ≤ 2 * M → 2 * M - k ≤ d →
        ∀ v : ZMod (2 * M) → α, hasConstArc v c₀ k → Φ v = 0 := by
      intro d
      induction d with
      | zero =>
        intro k hk1 hk2 hd v hv
        have hkEq : k = 2 * M := by omega
        subst hkEq
        rcases hv with ⟨a, ha⟩
        have hv_eq : v = fun _ => c₀ := by
          funext j
          rcases zmod_add_cast_eq_all a j with ⟨i, hi, rfl⟩
          exact ha i hi
        rw [hv_eq, hc₀]
      | succ d ih =>
        intro k hk1 hk2 hd v hv
        by_cases hkEq : k = 2 * M
        · subst hkEq
          rcases hv with ⟨a, ha⟩
          have hv_eq : v = fun _ => c₀ := by
            funext j
            rcases zmod_add_cast_eq_all a j with ⟨i, hi, rfl⟩
            exact ha i hi
          rw [hv_eq, hc₀]
        · have hklt : k < 2 * M := lt_of_le_of_ne hk2 hkEq
          obtain ⟨s, hs⟩ := circle_arc_grow v c₀ k hk1 hklt hv
          let v' := fun j => v (j + s)
          have hk'1 : 1 ≤ min (2 * M) (2 * k) := by omega
          have hk'2 : min (2 * M) (2 * k) ≤ 2 * M := min_le_left _ _
          have hd' : 2 * M - min (2 * M) (2 * k) ≤ d := by omega
          have href0 : Φ (circleRefL M v') = 0 := ih _ hk'1 hk'2 hd' _ hs
          have hcs' := hcs v'
          rw [href0, zero_mul, hshift v s] at hcs'
          have hv0 := hnonneg v
          nlinarith
    rcases Finset.mem_image.mp hc₀_mem with ⟨j₀, _, rfl⟩
    have hu_arc : hasConstArc u (u j₀) 1 := ⟨j₀, fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; simp⟩
    have hu0 : Φ u = 0 := harc_zero (2 * M - 1) 1 (by omega) (by omega) (le_refl _) u hu_arc
    rw [hu0, zero_pow (by omega)]
    exact Finset.prod_nonneg fun j _ => hnonneg _
  · push_neg at hzero
    let C := {c : α // c ∈ Cset}
    have hCpos : ∀ c : C, 0 < Φ (fun _ => c.1) := fun c =>
      lt_of_le_of_ne (hnonneg _) (Ne.symm (hzero c.1 c.2))
    let U := ZMod (2 * M) → C
    let val : U → (ZMod (2 * M) → α) := fun w j => (w j).1
    let Q : U → ℝ := fun w => Φ (val w) ^ (2 * M) / ∏ j : ZMod (2 * M), Φ (fun _ => (w j).1)
    have hQ_den_pos : ∀ w : U, 0 < ∏ j : ZMod (2 * M), Φ (fun _ => (w j).1) := fun w =>
      Finset.prod_pos fun j _ => hCpos (w j)
    have hQ_nonneg : ∀ w : U, 0 ≤ Q w := fun w =>
      div_nonneg (pow_nonneg (hnonneg _) _) (hQ_den_pos w).le
    have hQ_shift : ∀ w : U, ∀ a : ZMod (2 * M), Q (fun j => w (j + a)) = Q w := by
      intro w a
      dsimp [Q, val]
      rw [hshift (val w) a]
      congr 1
      refine Finset.prod_bij (fun j _ => j + a) (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => by linear_combination h)
        (fun k _ => ⟨k - a, Finset.mem_univ _, by ring⟩) (fun _ _ => rfl)
    have hQ_cs : ∀ w : U, Q w ^ 2 ≤ Q (circleRefL M w) * Q (circleRefR M w) := by
      intro w
      have hΦ := hcs (val w)
      have hvalL : val (circleRefL M w) = circleRefL M (val w) := by
        funext j; dsimp [val, circleRefL]; split_ifs <;> rfl
      have hvalR : val (circleRefR M w) = circleRefR M (val w) := by
        funext j; dsimp [val, circleRefR]; split_ifs <;> rfl
      have hpow : (Φ (val w) ^ (2 * M)) ^ 2 ≤
          (Φ (val (circleRefL M w)) ^ (2 * M)) * (Φ (val (circleRefR M w)) ^ (2 * M)) := by
        rw [hvalL, hvalR, ← mul_pow, ← pow_mul, mul_comm (2 * M) 2, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hΦ (2 * M)
      have hden := prod_circleRef_mul (fun c : C => Φ (fun _ => c.1)) w
      dsimp [Q]
      rw [div_pow, div_mul_div_comm, hden]
      exact div_le_div_of_nonneg_right hpow (sq_nonneg _)
    let u₀ : U := fun j => ⟨u j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨w_max, _, hw_max⟩ := Finset.exists_max_image (Finset.univ : Finset U) Q
      ⟨u₀, Finset.mem_univ _⟩
    let Qmax : ℝ := Q w_max
    have hQmax_ge1 : 1 ≤ Qmax := by
      let wc : U := fun _ => u₀ 0
      have hQc : Q wc = 1 := by
        dsimp [Q, val, wc]
        rw [Finset.prod_const, Finset.card_univ, ZMod.card]
        exact div_self (pow_ne_zero _ (hCpos (u₀ 0)).ne')
      simpa [Qmax, hQc] using hw_max wc (Finset.mem_univ _)
    have hQmax_eq1 : ∀ d k, 1 ≤ k → k ≤ 2 * M → 2 * M - k ≤ d →
        ∀ (w : U) (c₀ : C), Q w = Qmax → hasConstArc w c₀ k → Qmax = 1 := by
      intro d
      induction d with
      | zero =>
        intro k hk1 hk2 hd w c₀ hQw harc
        have hkEq : k = 2 * M := by omega
        subst hkEq
        rcases harc with ⟨a, ha⟩
        have hw_const : w = fun _ => c₀ := by
          funext j
          rcases zmod_add_cast_eq_all a j with ⟨i, hi, rfl⟩
          exact ha i hi
        have hQc : Q w = 1 := by
          rw [hw_const]
          dsimp [Q, val]
          rw [Finset.prod_const, Finset.card_univ, ZMod.card]
          exact div_self (pow_ne_zero _ (hCpos c₀).ne')
        linarith
      | succ d ih =>
        intro k hk1 hk2 hd w c₀ hQw harc
        by_cases hkEq : k = 2 * M
        · subst hkEq
          rcases harc with ⟨a, ha⟩
          have hw_const : w = fun _ => c₀ := by
            funext j
            rcases zmod_add_cast_eq_all a j with ⟨i, hi, rfl⟩
            exact ha i hi
          have hQc : Q w = 1 := by
            rw [hw_const]
            dsimp [Q, val]
            rw [Finset.prod_const, Finset.card_univ, ZMod.card]
            exact div_self (pow_ne_zero _ (hCpos c₀).ne')
          linarith
        · have hklt : k < 2 * M := lt_of_le_of_ne hk2 hkEq
          obtain ⟨s, hs⟩ := circle_arc_grow w c₀ k hk1 hklt harc
          let w' : U := fun j => w (j + s)
          have hQw' : Q w' = Qmax := by rw [hQ_shift w s, hQw]
          have hcs' := hQ_cs w'
          rw [hQw'] at hcs'
          have hL_le : Q (circleRefL M w') ≤ Qmax := hw_max _ (Finset.mem_univ _)
          have hR_le : Q (circleRefR M w') ≤ Qmax := hw_max _ (Finset.mem_univ _)
          have hL_eq : Q (circleRefL M w') = Qmax := by
            by_contra hne
            have hL_lt : Q (circleRefL M w') < Qmax := lt_of_le_of_ne hL_le hne
            have hprod_lt : Q (circleRefL M w') * Q (circleRefR M w') < Qmax * Qmax :=
              calc
                Q (circleRefL M w') * Q (circleRefR M w')
                  ≤ Q (circleRefL M w') * Qmax := mul_le_mul_of_nonneg_left hR_le (hQ_nonneg _)
                _ < Qmax * Qmax := mul_lt_mul_of_pos_right hL_lt (by linarith)
            nlinarith
          exact ih _ (by omega) (min_le_left _ _) (by omega) _ c₀ hL_eq hs
    have hQ1 : Qmax = 1 :=
      hQmax_eq1 (2 * M - 1) 1 (by omega) (by omega) (le_refl _) w_max (w_max 0) rfl
        ⟨0, fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          simp⟩
    have hu_le : Q u₀ ≤ 1 := by
      calc
        Q u₀ ≤ Qmax := hw_max u₀ (Finset.mem_univ _)
        _ = 1 := hQ1
    dsimp [Q, val, u₀] at hu_le
    exact (div_le_one (hQ_den_pos u₀)).mp hu_le

private def evenCircleRefL (M : ℕ) [NeZero M] {β : Type*} (u : Fin M → β) : Fin M → β :=
  fun k => if k.val < (M + 1) / 2 then u k else u (-1 - k)

private def evenCircleRefR (M : ℕ) [NeZero M] {β : Type*} (u : Fin M → β) : Fin M → β :=
  fun k => if k.val < (M + 1) / 2 then u (-1 - k) else u k

private def finNat (M : ℕ) [NeZero M] (n : ℕ) : Fin M :=
  ⟨n % M, Nat.mod_lt n (NeZero.pos M)⟩

private lemma finNat_val {M : ℕ} [NeZero M] {n : ℕ} (hn : n < M) :
    (finNat M n).val = n :=
  Nat.mod_eq_of_lt hn

private lemma finNat_zero (M : ℕ) [NeZero M] : finNat M 0 = 0 :=
  Fin.ext (Nat.zero_mod M)

private lemma finNat_add (M : ℕ) [NeZero M] (a b : ℕ) :
    finNat M a + finNat M b = finNat M (a + b) := by
  apply Fin.ext
  simp [finNat, Fin.val_add]

private lemma fin_neg_one_sub_val (M : ℕ) [NeZero M] (k : Fin M) :
    (-1 - k : Fin M).val = M - 1 - k.val := by
  have hM : 0 < M := NeZero.pos M
  have hk : k.val < M := k.isLt
  have hlt : M - 1 - k.val < M := by omega
  have hadd : (M - 1 - k.val) + k.val = M - 1 := by omega
  have h1mod : (1 : Fin M).val = 1 % M := rfl
  have hz : finNat M (M - 1) + (1 : Fin M) = 0 := by
    apply Fin.ext
    change ((M - 1) % M + (1 : Fin M).val) % M = 0
    rw [h1mod, Nat.add_mod_mod, Nat.mod_add_mod, show M - 1 + 1 = M by omega, Nat.mod_self]
  have hneg1 : (-1 : Fin M) = finNat M (M - 1) := (eq_neg_of_add_eq_zero_left hz).symm
  have hsum_nat : finNat M (M - 1 - k.val) + k = finNat M (M - 1) := by
    apply Fin.ext
    change ((M - 1 - k.val) % M + k.val) % M = (M - 1) % M
    rw [Nat.mod_eq_of_lt hlt, hadd]
  have heq : (-1 - k : Fin M) = finNat M (M - 1 - k.val) := by
    calc
      (-1 - k : Fin M) = (finNat M (M - 1 - k.val) + k) - k := by rw [hsum_nat, hneg1]
      _ = finNat M (M - 1 - k.val) := add_sub_cancel_right _ _
  rw [heq, finNat_val hlt]

private lemma prod_evenCircleRef_mul {M : ℕ} [NeZero M] (f : α → ℝ) (u : Fin M → α) :
    (∏ k : Fin M, f (evenCircleRefL M u k)) * (∏ k : Fin M, f (evenCircleRefR M u k)) =
      (∏ k : Fin M, f (u k)) ^ 2 := by
  have hprod_eq : (∏ k : Fin M, f (evenCircleRefL M u k) * f (evenCircleRefR M u k)) =
      ∏ k : Fin M, (f (u k) * f (u (-1 - k))) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [evenCircleRefL, evenCircleRefR]
    split_ifs <;> ring
  rw [← Finset.prod_mul_distrib, hprod_eq, Finset.prod_mul_distrib, sq]
  congr 1
  refine Finset.prod_bij (fun k _ => (-1 - k : Fin M)) (fun _ _ => Finset.mem_univ _)
    (fun k₁ _ k₂ _ h => by
      calc
        k₁ = (-1 - (-1 - k₁) : Fin M) := by abel
        _ = -1 - (-1 - k₂) := congrArg (fun z : Fin M => -1 - z) h
        _ = k₂ := by abel)
    (fun k _ => ⟨-1 - k, Finset.mem_univ _, by abel⟩) (fun _ _ => rfl)

private lemma evenCircle_arc_grow {M : ℕ} [NeZero M] (hM2 : 2 ≤ M) {β : Type*}
    (v : Fin M → β) (c₀ : β) (k : ℕ) (_hk1 : 1 ≤ k) (hkM : k < M)
    (harc : ∃ a : Fin M, ∀ i : ℕ, i < k → v (a + finNat M i) = c₀) :
    ∃ s : Fin M, ∃ k' : ℕ, k < k' ∧ k' ≤ M ∧
      ∃ a' : Fin M, ∀ i : ℕ, i < k' → evenCircleRefL M (fun j => v (j + s)) (a' + finNat M i) = c₀ := by
  rcases harc with ⟨a, ha⟩
  by_cases hk_one : k = 1
  · subst hk_one
    refine ⟨a, 2, by omega, hM2, ⟨M - 1, by omega⟩, fun i hi => ?_⟩
    have hv0 : v (0 + a) = c₀ := by simpa [finNat_zero] using ha 0 (by omega)
    dsimp [evenCircleRefL]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [finNat_zero, add_zero]
      have hnot : ¬ (⟨M - 1, by omega⟩ : Fin M).val < (M + 1) / 2 := by
        dsimp; omega
      rw [if_neg hnot]
      have hneg : -1 - (⟨M - 1, by omega⟩ : Fin M) = 0 := by
        apply Fin.ext
        rw [fin_neg_one_sub_val]
        simp
      rw [hneg]
      exact hv0
    · have h1val : (finNat M 1).val = 1 := finNat_val (by omega)
      have hidx : (⟨M - 1, by omega⟩ + finNat M 1 : Fin M) = 0 := by
        apply Fin.ext
        simp only [Fin.val_add, h1val, Fin.val_zero]
        rw [show M - 1 + 1 = M by omega, Nat.mod_self]
      rw [hidx, if_pos (by simp; omega)]
      exact hv0
  · have hk2 : 2 ≤ k := by omega
    by_cases hEven : M % 2 = 0
    · have hhalf : (M + 1) / 2 = M / 2 := by omega
      by_cases hge : M / 2 ≤ k
      · refine ⟨a, M, hkM, le_refl _, 0, fun i hi => ?_⟩
        dsimp [evenCircleRefL]
        have h0i : ((0 : Fin M) + finNat M i).val = i := by rw [zero_add, finNat_val hi]
        split_ifs with hlt
        · rw [h0i] at hlt
          rw [zero_add, add_comm]
          exact ha i (by omega)
        · have hnegv : (-1 - ((0 : Fin M) + finNat M i)).val = M - 1 - i := by
            rw [fin_neg_one_sub_val, zero_add, finNat_val hi]
          have hlt2 : (-1 - ((0 : Fin M) + finNat M i)).val < k := by
            rw [h0i] at hlt
            rw [hnegv]
            omega
          have hcast : (-1 - ((0 : Fin M) + finNat M i)) =
              finNat M (-1 - ((0 : Fin M) + finNat M i)).val := by
            apply Fin.ext; rw [finNat_val (Fin.isLt _)]
          rw [hcast, add_comm]
          exact ha _ hlt2
      · have hlt_half : k < M / 2 := Nat.lt_of_not_le hge
        refine ⟨a, min M (2 * k), by omega, min_le_left _ _, ⟨M - k, by omega⟩, fun i hi => ?_⟩
        have hi2k : i < 2 * k := lt_of_lt_of_le hi (min_le_right _ _)
        dsimp [evenCircleRefL]
        have hmk_val : (⟨M - k, by omega⟩ : Fin M).val = M - k := rfl
        by_cases hik : i < k
        · have hidx : (⟨M - k, by omega⟩ + finNat M i : Fin M) =
              finNat M (M - k + i) := by
            apply Fin.ext
            rw [Fin.val_add, hmk_val, finNat_val (by omega : i < M), finNat_val (by omega : M - k + i < M)]
            exact Nat.mod_eq_of_lt (by omega)
          have hval : (⟨M - k, by omega⟩ + finNat M i : Fin M).val = M - k + i := by
            rw [hidx, finNat_val (by omega)]
          have hnot : ¬ (⟨M - k, by omega⟩ + finNat M i : Fin M).val < (M + 1) / 2 := by
            rw [hval]; omega
          rw [if_neg hnot]
          have hneg : (-1 - (⟨M - k, by omega⟩ + finNat M i : Fin M)).val = k - 1 - i := by
            rw [fin_neg_one_sub_val, hval]; omega
          have hcast : (-1 - (⟨M - k, by omega⟩ + finNat M i : Fin M)) =
              finNat M (k - 1 - i) := by
            apply Fin.ext; rw [hneg, finNat_val (by omega)]
          rw [hcast, add_comm]
          exact ha (k - 1 - i) (by omega)
        · have hi_ge : k ≤ i := by omega
          have hidx : (⟨M - k, by omega⟩ + finNat M i : Fin M) = finNat M (i - k) := by
            apply Fin.ext
            rw [Fin.val_add, hmk_val, finNat_val (by omega : i < M), finNat_val (by omega : i - k < M)]
            have hsp : M - k + i = M * 1 + (i - k) := by omega
            rw [hsp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hval : (⟨M - k, by omega⟩ + finNat M i : Fin M).val = i - k := by
            rw [hidx, finNat_val (by omega)]
          have hpos : (⟨M - k, by omega⟩ + finNat M i : Fin M).val < (M + 1) / 2 := by
            rw [hval]; omega
          rw [if_pos hpos, hidx, add_comm]
          exact ha (i - k) (by omega)
    · have hOdd : M % 2 = 1 := by omega
      let r : ℕ := M / 2
      have hr : M = 2 * r + 1 := by omega
      have hhalf : (M + 1) / 2 = r + 1 := by omega
      by_cases hge : r + 1 ≤ k
      · refine ⟨a, M, hkM, le_refl _, 0, fun i hi => ?_⟩
        dsimp [evenCircleRefL]
        have h0i : ((0 : Fin M) + finNat M i).val = i := by rw [zero_add, finNat_val hi]
        split_ifs with hlt
        · rw [h0i] at hlt
          rw [zero_add, add_comm]
          exact ha i (by omega)
        · have hnegv : (-1 - ((0 : Fin M) + finNat M i)).val = M - 1 - i := by
            rw [fin_neg_one_sub_val, zero_add, finNat_val hi]
          have hlt2 : (-1 - ((0 : Fin M) + finNat M i)).val < k := by
            rw [zero_add, finNat_val hi] at hlt
            rw [hnegv]
            omega
          have hcast : (-1 - ((0 : Fin M) + finNat M i)) =
              finNat M (-1 - ((0 : Fin M) + finNat M i)).val := by
            apply Fin.ext; rw [finNat_val (Fin.isLt _)]
          rw [hcast, add_comm]
          exact ha _ hlt2
      · have hle_r : k ≤ r := by omega
        let t : Fin M := a - finNat M (r + 1 - k)
        refine ⟨t, 2 * k - 1, by omega, by omega, ⟨r + 1 - k, by omega⟩, fun i hi => ?_⟩
        have hmk : (⟨r + 1 - k, by omega⟩ : Fin M) = finNat M (r + 1 - k) := by
          apply Fin.ext; exact (finNat_val (by omega)).symm
        have hidx : (⟨r + 1 - k, by omega⟩ + finNat M i : Fin M) =
            finNat M (r + 1 - k + i) := by
          rw [hmk, finNat_add]
        have hval : (⟨r + 1 - k, by omega⟩ + finNat M i : Fin M).val = r + 1 - k + i := by
          rw [hidx, finNat_val (by omega)]
        dsimp [evenCircleRefL]
        split_ifs with hlt
        · rw [hval] at hlt
          have hik : i < k := by omega
          have hEq : ((⟨r + 1 - k, by omega⟩ + finNat M i) + t) = a + finNat M i := by
            dsimp [t]
            rw [hidx, ← finNat_add]
            abel
          rw [hEq]
          exact ha i hik
        · rw [hval] at hlt
          let i' : ℕ := 2 * k - 2 - i
          have hi'_lt : i' < k := by omega
          have hneg : (-1 - (⟨r + 1 - k, by omega⟩ + finNat M i : Fin M)).val = r + 1 - k + i' := by
            rw [fin_neg_one_sub_val, hval]; omega
          have hEqNeg : (-1 - (⟨r + 1 - k, by omega⟩ + finNat M i : Fin M)) =
              finNat M (r + 1 - k + i') := by
            apply Fin.ext; rw [hneg, finNat_val (by omega)]
          have hEq : finNat M (r + 1 - k + i') + t = a + finNat M i' := by
            dsimp [t]
            rw [← finNat_add]
            abel
          rw [hEqNeg, hEq]
          exact ha i' hi'_lt

theorem het_chessboard_even_finM
    (M : ℕ) [NeZero M] {α : Type*} (Φ : (Fin M → α) → ℝ)
    (hnonneg : ∀ u, 0 ≤ Φ u)
    (hshift : ∀ u (t : Fin M), Φ (fun k => u (k + t)) = Φ u)
    (hcs : ∀ u, Φ u ^ 2 ≤ Φ (evenCircleRefL M u) * Φ (evenCircleRefR M u))
    (u : Fin M → α) :
    Φ u ^ M ≤ ∏ k : Fin M, Φ (fun _ => u k) := by
  classical
  have hM : 0 < M := NeZero.pos M
  by_cases hM1 : M = 1
  · subst hM1
    have hu : u = fun _ => u 0 := by funext k; rw [Fin.eq_zero k]
    rw [pow_one, Fin.prod_univ_one]
    conv_lhs => rw [hu]
  · have hM2 : 2 ≤ M := by omega
    let Cset : Finset α := Finset.univ.image u
    by_cases hzero : ∃ c₀ ∈ Cset, Φ (fun _ => c₀) = 0
    · rcases hzero with ⟨c₀, hc₀_mem, hc₀⟩
      have harc_zero : ∀ d k, 1 ≤ k → k ≤ M → M - k ≤ d →
          ∀ v : Fin M → α, (∃ a : Fin M, ∀ i : ℕ, i < k → v (a + finNat M i) = c₀) →
          Φ v = 0 := by
        intro d
        induction d with
        | zero =>
          intro k hk1 hk2 hd v ⟨a, ha⟩
          have hkEq : k = M := by omega
          have hv_eq : v = fun _ => c₀ := by
            funext j
            have h1 : a + finNat M (j - a).val = j := by
              rw [show finNat M (j - a).val = j - a from Fin.ext (Nat.mod_eq_of_lt (j - a).isLt)]
              abel
            rw [← h1]
            exact ha (j - a).val (hkEq.symm ▸ (j - a).isLt)
          rw [hv_eq, hc₀]
        | succ d ih =>
          intro k hk1 hk2 hd v hv
          by_cases hkEq : k = M
          · rcases hv with ⟨a, ha⟩
            have hv_eq : v = fun _ => c₀ := by
              funext j
              have h1 : a + finNat M (j - a).val = j := by
                rw [show finNat M (j - a).val = j - a from Fin.ext (Nat.mod_eq_of_lt (j - a).isLt)]
                abel
              rw [← h1]
              exact ha (j - a).val (hkEq.symm ▸ (j - a).isLt)
            rw [hv_eq, hc₀]
          · have hklt : k < M := lt_of_le_of_ne hk2 hkEq
            obtain ⟨s, k', hk'gt, hk'le, a', ha'⟩ := evenCircle_arc_grow hM2 v c₀ k hk1 hklt hv
            let v' := fun j => v (j + s)
            have href0 : Φ (evenCircleRefL M v') = 0 :=
              ih k' (by omega) hk'le (by omega) (evenCircleRefL M v') ⟨a', ha'⟩
            have hcs' := hcs v'
            rw [href0, zero_mul, hshift v s] at hcs'
            have hv0 := hnonneg v
            nlinarith
      rcases Finset.mem_image.mp hc₀_mem with ⟨k₀, _, rfl⟩
      have hu0 : Φ u = 0 := harc_zero (M - 1) 1 (by omega) (by omega) (le_refl _) u
        ⟨k₀, fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          simp [finNat_zero]⟩
      rw [hu0, zero_pow hM.ne']
      exact Finset.prod_nonneg fun k _ => hnonneg _
    · push_neg at hzero
      let C := {c : α // c ∈ Cset}
      have hCpos : ∀ c : C, 0 < Φ (fun _ => c.1) := fun c =>
        lt_of_le_of_ne (hnonneg _) (Ne.symm (hzero c.1 c.2))
      let U := Fin M → C
      let val : U → (Fin M → α) := fun w k => (w k).1
      let Q : U → ℝ := fun w => Φ (val w) ^ M / ∏ k : Fin M, Φ (fun _ => (w k).1)
      have hQ_den_pos : ∀ w : U, 0 < ∏ k : Fin M, Φ (fun _ => (w k).1) := fun w =>
        Finset.prod_pos fun k _ => hCpos (w k)
      have hQ_nonneg : ∀ w : U, 0 ≤ Q w := fun w =>
        div_nonneg (pow_nonneg (hnonneg _) _) (hQ_den_pos w).le
      have hQ_shift : ∀ w : U, ∀ t : Fin M, Q (fun k => w (k + t)) = Q w := by
        intro w t
        dsimp [Q, val]
        rw [hshift (val w) t]
        congr 1
        refine Finset.prod_bij (fun k _ => k + t) (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ h => add_right_cancel h)
          (fun j _ => ⟨j - t, Finset.mem_univ _, by abel⟩) (fun _ _ => rfl)
      have hQ_cs : ∀ w : U, Q w ^ 2 ≤ Q (evenCircleRefL M w) * Q (evenCircleRefR M w) := by
        intro w
        have hΦ := hcs (val w)
        have hvalL : val (evenCircleRefL M w) = evenCircleRefL M (val w) := by
          funext k; dsimp [val, evenCircleRefL]; split_ifs <;> rfl
        have hvalR : val (evenCircleRefR M w) = evenCircleRefR M (val w) := by
          funext k; dsimp [val, evenCircleRefR]; split_ifs <;> rfl
        have hpow : (Φ (val w) ^ M) ^ 2 ≤
            (Φ (val (evenCircleRefL M w)) ^ M) * (Φ (val (evenCircleRefR M w)) ^ M) := by
          rw [hvalL, hvalR, ← mul_pow, ← pow_mul, mul_comm M 2, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) hΦ M
        have hden := prod_evenCircleRef_mul (fun c : C => Φ (fun _ => c.1)) w
        dsimp [Q]
        rw [div_pow, div_mul_div_comm, hden]
        exact div_le_div_of_nonneg_right hpow (sq_nonneg _)
      let u₀ : U := fun k => ⟨u k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      obtain ⟨w_max, _, hw_max⟩ := Finset.exists_max_image (Finset.univ : Finset U) Q
        ⟨u₀, Finset.mem_univ _⟩
      let Qmax : ℝ := Q w_max
      have hQmax_ge1 : 1 ≤ Qmax := by
        let wc : U := fun _ => u₀ 0
        have hQc : Q wc = 1 := by
          dsimp [Q, val, wc]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact div_self (pow_ne_zero _ (hCpos (u₀ 0)).ne')
        simpa [Qmax, hQc] using hw_max wc (Finset.mem_univ _)
      have hQmax_eq1 : ∀ d k, 1 ≤ k → k ≤ M → M - k ≤ d →
          ∀ (w : U) (c₀ : C), Q w = Qmax →
          (∃ a : Fin M, ∀ i : ℕ, i < k → w (a + finNat M i) = c₀) → Qmax = 1 := by
        intro d
        induction d with
        | zero =>
          intro k hk1 hk2 hd w c₀ hQw ⟨a, ha⟩
          have hkEq : k = M := by omega
          have hw_const : w = fun _ => c₀ := by
            funext j
            have h1 : a + finNat M (j - a).val = j := by
              rw [show finNat M (j - a).val = j - a from Fin.ext (Nat.mod_eq_of_lt (j - a).isLt)]
              abel
            rw [← h1]
            exact ha (j - a).val (hkEq.symm ▸ (j - a).isLt)
          have hQc : Q w = 1 := by
            rw [hw_const]
            dsimp [Q, val]
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact div_self (pow_ne_zero _ (hCpos c₀).ne')
          linarith
        | succ d ih =>
          intro k hk1 hk2 hd w c₀ hQw harc
          by_cases hkEq : k = M
          · rcases harc with ⟨a, ha⟩
            have hw_const : w = fun _ => c₀ := by
              funext j
              have h1 : a + finNat M (j - a).val = j := by
                rw [show finNat M (j - a).val = j - a from Fin.ext (Nat.mod_eq_of_lt (j - a).isLt)]
                abel
              rw [← h1]
              exact ha (j - a).val (hkEq.symm ▸ (j - a).isLt)
            have hQc : Q w = 1 := by
              rw [hw_const]
              dsimp [Q, val]
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact div_self (pow_ne_zero _ (hCpos c₀).ne')
            linarith
          · have hklt : k < M := lt_of_le_of_ne hk2 hkEq
            obtain ⟨s, k', hk'gt, hk'le, a', ha'⟩ := evenCircle_arc_grow hM2 w c₀ k hk1 hklt harc
            let w' : U := fun j => w (j + s)
            have hQw' : Q w' = Qmax := by rw [hQ_shift w s, hQw]
            have hcs' := hQ_cs w'
            rw [hQw'] at hcs'
            have hL_le : Q (evenCircleRefL M w') ≤ Qmax := hw_max _ (Finset.mem_univ _)
            have hR_le : Q (evenCircleRefR M w') ≤ Qmax := hw_max _ (Finset.mem_univ _)
            have hL_eq : Q (evenCircleRefL M w') = Qmax := by
              by_contra hne
              have hL_lt : Q (evenCircleRefL M w') < Qmax := lt_of_le_of_ne hL_le hne
              have hprod_lt : Q (evenCircleRefL M w') * Q (evenCircleRefR M w') < Qmax * Qmax :=
                calc
                  Q (evenCircleRefL M w') * Q (evenCircleRefR M w')
                    ≤ Q (evenCircleRefL M w') * Qmax := mul_le_mul_of_nonneg_left hR_le (hQ_nonneg _)
                  _ < Qmax * Qmax := mul_lt_mul_of_pos_right hL_lt (by linarith)
              nlinarith
            exact ih k' (by omega) hk'le (by omega) _ c₀ hL_eq ⟨a', ha'⟩
      have hQ1 : Qmax = 1 :=
        hQmax_eq1 (M - 1) 1 (by omega) (by omega) (le_refl _) w_max (w_max 0) rfl
          ⟨0, fun i hi => by
            have hi0 : i = 0 := by omega
            subst hi0
            simp [finNat_zero]⟩
      have hu_le : Q u₀ ≤ 1 := by
        calc
          Q u₀ ≤ Qmax := hw_max u₀ (Finset.mem_univ _)
          _ = 1 := hQ1
      dsimp [Q, val, u₀] at hu_le
      exact (div_le_one (hQ_den_pos u₀)).mp hu_le

end AbstractHetChessboard

section SU3SymmetriesAndEvents

private theorem su3P_class_cost_inv (U : SU3Matrix) :
    su3ClassCost U⁻¹ = su3ClassCost U := by
  unfold su3ClassCost
  have htr : ((U⁻¹).1).trace = star (U.1.trace) := by
    have hinv : (U⁻¹).1 = Matrix.conjTranspose U.1 := rfl
    rw [hinv]
    exact Matrix.trace_conjTranspose U.1
  rw [htr, Complex.star_def, Complex.conj_re]

private noncomputable def su3PHaar (L : ℕ) [NeZero L] :
    Measure (FourDimensionalGroupLinks SU3Matrix L) :=
  ((fourDimensionalNativeLinkHaar SU3Matrix L :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
    Measure (FourDimensionalGroupLinks SU3Matrix L))

private noncomputable def su3PWilsonProb (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β) :
    Measure (FourDimensionalGroupLinks SU3Matrix L) :=
  ((su3FiniteWilsonProbability L β hβ :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
    Measure (FourDimensionalGroupLinks SU3Matrix L))

private noncomputable def su3PlaqCostEvent
    (L : ℕ) (ε : ℝ) (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) : ℝ :=
  if ε ≤ su3ClassCost (fourDimensionalPlaquette links x μ ν) then 1 else 0

private theorem su3PlaqCostEvent_bounds
    (L : ℕ) (ε : ℝ) (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    0 ≤ su3PlaqCostEvent L ε x μ ν links ∧ su3PlaqCostEvent L ε x μ ν links ≤ 1 := by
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
      fourDimensionalPlaquette links x μ ν) := by
    unfold fourDimensionalPlaquette
    have heval : ∀ y ρ, Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
        links y ρ) := fun y ρ => (measurable_pi_apply ρ).comp (measurable_pi_apply y)
    exact (((heval x μ).mul (heval (fourDimensionalShift x μ) ν)).mul
      (heval (fourDimensionalShift x ν) μ).inv).mul (heval x ν).inv
  have hcost : Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      su3ClassCost (fourDimensionalPlaquette links x μ ν)) :=
    su3_class_cost_measurable.comp hplaq
  have hset : MeasurableSet
      {links : FourDimensionalGroupLinks SU3Matrix L |
        ε ≤ su3ClassCost (fourDimensionalPlaquette links x μ ν)} :=
    measurableSet_Ici.preimage hcost
  simpa [su3PlaqCostEvent] using Measurable.ite hset measurable_const measurable_const

private theorem su3PlaqCostEvent_swap_dir
    (L : ℕ) (ε : ℝ) (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3PlaqCostEvent L ε x ν μ links = su3PlaqCostEvent L ε x μ ν links := by
  dsimp [su3PlaqCostEvent]
  have hswap : fourDimensionalPlaquette links x ν μ =
      (fourDimensionalPlaquette links x μ ν)⁻¹ := by
    unfold fourDimensionalPlaquette; group
  rw [hswap, su3P_class_cost_inv]

private def su3PCoordPermLinks
    {L : ℕ} (σ : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    FourDimensionalGroupLinks SU3Matrix L :=
  fun x μ => links (σ (x, μ)).1 (σ (x, μ)).2

private noncomputable def su3PCoordPermEquiv
    (L : ℕ) (σ : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4)) :
    FourDimensionalGroupLinks SU3Matrix L ≃ᵐ FourDimensionalGroupLinks SU3Matrix L where
  toFun := su3PCoordPermLinks σ
  invFun := su3PCoordPermLinks σ.symm
  left_inv links := by funext x μ; simp [su3PCoordPermLinks]
  right_inv links := by funext x μ; simp [su3PCoordPermLinks]
  measurable_toFun := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact (measurable_pi_apply (σ (x, μ)).2).comp (measurable_pi_apply (σ (x, μ)).1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact (measurable_pi_apply (σ.symm (x, μ)).2).comp (measurable_pi_apply (σ.symm (x, μ)).1)

private theorem su3P_coordPermEquiv_apply
    {L : ℕ} (σ : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3PCoordPermEquiv L σ links x μ = links (σ (x, μ)).1 (σ (x, μ)).2 := rfl

private theorem su3P_haar_coordPerm_measurePreserving
    (L : ℕ) [NeZero L]
    (σ : (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4)) :
    MeasurePreserving (su3PCoordPermEquiv L σ) (su3PHaar L) (su3PHaar L) := by
  change MeasurePreserving (su3PCoordPermLinks σ) (su3PHaar L) (su3PHaar L)
  dsimp [su3PHaar]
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
    { toFun := fun f q => f (σ q)
      invFun := fun f q => f (σ.symm q)
      left_inv := fun f => by funext q; simp
      right_inv := fun f => by funext q; simp
      measurable_toFun := measurable_pi_lambda _ fun q => measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun q => measurable_pi_apply _ }
  have hePerm : MeasurePreserving ePerm
      (Measure.pi (fun _ : Coord => h)) (Measure.pi (fun _ : Coord => h)) := by
    have hfun : (⇑ePerm : (Coord → SU3Matrix) → (Coord → SU3Matrix)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Coord => SU3Matrix) σ.symm) := by
      funext f q
      simp only [ePerm, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
        Equiv.piCongrLeft_apply, Equiv.symm_symm, eq_rec_constant]
      rfl
    exact hfun ▸ measurePreserving_piCongrLeft (fun _ => h) σ.symm
  have hcomp : (su3PCoordPermLinks σ : FourDimensionalGroupLinks SU3Matrix L →
      FourDimensionalGroupLinks SU3Matrix L) = eFlat.symm ∘ ePerm ∘ eFlat := by
    funext links x μ
    simp only [Function.comp_apply, eFlat, MeasurableEquiv.symm_symm]
    rw [MeasurableEquiv.curry_apply]
    rfl
  rw [hcomp]
  exact heFlat.symm.comp (hePerm.comp heFlat)

private theorem su3P_wilson_expectation_invariant
    (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (T : FourDimensionalGroupLinks SU3Matrix L ≃ᵐ FourDimensionalGroupLinks SU3Matrix L)
    (hHaar : MeasurePreserving T (su3PHaar L) (su3PHaar L))
    (hAct : ∀ links, fourDimensionalClassAction L su3ClassCost (T links) β =
      fourDimensionalClassAction L su3ClassCost links β)
    (f : FourDimensionalGroupLinks SU3Matrix L → ℝ) :
    (∫ links, f (T links) ∂su3PWilsonProb L β hβ) =
      ∫ links, f links ∂su3PWilsonProb L β hβ := by
  have htilted (g : FourDimensionalGroupLinks SU3Matrix L → ℝ) :
      (∫ links, g links ∂su3PWilsonProb L β hβ) =
        (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β)) * g links
          ∂su3PHaar L) /
          (∫ links, Real.exp (-(fourDimensionalClassAction L su3ClassCost links β))
            ∂su3PHaar L) := by
    change (∫ links, g links
      ∂((su3PHaar L).tilted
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

private def su3PSiteTranslateEquiv (L : ℕ) (a : FourDimensionalTorusSite L) :
    (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4) :=
  Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 4))

private theorem su3P_siteTranslateEquiv_apply
    {L : ℕ} (a : FourDimensionalTorusSite L) (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3PSiteTranslateEquiv L a (x, μ) = (x + a, μ) := rfl

private theorem su3P_shift_add_right
    {L : ℕ} (x a : FourDimensionalTorusSite L) (ρ : Fin 4) :
    fourDimensionalShift (x + a) ρ = fourDimensionalShift x ρ + a := by
  ext α
  by_cases hα : α = ρ
  · subst hα; simp [fourDimensionalShift]; abel
  · simp [fourDimensionalShift, hα]

private theorem su3P_plaquette_siteTranslate
    {L : ℕ} (a : FourDimensionalTorusSite L)
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette (su3PCoordPermEquiv L (su3PSiteTranslateEquiv L a) links) x μ ν =
      fourDimensionalPlaquette links (x + a) μ ν := by
  unfold fourDimensionalPlaquette
  simp only [su3P_coordPermEquiv_apply, su3P_siteTranslateEquiv_apply]
  rw [su3P_shift_add_right x a μ, su3P_shift_add_right x a ν]

private theorem su3PlaqCostEvent_siteTranslate
    (L : ℕ) (ε : ℝ) (a : FourDimensionalTorusSite L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3PlaqCostEvent L ε x μ ν (su3PCoordPermEquiv L (su3PSiteTranslateEquiv L a) links) =
      su3PlaqCostEvent L ε (x + a) μ ν links := by
  simp only [su3PlaqCostEvent, su3P_plaquette_siteTranslate]

private theorem su3P_action_siteTranslate_invariant
    (L : ℕ) [NeZero L] (a : FourDimensionalTorusSite L) (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    fourDimensionalClassAction L su3ClassCost
      (su3PCoordPermEquiv L (su3PSiteTranslateEquiv L a) links) β =
      fourDimensionalClassAction L su3ClassCost links β := by
  unfold fourDimensionalClassAction
  refine congrArg (β * ·) ?_
  refine Finset.sum_bij (fun p _ => (p.1 + a, p.2))
    (fun p hp => by
      simp only [fourDimensionalPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp)
    (fun p₁ _ p₂ _ h => by
      have hf := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      exact Prod.ext (add_right_cancel hf) hs)
    (fun q hq => ⟨(q.1 - a, q.2), by
      simp only [fourDimensionalPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq, Prod.ext (sub_add_cancel _ _) rfl⟩)
    (fun p _ => congrArg su3ClassCost (su3P_plaquette_siteTranslate a links p.1 p.2.1 p.2.2))

private def su3PAxisSiteMap (L : ℕ) (π : Equiv.Perm (Fin 4))
    (x : FourDimensionalTorusSite L) : FourDimensionalTorusSite L :=
  fun α => x (π.symm α)

private def su3PAxisCoordEquiv (L : ℕ) (π : Equiv.Perm (Fin 4)) :
    (FourDimensionalTorusSite L × Fin 4) ≃ (FourDimensionalTorusSite L × Fin 4) :=
  Equiv.prodCongr
    { toFun := su3PAxisSiteMap L π
      invFun := fun x α => x (π α)
      left_inv := fun x => by funext α; simp [su3PAxisSiteMap]
      right_inv := fun x => by funext α; simp [su3PAxisSiteMap] }
    π

private theorem su3P_axisCoordEquiv_apply
    {L : ℕ} (π : Equiv.Perm (Fin 4)) (x : FourDimensionalTorusSite L) (μ : Fin 4) :
    su3PAxisCoordEquiv L π (x, μ) = (su3PAxisSiteMap L π x, π μ) := rfl

private theorem su3P_plaquette_axisPerm
    {L : ℕ} (π : Equiv.Perm (Fin 4))
    (links : FourDimensionalGroupLinks SU3Matrix L)
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4) :
    fourDimensionalPlaquette (su3PCoordPermEquiv L (su3PAxisCoordEquiv L π) links) x μ ν =
      fourDimensionalPlaquette links (su3PAxisSiteMap L π x) (π μ) (π ν) := by
  have hshift : ∀ y ρ, su3PAxisSiteMap L π (fourDimensionalShift y ρ) =
      fourDimensionalShift (su3PAxisSiteMap L π y) (π ρ) := by
    intro y ρ
    ext α
    dsimp [su3PAxisSiteMap, fourDimensionalShift]
    by_cases hα : α = π ρ
    · subst hα
      rw [π.symm_apply_apply, Function.update_self, Function.update_self]
    · have hne : π.symm α ≠ ρ := fun h => hα (by simpa using congrArg π h)
      rw [Function.update_of_ne hne, Function.update_of_ne hα]
      rfl
  unfold fourDimensionalPlaquette
  simp only [su3P_coordPermEquiv_apply, su3P_axisCoordEquiv_apply]
  rw [hshift x μ, hshift x ν]

private theorem su3PlaqCostEvent_axisPerm
    (L : ℕ) (ε : ℝ) (π : Equiv.Perm (Fin 4))
    (x : FourDimensionalTorusSite L) (μ ν : Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    su3PlaqCostEvent L ε x μ ν (su3PCoordPermEquiv L (su3PAxisCoordEquiv L π) links) =
      su3PlaqCostEvent L ε (su3PAxisSiteMap L π x) (π μ) (π ν) links := by
  simp only [su3PlaqCostEvent, su3P_plaquette_axisPerm]

private theorem su3P_action_axisPerm_invariant
    (L : ℕ) [NeZero L] (π : Equiv.Perm (Fin 4)) (β : ℝ)
    (links : FourDimensionalGroupLinks SU3Matrix L) :
    fourDimensionalClassAction L su3ClassCost
      (su3PCoordPermEquiv L (su3PAxisCoordEquiv L π) links) β =
      fourDimensionalClassAction L su3ClassCost links β := by
  unfold fourDimensionalClassAction
  refine congrArg (β * ·) ?_
  refine Finset.sum_bij'
    (fun p _ =>
      (su3PAxisSiteMap L π p.1,
        if π p.2.1 < π p.2.2 then (π p.2.1, π p.2.2) else (π p.2.2, π p.2.1)))
    (fun q _ =>
      ((fun α => q.1 (π α)),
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
    refine Prod.ext (by ext α; simp [su3PAxisSiteMap]) ?_
    by_cases h : π p.2.1 < π p.2.2 <;> simp [h, hμν, not_lt_of_gt]
  · intro q hq
    have hαβ : q.2.1 < q.2.2 := (Finset.mem_filter.mp hq).2
    refine Prod.ext (by ext α; simp [su3PAxisSiteMap]) ?_
    by_cases h : π.symm q.2.1 < π.symm q.2.2 <;> simp [h, hαβ, not_lt_of_gt]
  · intro p _
    rw [su3P_plaquette_axisPerm]
    dsimp only
    split_ifs with h
    · rfl
    · have hswap : fourDimensionalPlaquette links (su3PAxisSiteMap L π p.1) (π p.2.2) (π p.2.1) =
          (fourDimensionalPlaquette links (su3PAxisSiteMap L π p.1) (π p.2.1) (π p.2.2))⁻¹ := by
        unfold fourDimensionalPlaquette; group
      rw [hswap, su3P_class_cost_inv]

private theorem su3P_pos_half_observable_cauchy_schwarz
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β)
    (F G : SU3PosHalfObservable M) :
    (∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂su3PWilsonProb (2 * M) β hβ) ^ 2 ≤
      (∫ links, F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
        ∂su3PWilsonProb (2 * M) β hβ) *
      (∫ links, G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
        ∂su3PWilsonProb (2 * M) β hβ) := by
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

private theorem su3P_plaquette_posOrBdry_depends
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

private noncomputable def su3P_plaqCostProd
    (M : ℕ) [NeZero M] (ε : ℝ) {ι : Type*}
    (S : Finset ι) (toPlaq : ι → FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  ∏ p ∈ S, su3PlaqCostEvent (2 * M) ε (toPlaq p).1 (toPlaq p).2.1 (toPlaq p).2.2 links

private noncomputable def su3P_plaqCostProdPosObs
    (M : ℕ) [NeZero M] (ε : ℝ) {ι : Type*}
    (S : Finset ι) (toPlaq : ι → FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)
    (hpos : ∀ p ∈ S, (toPlaq p).2.1 < (toPlaq p).2.2 ∧
      (isSU3PosPlaquette M (toPlaq p) ∨ isSU3BdryPlaquette M (toPlaq p))) :
    SU3PosHalfObservable M where
  toFun := su3P_plaqCostProd M ε S toPlaq
  measurable := by
    unfold su3P_plaqCostProd
    exact Finset.measurable_prod S fun p _ => su3PlaqCostEvent_measurable _ _ _ _ _
  bounded := ⟨1, fun links => by
    dsimp [su3P_plaqCostProd]
    have h0 : 0 ≤ ∏ p ∈ S, su3PlaqCostEvent (2 * M) ε
        (toPlaq p).1 (toPlaq p).2.1 (toPlaq p).2.2 links :=
      Finset.prod_nonneg fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
    have h1 : (∏ p ∈ S, su3PlaqCostEvent (2 * M) ε
        (toPlaq p).1 (toPlaq p).2.1 (toPlaq p).2.2 links) ≤ 1 :=
      Finset.prod_le_one (fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1)
        (fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).2)
    rw [abs_of_nonneg h0]
    exact h1⟩
  supported := fun l₁ l₂ hEq => by
    dsimp [su3P_plaqCostProd]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hlt, hpb⟩ := hpos p hp
    simp only [su3PlaqCostEvent, su3P_plaquette_posOrBdry_depends M hEq hlt hpb]

end SU3SymmetriesAndEvents

section HetAxisReplication

private def shiftSite0 (L : ℕ) (a : ZMod L) : FourDimensionalTorusSite L :=
  fun α => if α = 0 then a else 0

private noncomputable def slice01Set
    (M : ℕ) [NeZero M] (ε : ℝ)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (j : ZMod (2 * M))
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  ∏ p ∈ T, su3PlaqCostEvent (2 * M) ε
    (fun α => if α = 0 then j else if α = 1 then p.1 else if α = 2 then p.2.1 else p.2.2)
    0 1 links

private theorem slice01Set_translate0
    (M : ℕ) [NeZero M] (ε : ℝ)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (a j : ZMod (2 * M))
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    slice01Set M ε T j
        (su3PCoordPermEquiv (2 * M) (su3PSiteTranslateEquiv (2 * M) (shiftSite0 (2 * M) a)) links) =
      slice01Set M ε T (j + a) links := by
  dsimp [slice01Set]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [su3PlaqCostEvent_siteTranslate]
  congr 2
  ext α
  fin_cases α <;> simp [shiftSite0]

private theorem slice01Set_timeReflect
    (M : ℕ) [NeZero M] (ε : ℝ)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (j : ZMod (2 * M))
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    slice01Set M ε T j (su3SiteTimeReflectLinks (2 * M) links) =
      slice01Set M ε T (-1 - j) links := by
  dsimp [slice01Set]
  refine Finset.prod_congr rfl fun p _ => ?_
  dsimp [su3PlaqCostEvent]
  have htr := su3_plaquette_cost_timeReflect_temporal (2 * M) links
    (fun α => if α = 0 then j else if α = 1 then p.1 else if α = 2 then p.2.1 else p.2.2)
    (by decide : (1 : Fin 4) ≠ 0)
  have href :
      (fun α : Fin 4 =>
        if α = 0 then su3SiteTimeReflectSite (2 * M)
          (fun α => if α = 0 then j else if α = 1 then p.1 else if α = 2 then p.2.1 else p.2.2) 0 - 1
        else (fun α => if α = 0 then j else if α = 1 then p.1 else if α = 2 then p.2.1 else p.2.2) α) =
      (fun α : Fin 4 => if α = 0 then (-1 - j) else if α = 1 then p.1
        else if α = 2 then p.2.1 else p.2.2) := by
    ext α
    fin_cases α <;> simp [su3SiteTimeReflectSite, sub_eq_add_neg, add_comm]
  have hfn :
      Function.update
          (fun α => if α = 0 then j else if α = 1 then p.1 else if α = 2 then p.2.1 else p.2.2) 0
          (-(if (0 : Fin 4) = 0 then j else if (0 : Fin 4) = 1 then p.1 else if (0 : Fin 4) = 2 then p.2.1 else p.2.2) - 1) =
        (fun α : Fin 4 => if α = 0 then (-1 - j) else if α = 1 then p.1
          else if α = 2 then p.2.1 else p.2.2) := by
    ext α
    fin_cases α <;> simp [sub_eq_add_neg, add_comm]
  rw [hfn] at htr
  simpa using congrArg (fun x => if ε ≤ x then (1 : ℝ) else 0) htr

private theorem slice01Set_bounds
    (M : ℕ) [NeZero M] (ε : ℝ)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (j : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    0 ≤ slice01Set M ε T j links ∧ slice01Set M ε T j links ≤ 1 := by
  dsimp [slice01Set]
  exact ⟨Finset.prod_nonneg fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1,
    Finset.prod_le_one (fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1)
      (fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).2)⟩

private noncomputable def temporalSlicePhi
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    (u : ZMod (2 * M) → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))) : ℝ :=
  ∫ links, (∏ j : ZMod (2 * M), slice01Set M ε (u j) j links)
    ∂su3PWilsonProb (2 * M) β hβ

private theorem su3_het_temporal_shift
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    (u : ZMod (2 * M) → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (a : ZMod (2 * M)) :
    temporalSlicePhi M β hβ ε (fun j => u (j + a)) = temporalSlicePhi M β hβ ε u := by
  let eTrans := su3PCoordPermEquiv (2 * M)
    (su3PSiteTranslateEquiv (2 * M) (shiftSite0 (2 * M) a))
  have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ eTrans
    (su3P_haar_coordPerm_measurePreserving (2 * M) _)
    (su3P_action_siteTranslate_invariant (2 * M) _ β)
    (fun links => ∏ j : ZMod (2 * M), slice01Set M ε (u (j + a)) j links)
  dsimp [temporalSlicePhi]
  rw [← hinv]
  refine integral_congr_ae (ae_of_all _ fun links => ?_)
  dsimp only
  refine Finset.prod_bij (fun j _ => j + a) (fun _ _ => Finset.mem_univ _)
    (fun j₁ _ j₂ _ h => add_right_cancel h)
    (fun k _ => ⟨k - a, Finset.mem_univ _, by ring⟩) (fun j _ => ?_)
  exact slice01Set_translate0 M ε (u (j + a)) a j links

private theorem su3_het_temporal_cs
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    (u : ZMod (2 * M) → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))) :
    temporalSlicePhi M β hβ ε u ^ 2 ≤
      temporalSlicePhi M β hβ ε (circleRefL M u) * temporalSlicePhi M β hβ ε (circleRefR M u) := by
  let α := Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))
  let S_L : Finset (ZMod (2 * M)) := Finset.univ.filter (fun j : ZMod (2 * M) => j.val < M)
  let S_R : Finset (ZMod (2 * M)) := Finset.univ.filter (fun j : ZMod (2 * M) => M ≤ j.val)
  have hdisj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : S_L ∪ S_R = Finset.univ := by
    ext j
    simp only [Finset.mem_union, S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hswap : ∀ j : ZMod (2 * M), j ∈ S_L ↔ (-1 - j : ZMod (2 * M)) ∈ S_R := by
    intro j
    simp only [S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and, zmod_neg_one_sub_val]
    have hj : j.val < 2 * M := ZMod.val_lt j
    omega
  let SigmaL := Σ j : ZMod (2 * M), ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)
  let mkObs (w : ZMod (2 * M) → α) : SU3PosHalfObservable M :=
    su3P_plaqCostProdPosObs M ε (S_L.sigma w)
      (fun x => (fun γ => if γ = 0 then x.1 else if γ = 1 then x.2.1
        else if γ = 2 then x.2.2.1 else x.2.2.2, 0, 1))
      (fun x hx => by
        have hj : x.1.val < M := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
        refine ⟨show (0 : Fin 4) < 1 by decide, Or.inl (Or.inl ⟨rfl, ?_⟩)⟩
        simpa using hj)
  have hmk_eval : ∀ w links, (mkObs w).toFun links =
      ∏ j ∈ S_L, slice01Set M ε (w j) j links := by
    intro w links
    dsimp [mkObs, su3P_plaqCostProdPosObs, su3P_plaqCostProd, slice01Set]
    exact Finset.prod_sigma S_L w _
  let F : SU3PosHalfObservable M := mkObs u
  let G : SU3PosHalfObservable M := mkObs (fun j => u (-1 - j))
  have hcs_fg := su3P_pos_half_observable_cauchy_schwarz M β hβ F G
  have hjoin : ∀ (w₁ w₂ : ZMod (2 * M) → α) links,
      ((mkObs w₁).toFun links) * ((mkObs w₂).toFun (su3SiteTimeReflectLinks (2 * M) links)) =
        ∏ j : ZMod (2 * M), slice01Set M ε (if j.val < M then w₁ j else w₂ (-1 - j)) j links := by
    intro w₁ w₂ links
    rw [hmk_eval w₁ links, hmk_eval w₂ _]
    rw [← hunion, Finset.prod_union hdisj]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hlt : j.val < M := (Finset.mem_filter.mp hj).2
      simp [hlt]
    · refine Finset.prod_bij (fun j _ => (-1 - j : ZMod (2 * M)))
        (fun j hj => (hswap j).mp hj)
        (fun j₁ _ j₂ _ h => by
          calc
            j₁ = (-1 - (-1 - j₁) : ZMod (2 * M)) := by abel
            _ = -1 - (-1 - j₂) := congrArg (fun z : ZMod (2 * M) => -1 - z) h
            _ = j₂ := by abel)
        (fun j hj => ⟨-1 - j, by
          have hjR : M ≤ j.val := (Finset.mem_filter.mp hj).2
          simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and, zmod_neg_one_sub_val]
          have hv : j.val < 2 * M := ZMod.val_lt j
          omega, by ring⟩)
        (fun j hj => by
          have hnot : ¬ (-1 - j : ZMod (2 * M)).val < M := by
            have hmem := (hswap j).mp hj
            have hm : M ≤ (-1 - j : ZMod (2 * M)).val := (Finset.mem_filter.mp hmem).2
            omega
          rw [slice01Set_timeReflect]
          simp [hnot])
  have hLHS : (∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂su3PWilsonProb (2 * M) β hβ) = temporalSlicePhi M β hβ ε u := by
    dsimp [temporalSlicePhi, F, G]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    rw [hjoin u (fun j => u (-1 - j)) links]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hFnorm : (∫ links, F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂su3PWilsonProb (2 * M) β hβ) = temporalSlicePhi M β hβ ε (circleRefL M u) := by
    dsimp [temporalSlicePhi, F]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    rw [hjoin u u links]
    dsimp [circleRefL]
  have hGnorm : (∫ links, G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂su3PWilsonProb (2 * M) β hβ) = temporalSlicePhi M β hβ ε (circleRefR M u) := by
    dsimp [temporalSlicePhi, G]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    rw [hjoin (fun j => u (-1 - j)) (fun j => u (-1 - j)) links]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [circleRefR]
    split_ifs <;> simp
  rw [hLHS, hFnorm, hGnorm] at hcs_fg
  exact hcs_fg

private theorem su3_het_replicate_axis0_temporal
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    (B : ZMod (2 * M) → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))) :
    (∫ links, (∏ j : ZMod (2 * M), slice01Set M ε (B j) j links)
        ∂su3PWilsonProb (2 * M) β hβ) ^ (2 * M) ≤
      ∏ j₀ : ZMod (2 * M),
        ∫ links, (∏ j : ZMod (2 * M), slice01Set M ε (B j₀) j links)
          ∂su3PWilsonProb (2 * M) β hβ := by
  exact het_chessboard_full_circle M (temporalSlicePhi M β hβ ε)
    (fun u => MeasureTheory.integral_nonneg fun links =>
      Finset.prod_nonneg fun j _ => (slice01Set_bounds M ε (u j) j links).1)
    (su3_het_temporal_shift M β hβ ε)
    (su3_het_temporal_cs M β hβ ε)
    B

private noncomputable def sliceSpatialSet
    (M : ℕ) [NeZero M] (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (k : ZMod (2 * M))
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  ∏ p ∈ T, su3PlaqCostEvent (2 * M) ε
    (fun α => if α = 0 then k else if α = 1 then p.1 else if α = 2 then p.2.1 else p.2.2)
    μ₀ ν₀ links

private theorem sliceSpatialSet_translate0
    (M : ℕ) [NeZero M] (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (a k : ZMod (2 * M))
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    sliceSpatialSet M ε μ₀ ν₀ T k
        (su3PCoordPermEquiv (2 * M) (su3PSiteTranslateEquiv (2 * M) (shiftSite0 (2 * M) a)) links) =
      sliceSpatialSet M ε μ₀ ν₀ T (k + a) links := by
  dsimp [sliceSpatialSet]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [su3PlaqCostEvent_siteTranslate]
  congr 2
  ext α
  fin_cases α <;> simp [shiftSite0]

private theorem sliceSpatialSet_timeReflect
    (M : ℕ) [NeZero M] (ε : ℝ) {μ₀ ν₀ : Fin 4} (hμ₀ : μ₀ ≠ 0) (hν₀ : ν₀ ≠ 0)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (k : ZMod (2 * M))
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    sliceSpatialSet M ε μ₀ ν₀ T k (su3SiteTimeReflectLinks (2 * M) links) =
      sliceSpatialSet M ε μ₀ ν₀ T (-k) links := by
  dsimp [sliceSpatialSet]
  refine Finset.prod_congr rfl fun p _ => ?_
  dsimp [su3PlaqCostEvent]
  have htr := su3_plaquette_cost_timeReflect_spatial (2 * M) links
    (fun α => if α = 0 then k else if α = 1 then p.1 else if α = 2 then p.2.1 else p.2.2)
    hμ₀ hν₀
  have href :
      su3SiteTimeReflectSite (2 * M)
          (fun α => if α = 0 then k else if α = 1 then p.1 else if α = 2 then p.2.1 else p.2.2) =
      (fun α : Fin 4 => if α = 0 then (-k) else if α = 1 then p.1
        else if α = 2 then p.2.1 else p.2.2) := by
    ext α
    fin_cases α <;> simp [su3SiteTimeReflectSite]
  rw [href] at htr
  simpa using congrArg (fun x => if ε ≤ x then (1 : ℝ) else 0) htr

private theorem sliceSpatialSet_bounds
    (M : ℕ) [NeZero M] (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    0 ≤ sliceSpatialSet M ε μ₀ ν₀ T k links ∧ sliceSpatialSet M ε μ₀ ν₀ T k links ≤ 1 := by
  dsimp [sliceSpatialSet]
  exact ⟨Finset.prod_nonneg fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1,
    Finset.prod_le_one (fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1)
      (fun p _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).2)⟩

private theorem sliceSpatialSet_idem
    (M : ℕ) [NeZero M] (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (T : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (k : ZMod (2 * M)) (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) :
    sliceSpatialSet M ε μ₀ ν₀ T k links * sliceSpatialSet M ε μ₀ ν₀ T k links =
      sliceSpatialSet M ε μ₀ ν₀ T k links := by
  dsimp [sliceSpatialSet]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => su3PlaqCostEvent_idem _ _ _ _ _ _

private theorem prod_mul_prod_eq_union_idem {ι : Type*} [DecidableEq ι]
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
    _ = (∏ x ∈ S₁ \ S₂, f x) * ((∏ x ∈ S₁ ∩ S₂, (f x * f x)) * (∏ x ∈ S₂ \ S₁, f x)) := by
          rw [Finset.prod_mul_distrib]; ring
    _ = (∏ x ∈ S₁ \ S₂, f x) * ((∏ x ∈ S₁ ∩ S₂, f x) * (∏ x ∈ S₂ \ S₁, f x)) := by
          simp_rw [hf]
    _ = ∏ x ∈ S₁ ∪ S₂, f x := by
          rw [hU, Finset.prod_union hdU, Finset.prod_union hd2]

private noncomputable def evenSpatialSlicePhi
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (u : Fin M → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))) : ℝ :=
  ∫ links, (∏ k : Fin M, sliceSpatialSet M ε μ₀ ν₀ (u k) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
    ∂su3PWilsonProb (2 * M) β hβ

private theorem su3_het_even_spatial_shift
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ) (μ₀ ν₀ : Fin 4)
    (u : Fin M → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)))
    (t : Fin M) :
    evenSpatialSlicePhi M β hβ ε μ₀ ν₀ (fun k => u (k + t)) =
      evenSpatialSlicePhi M β hβ ε μ₀ ν₀ u := by
  let aShift : ZMod (2 * M) := ((2 * t.val : ℕ) : ZMod (2 * M))
  let eTrans := su3PCoordPermEquiv (2 * M)
    (su3PSiteTranslateEquiv (2 * M) (shiftSite0 (2 * M) aShift))
  have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ eTrans
    (su3P_haar_coordPerm_measurePreserving (2 * M) _)
    (su3P_action_siteTranslate_invariant (2 * M) _ β)
    (fun links => ∏ k : Fin M,
      sliceSpatialSet M ε μ₀ ν₀ (u (k + t)) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
  dsimp [evenSpatialSlicePhi]
  rw [← hinv]
  refine integral_congr_ae (ae_of_all _ fun links => ?_)
  dsimp only
  refine Finset.prod_bij (fun k _ => k + t) (fun _ _ => Finset.mem_univ _)
    (fun k₁ _ k₂ _ h => add_right_cancel h)
    (fun k _ => ⟨k - t, Finset.mem_univ _, by abel⟩) (fun k _ => ?_)
  rw [sliceSpatialSet_translate0]
  refine congrArg (fun z => sliceSpatialSet M ε μ₀ ν₀ (u (k + t)) z links) ?_
  dsimp [aShift]
  have hmod : (k + t).val = (k.val + t.val) % M := by simp [Fin.val_add]
  rw [hmod]
  have hdiv := Nat.div_add_mod (k.val + t.val) M
  have hadd2 : 2 * (k.val + t.val) = 2 * M * ((k.val + t.val) / M) + 2 * ((k.val + t.val) % M) := by
    nlinarith [hdiv]
  have hcast : ((2 * (k.val + t.val) : ℕ) : ZMod (2 * M)) =
      ((2 * ((k.val + t.val) % M) : ℕ) : ZMod (2 * M)) := by
    have := congrArg (Nat.cast (R := ZMod (2 * M))) hadd2
    rw [Nat.cast_add, Nat.cast_mul (2 * M), ZMod.natCast_self, zero_mul, zero_add] at this
    exact this
  calc
    ((2 * k.val : ℕ) : ZMod (2 * M)) + ((2 * t.val : ℕ) : ZMod (2 * M))
      = ((2 * (k.val + t.val) : ℕ) : ZMod (2 * M)) := by push_cast; ring
    _ = ((2 * ((k.val + t.val) % M) : ℕ) : ZMod (2 * M)) := hcast

private theorem su3_het_even_spatial_cs
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    {μ₀ ν₀ : Fin 4} (hμ₀ : μ₀ ≠ 0) (hν₀ : ν₀ ≠ 0) (hμν : μ₀ < ν₀)
    (u : Fin M → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))) :
    evenSpatialSlicePhi M β hβ ε μ₀ ν₀ u ^ 2 ≤
      evenSpatialSlicePhi M β hβ ε μ₀ ν₀ (evenCircleRefL M u) *
        evenSpatialSlicePhi M β hβ ε μ₀ ν₀ (evenCircleRefR M u) := by
  have hM : 0 < M := NeZero.pos M
  let α := Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))
  let eShift1 := su3PCoordPermEquiv (2 * M)
    (su3PSiteTranslateEquiv (2 * M) (shiftSite0 (2 * M) 1))
  have hΦ_odd : ∀ w : Fin M → α,
      evenSpatialSlicePhi M β hβ ε μ₀ ν₀ w = ∫ links, (∏ k : Fin M,
        sliceSpatialSet M ε μ₀ ν₀ (w k) ((2 * k.val + 1 : ℕ) : ZMod (2 * M)) links)
        ∂su3PWilsonProb (2 * M) β hβ := by
    intro w
    have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ eShift1
      (su3P_haar_coordPerm_measurePreserving (2 * M) _)
      (su3P_action_siteTranslate_invariant (2 * M) _ β)
      (fun links => ∏ k : Fin M,
        sliceSpatialSet M ε μ₀ ν₀ (w k) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
    dsimp [evenSpatialSlicePhi]
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [eShift1]
    rw [sliceSpatialSet_translate0]
    refine congrArg (fun z => sliceSpatialSet M ε μ₀ ν₀ (w k) z links) ?_
    push_cast; ring
  let I_left : Finset (Fin M) := Finset.univ.filter (fun k : Fin M => k.val < (M + 1) / 2)
  let mkObs (w : Fin M → α) : SU3PosHalfObservable M :=
    su3P_plaqCostProdPosObs M ε (I_left.sigma w)
      (fun x => (fun γ => if γ = 0 then ((2 * x.1.val + 1 : ℕ) : ZMod (2 * M))
        else if γ = 1 then x.2.1 else if γ = 2 then x.2.2.1 else x.2.2.2, μ₀, ν₀))
      (fun x hx => by
        have hk_lt : x.1.val < (M + 1) / 2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
        have hkM : 2 * x.1.val + 1 ≤ M := by omega
        have hk2M : 2 * x.1.val + 1 < 2 * M := by omega
        refine ⟨hμν, ?_⟩
        by_cases hkEq : 2 * x.1.val + 1 = M
        · refine Or.inr ⟨hμ₀, Or.inr ?_⟩
          dsimp only; simp only [↓reduceIte, hkEq]
        · refine Or.inl (Or.inr ⟨hμ₀, ?_, ?_⟩)
          · dsimp only; simp only [↓reduceIte, ZMod.val_natCast_of_lt hk2M]; omega
          · dsimp only; simp only [↓reduceIte, ZMod.val_natCast_of_lt hk2M]; omega)
  have hmk_eval : ∀ w links, (mkObs w).toFun links =
      ∏ k ∈ I_left, sliceSpatialSet M ε μ₀ ν₀ (w k) ((2 * k.val + 1 : ℕ) : ZMod (2 * M)) links := by
    intro w links
    dsimp [mkObs, su3P_plaqCostProdPosObs, su3P_plaqCostProd, sliceSpatialSet]
    exact Finset.prod_sigma I_left w _
  let F : SU3PosHalfObservable M := mkObs u
  let G : SU3PosHalfObservable M := mkObs (fun k => u (-1 - k))
  have hcs_fg := su3P_pos_half_observable_cauchy_schwarz M β hβ F G
  have hneg_odd : ∀ k : Fin M,
      -((2 * k.val + 1 : ℕ) : ZMod (2 * M)) = ((2 * (-1 - k).val + 1 : ℕ) : ZMod (2 * M)) := by
    intro k
    rw [fin_neg_one_sub_val]
    have hk : k.val < M := k.isLt
    have hadd : (2 * k.val + 1) + (2 * (M - 1 - k.val) + 1) = 2 * M := by omega
    have hsum : ((2 * k.val + 1 : ℕ) : ZMod (2 * M)) +
        ((2 * (M - 1 - k.val) + 1 : ℕ) : ZMod (2 * M)) = 0 := by
      have := congrArg (Nat.cast (R := ZMod (2 * M))) hadd
      simpa [Nat.cast_add, ZMod.natCast_self] using this
    exact neg_eq_iff_add_eq_zero.mpr hsum
  have hjoin : ∀ (w₁ w₂ : Fin M → α) links,
      (∀ k : Fin M, k ∈ I_left → (-1 - k) ∈ I_left → w₁ k = w₂ k) →
      ((mkObs w₁).toFun links) * ((mkObs w₂).toFun (su3SiteTimeReflectLinks (2 * M) links)) =
        ∏ k : Fin M,
          sliceSpatialSet M ε μ₀ ν₀ (if k.val < (M + 1) / 2 then w₁ k else w₂ (-1 - k))
            ((2 * k.val + 1 : ℕ) : ZMod (2 * M)) links := by
    intro w₁ w₂ links hbdry
    rw [hmk_eval w₁ links, hmk_eval w₂ _]
    let f : Fin M → ℝ := fun k =>
      sliceSpatialSet M ε μ₀ ν₀ (if k.val < (M + 1) / 2 then w₁ k else w₂ (-1 - k))
        ((2 * k.val + 1 : ℕ) : ZMod (2 * M)) links
    have hf1 : (∏ k ∈ I_left, sliceSpatialSet M ε μ₀ ν₀ (w₁ k)
        ((2 * k.val + 1 : ℕ) : ZMod (2 * M)) links) = ∏ k ∈ I_left, f k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hlt : k.val < (M + 1) / 2 := (Finset.mem_filter.mp hk).2
      simp [f, hlt]
    let I_right : Finset (Fin M) := I_left.image (fun k : Fin M => -1 - k)
    have hf2 : (∏ k ∈ I_left, sliceSpatialSet M ε μ₀ ν₀ (w₂ k)
        ((2 * k.val + 1 : ℕ) : ZMod (2 * M)) (su3SiteTimeReflectLinks (2 * M) links)) =
        ∏ k ∈ I_right, f k := by
      refine Finset.prod_bij (fun k _ => (-1 - k : Fin M))
        (fun k hk => Finset.mem_image_of_mem _ hk)
        (fun k₁ _ k₂ _ h => by
          calc
            k₁ = (-1 - (-1 - k₁) : Fin M) := by abel
            _ = -1 - (-1 - k₂) := congrArg (fun z : Fin M => -1 - z) h
            _ = k₂ := by abel)
        (fun j hj => by
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          exact ⟨k, hk, rfl⟩)
        (fun k hk => ?_)
      rw [sliceSpatialSet_timeReflect M ε hμ₀ hν₀, hneg_odd k]
      dsimp [f]
      have hk_lt : k.val < (M + 1) / 2 := (Finset.mem_filter.mp hk).2
      by_cases hneg_lt : (-1 - k : Fin M).val < (M + 1) / 2
      · rw [if_pos hneg_lt]
        rw [fin_neg_one_sub_val] at hneg_lt
        have hkEq : (-1 - k : Fin M) = k := by
          apply Fin.ext; rw [fin_neg_one_sub_val]; omega
        have hk_in : (-1 - k : Fin M) ∈ I_left := by
          rw [hkEq]; exact hk
        rw [hkEq, hbdry k hk hk_in]
      · rw [if_neg hneg_lt, show -1 - (-1 - k : Fin M) = k by abel]
    have hunion : I_left ∪ I_right = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, I_left, I_right, Finset.mem_image,
        Finset.mem_filter, true_and]
      by_cases h : k.val < (M + 1) / 2
      · exact Or.inl h
      · refine Or.inr ⟨-1 - k, ?_, by abel⟩
        rw [fin_neg_one_sub_val]
        omega
    rw [hf1, hf2, prod_mul_prod_eq_union_idem I_left I_right f (fun k => by
      dsimp [f]; exact sliceSpatialSet_idem _ _ _ _ _ _ _), hunion]
  have hLHS : (∫ links, F.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂su3PWilsonProb (2 * M) β hβ) = evenSpatialSlicePhi M β hβ ε μ₀ ν₀ u := by
    rw [hΦ_odd u]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only [F, G]
    have hGsimp : (fun k : Fin M => u (-1 - k)) = fun k => u (-1 - k) := rfl
    change (mkObs u).toFun links * (mkObs (fun k => u (-1 - k))).toFun
        (su3SiteTimeReflectLinks (2 * M) links) = _
    rw [hjoin u (fun k => u (-1 - k)) links (fun k hk hk_in => by
      have hk1 : k.val < (M + 1) / 2 := (Finset.mem_filter.mp hk).2
      have hk0 : (-1 - k : Fin M).val < (M + 1) / 2 := (Finset.mem_filter.mp hk_in).2
      rw [fin_neg_one_sub_val] at hk0
      have hkEq : (-1 - k : Fin M) = k := by
        apply Fin.ext; rw [fin_neg_one_sub_val]; omega
      dsimp only
      rw [hkEq])]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hFnorm : (∫ links, F.toFun links * F.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂su3PWilsonProb (2 * M) β hβ) = evenSpatialSlicePhi M β hβ ε μ₀ ν₀ (evenCircleRefL M u) := by
    rw [hΦ_odd (evenCircleRefL M u)]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only [F]
    rw [hjoin u u links (fun _ _ _ => rfl)]
    dsimp [evenCircleRefL]
  have hGnorm : (∫ links, G.toFun links * G.toFun (su3SiteTimeReflectLinks (2 * M) links)
      ∂su3PWilsonProb (2 * M) β hβ) = evenSpatialSlicePhi M β hβ ε μ₀ ν₀ (evenCircleRefR M u) := by
    rw [hΦ_odd (evenCircleRefR M u)]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only [G]
    change (mkObs (fun k => u (-1 - k))).toFun links *
        (mkObs (fun k => u (-1 - k))).toFun (su3SiteTimeReflectLinks (2 * M) links) = _
    rw [hjoin (fun k => u (-1 - k)) (fun k => u (-1 - k)) links (fun _ _ _ => rfl)]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [evenCircleRefR]
    split_ifs
    · rfl
    · rw [show (-1 - (-1 - k) : Fin M) = k by abel]
  rw [hLHS, hFnorm, hGnorm] at hcs_fg
  exact hcs_fg

private theorem su3_het_replicate_axis0_even_spatial
    (M : ℕ) [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ)
    {μ₀ ν₀ : Fin 4} (hμ₀ : μ₀ ≠ 0) (hν₀ : ν₀ ≠ 0) (hμν : μ₀ < ν₀)
    (B : Fin M → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M))) :
    (∫ links, (∏ k : Fin M, sliceSpatialSet M ε μ₀ ν₀ (B k) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
        ∂su3PWilsonProb (2 * M) β hβ) ^ M ≤
      ∏ k₀ : Fin M,
        ∫ links, (∏ k : Fin M, sliceSpatialSet M ε μ₀ ν₀ (B k₀) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
          ∂su3PWilsonProb (2 * M) β hβ := by
  exact het_chessboard_even_finM M (evenSpatialSlicePhi M β hβ ε μ₀ ν₀)
    (fun u => MeasureTheory.integral_nonneg fun links =>
      Finset.prod_nonneg fun k _ => (sliceSpatialSet_bounds M ε μ₀ ν₀ (u k) _ links).1)
    (su3_het_even_spatial_shift M β hβ ε μ₀ ν₀)
    (su3_het_even_spatial_cs M β hβ ε hμ₀ hν₀ hμν)
    B

end HetAxisReplication

section JointPFinalSuppression

private noncomputable def su3P_E_final
    (M : ℕ) [NeZero M] (ε : ℝ)
    (j₀ j₁ : ZMod (2 * M)) (k₂ k₃ : Fin M)
    (links : FourDimensionalGroupLinks SU3Matrix (2 * M)) : ℝ :=
  su3PlaqCostEvent (2 * M) ε
    (fun α => if α = 0 then j₀ else if α = 1 then j₁
      else if α = 2 then ((2 * k₂.val : ℕ) : ZMod (2 * M))
      else ((2 * k₃.val : ℕ) : ZMod (2 * M))) 0 1 links

private abbrev PFinalIdx (M : ℕ) := Fin M × Fin M × ZMod (2 * M) × ZMod (2 * M)

private def pFinalToPlaq (M : ℕ) (q : PFinalIdx M) :
    FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4 :=
  (fun α => if α = 0 then q.2.2.2 else if α = 1 then q.2.2.1
    else if α = 2 then ((2 * q.2.1.val : ℕ) : ZMod (2 * M))
    else ((2 * q.1.val : ℕ) : ZMod (2 * M)), 0, 1)

private theorem pFinalToPlaq_inj (M : ℕ) : Function.Injective (pFinalToPlaq M) := by
  intro q₁ q₂ h
  have hs := congrArg Prod.fst h
  have h0 : q₁.2.2.2 = q₂.2.2.2 := by simpa [pFinalToPlaq] using congrFun hs 0
  have h1 : q₁.2.2.1 = q₂.2.2.1 := by simpa [pFinalToPlaq] using congrFun hs 1
  have h2' : ((2 * q₁.2.1.val : ℕ) : ZMod (2 * M)) =
      ((2 * q₂.2.1.val : ℕ) : ZMod (2 * M)) := by simpa [pFinalToPlaq] using congrFun hs 2
  have h3' : ((2 * q₁.1.val : ℕ) : ZMod (2 * M)) =
      ((2 * q₂.1.val : ℕ) : ZMod (2 * M)) := by simpa [pFinalToPlaq] using congrFun hs 3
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

private theorem su3P_het_step4
    (M : ℕ) [NeZero M] (β : ℝ) (hβ0 : 0 ≤ β) (ε : ℝ)
    (V : Finset (Fin M)) :
    (∫ links, (∏ k₃ ∈ V, ∏ k₂ : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ k₂ k₃ links) ∂su3PWilsonProb (2 * M) β hβ0) ^ M ≤
      (∫ links, (∏ k₃ : Fin M, ∏ k₂ : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ k₂ k₃ links) ∂su3PWilsonProb (2 * M) β hβ0) ^ V.card := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let T := su3PCoordPermEquiv (2 * M) (su3PAxisCoordEquiv (2 * M) π)
  let evenZMod : Finset (ZMod (2 * M)) :=
    Finset.univ.image (fun k₂ : Fin M => ((2 * k₂.val : ℕ) : ZMod (2 * M)))
  let S_perp₃ : Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)) :=
    (Finset.univ : Finset (ZMod (2 * M))) ×ˢ
      (evenZMod ×ˢ (Finset.univ : Finset (ZMod (2 * M))))
  let B : Fin M → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)) :=
    fun k₃ => if k₃ ∈ V then S_perp₃ else ∅
  have h0 := su3_het_replicate_axis0_even_spatial M β hβ0 ε
    (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) < 3) B
  have hslice_eq : ∀ (k : ZMod (2 * M)) links,
      sliceSpatialSet M ε 1 3 S_perp₃ k (T links) =
        ∏ k₂ : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then j₀ else if α = 1 then j₁
              else if α = 2 then ((2 * k₂.val : ℕ) : ZMod (2 * M)) else k) 0 1 links := by
    intro k links
    dsimp [sliceSpatialSet, S_perp₃]
    rw [Finset.prod_product]
    have hinner1 : ∀ j₁ : ZMod (2 * M),
        (∏ p ∈ evenZMod ×ˢ (Finset.univ : Finset (ZMod (2 * M))),
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then k else if α = 1 then j₁ else if α = 2 then p.1 else p.2)
            1 3 (T links)) =
        ∏ k₂ : Fin M, ∏ j₀ : ZMod (2 * M),
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then k else if α = 1 then j₁
              else if α = 2 then ((2 * k₂.val : ℕ) : ZMod (2 * M)) else j₀) 1 3 (T links) := by
      intro j₁
      rw [Finset.prod_product]
      refine Finset.prod_image fun a₁ _ a₂ _ h => ?_
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by have := a₁.isLt; omega),
        ZMod.val_natCast_of_lt (by have := a₂.isLt; omega)] at hv
      exact Fin.ext (by omega)
    rw [Finset.prod_congr rfl fun j₁ _ => hinner1 j₁, Finset.prod_comm]
    refine Finset.prod_congr rfl fun k₂ _ => ?_
    refine Finset.prod_congr rfl fun j₁ _ => ?_
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    rw [su3PlaqCostEvent_axisPerm]
    have hsite :
        su3PAxisSiteMap (2 * M) π
            (fun α : Fin 4 => if α = 0 then k else if α = 1 then j₁
              else if α = 2 then ((2 * k₂.val : ℕ) : ZMod (2 * M)) else j₀) =
          (fun α : Fin 4 => if α = 0 then j₀ else if α = 1 then j₁
            else if α = 2 then ((2 * k₂.val : ℕ) : ZMod (2 * M)) else k) := by
      have hp0 : π.symm 0 = 3 := by decide
      have hp1 : π.symm 1 = 1 := by decide
      have hp2 : π.symm 2 = 2 := by decide
      have hp3 : π.symm 3 = 0 := by decide
      ext α
      fin_cases α <;> simp [su3PAxisSiteMap, hp0, hp1, hp2, hp3]
    have hdir1 : π 1 = 1 := by decide
    have hdir3 : π 3 = 0 := by decide
    rw [hsite, hdir1, hdir3, su3PlaqCostEvent_swap_dir]
  have hLHS :
      (∫ links, (∏ k : Fin M, sliceSpatialSet M ε 1 3 (B k) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
        ∂su3PWilsonProb (2 * M) β hβ0) =
      ∫ links, (∏ k₃ ∈ V, ∏ k₂ : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ k₂ k₃ links) ∂su3PWilsonProb (2 * M) β hβ0 := by
    have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3P_haar_coordPerm_measurePreserving (2 * M) _)
      (su3P_action_axisPerm_invariant (2 * M) π β)
      (fun links => ∏ k : Fin M, sliceSpatialSet M ε 1 3 (B k) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    have hB : (∏ k : Fin M, sliceSpatialSet M ε 1 3 (B k) ((2 * k.val : ℕ) : ZMod (2 * M)) (T links)) =
        ∏ k ∈ V, sliceSpatialSet M ε 1 3 S_perp₃ ((2 * k.val : ℕ) : ZMod (2 * M)) (T links) := by
      have h1 : (∏ k : Fin M, sliceSpatialSet M ε 1 3 (B k) ((2 * k.val : ℕ) : ZMod (2 * M)) (T links)) =
          ∏ k : Fin M, if k ∈ V then
            sliceSpatialSet M ε 1 3 S_perp₃ ((2 * k.val : ℕ) : ZMod (2 * M)) (T links) else 1 := by
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp [B]
        split_ifs
        · rfl
        · simp [sliceSpatialSet]
      rw [h1, Finset.prod_ite_mem, Finset.univ_inter]
    rw [hB]
    refine Finset.prod_congr rfl fun k₃ _ => hslice_eq _ links
  let I₄ : ℝ := ∫ links, (∏ k₃ : Fin M, ∏ k₂ : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
    su3P_E_final M ε j₀ j₁ k₂ k₃ links) ∂su3PWilsonProb (2 * M) β hβ0
  have hRHS :
      (∏ k₀ : Fin M, ∫ links, (∏ k : Fin M,
        sliceSpatialSet M ε 1 3 (B k₀) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
        ∂su3PWilsonProb (2 * M) β hβ0) = I₄ ^ V.card := by
    have hterm : ∀ k₀ : Fin M,
        (∫ links, (∏ k : Fin M,
          sliceSpatialSet M ε 1 3 (B k₀) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
          ∂su3PWilsonProb (2 * M) β hβ0) = if k₀ ∈ V then I₄ else 1 := by
      intro k₀
      dsimp [B]
      split_ifs with hk₀
      · have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ0 T
          (su3P_haar_coordPerm_measurePreserving (2 * M) _)
          (su3P_action_axisPerm_invariant (2 * M) π β)
          (fun links => ∏ k : Fin M,
            sliceSpatialSet M ε 1 3 S_perp₃ ((2 * k.val : ℕ) : ZMod (2 * M)) links)
        rw [← hinv]
        refine integral_congr_ae (ae_of_all _ fun links => ?_)
        dsimp only
        refine Finset.prod_congr rfl fun k _ => hslice_eq _ links
      · simp_rw [sliceSpatialSet, Finset.prod_empty, Finset.prod_const_one]
        letI : IsProbabilityMeasure (su3PWilsonProb (2 * M) β hβ0) := by
          dsimp [su3PWilsonProb]; infer_instance
        simp [MeasureTheory.integral_const, probReal_univ]
    rw [Finset.prod_congr rfl fun k₀ _ => hterm k₀, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  rw [hLHS, hRHS] at h0
  exact h0

private theorem su3P_het_step3
    (M : ℕ) [NeZero M] (β : ℝ) (hβ0 : 0 ≤ β) (ε : ℝ)
    (U : Finset (Fin M × Fin M)) :
    (∫ links, (∏ q ∈ U, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ q.2 q.1 links) ∂su3PWilsonProb (2 * M) β hβ0) ^ M ≤
      ∏ k₂ : Fin M,
        ∫ links, (∏ k₃ ∈ U.filter (fun q => q.2 = k₂) |>.image Prod.fst,
          ∏ k₂' : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ j₁ k₂' k₃ links) ∂su3PWilsonProb (2 * M) β hβ0 := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let T := su3PCoordPermEquiv (2 * M) (su3PAxisCoordEquiv (2 * M) π)
  let B : Fin M → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)) := fun k₂ =>
    (Finset.univ : Finset (ZMod (2 * M))) ×ˢ
      ((Finset.univ : Finset (ZMod (2 * M))) ×ˢ
        (((U.filter (fun q => q.2 = k₂)).image Prod.fst).image
          (fun k₃ : Fin M => ((2 * k₃.val : ℕ) : ZMod (2 * M)))))
  have h0 := su3_het_replicate_axis0_even_spatial M β hβ0 ε
    (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) < 2) B
  have hslice_eq : ∀ (k₂ k : Fin M) links,
      sliceSpatialSet M ε 1 2 (B k₂) ((2 * k.val : ℕ) : ZMod (2 * M)) (T links) =
        ∏ k₃ ∈ (U.filter (fun q => q.2 = k₂)).image Prod.fst,
          ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ j₁ k k₃ links := by
    intro k₂ k links
    dsimp [sliceSpatialSet, B]
    rw [Finset.prod_product]
    have hinner : ∀ j₁ : ZMod (2 * M),
        (∏ p ∈ (Finset.univ : Finset (ZMod (2 * M))) ×ˢ
            (((U.filter (fun q => q.2 = k₂)).image Prod.fst).image
              (fun k₃ : Fin M => ((2 * k₃.val : ℕ) : ZMod (2 * M)))),
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then ((2 * k.val : ℕ) : ZMod (2 * M))
              else if α = 1 then j₁ else if α = 2 then p.1 else p.2) 1 2 (T links)) =
        ∏ j₀ : ZMod (2 * M), ∏ k₃ ∈ (U.filter (fun q => q.2 = k₂)).image Prod.fst,
          su3PlaqCostEvent (2 * M) ε
            (fun α => if α = 0 then ((2 * k.val : ℕ) : ZMod (2 * M))
              else if α = 1 then j₁ else if α = 2 then j₀
              else ((2 * k₃.val : ℕ) : ZMod (2 * M))) 1 2 (T links) := by
      intro j₁
      rw [Finset.prod_product]
      refine Finset.prod_congr rfl fun j₀ _ => ?_
      refine Finset.prod_image fun a₁ _ a₂ _ h => ?_
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by have := a₁.isLt; omega),
        ZMod.val_natCast_of_lt (by have := a₂.isLt; omega)] at hv
      exact Fin.ext (by omega)
    rw [Finset.prod_congr rfl fun j₁ _ => hinner j₁]
    rw [Finset.prod_congr rfl fun j₁ _ => Finset.prod_comm]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k₃ _ => ?_
    refine Finset.prod_congr rfl fun j₁ _ => ?_
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    rw [su3PlaqCostEvent_axisPerm]
    have hsite :
        su3PAxisSiteMap (2 * M) π
            (fun α : Fin 4 => if α = 0 then ((2 * k.val : ℕ) : ZMod (2 * M))
              else if α = 1 then j₁ else if α = 2 then j₀
              else ((2 * k₃.val : ℕ) : ZMod (2 * M))) =
          (fun α : Fin 4 => if α = 0 then j₀ else if α = 1 then j₁
            else if α = 2 then ((2 * k.val : ℕ) : ZMod (2 * M))
            else ((2 * k₃.val : ℕ) : ZMod (2 * M))) := by
      have hp0 : π.symm 0 = 2 := by decide
      have hp1 : π.symm 1 = 1 := by decide
      have hp2 : π.symm 2 = 0 := by decide
      have hp3 : π.symm 3 = 3 := by decide
      ext α
      fin_cases α <;> simp [su3PAxisSiteMap, hp0, hp1, hp2, hp3]
    have hdir1 : π 1 = 1 := by decide
    have hdir2 : π 2 = 0 := by decide
    rw [hsite, hdir1, hdir2, su3PlaqCostEvent_swap_dir]
    rfl
  have hLHS :
      (∫ links, (∏ k : Fin M, sliceSpatialSet M ε 1 2 (B k) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
        ∂su3PWilsonProb (2 * M) β hβ0) =
      ∫ links, (∏ q ∈ U, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ q.2 q.1 links) ∂su3PWilsonProb (2 * M) β hβ0 := by
    have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3P_haar_coordPerm_measurePreserving (2 * M) _)
      (su3P_action_axisPerm_invariant (2 * M) π β)
      (fun links => ∏ k : Fin M, sliceSpatialSet M ε 1 2 (B k) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    simp_rw [hslice_eq]
    have hfib := Finset.prod_fiberwise_of_maps_to (s := U)
      (t := (Finset.univ : Finset (Fin M))) (g := Prod.snd) (fun q _ => Finset.mem_univ q.2)
      (f := fun q => ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ q.2 q.1 links)
    rw [← hfib]
    refine Finset.prod_congr rfl fun k₂ _ => ?_
    have himg := Finset.prod_image
      (f := fun k₃ : Fin M => ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ k₂ k₃ links)
      (s := U.filter (fun q => q.2 = k₂)) (g := Prod.fst)
      (fun q₁ hq₁ q₂ hq₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        exact Prod.ext h (hq₁.2.trans hq₂.2.symm))
    rw [himg]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.mp hq).2]
  have hRHS :
      (∏ k₀ : Fin M, ∫ links, (∏ k : Fin M,
        sliceSpatialSet M ε 1 2 (B k₀) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
        ∂su3PWilsonProb (2 * M) β hβ0) =
      ∏ k₂ : Fin M,
        ∫ links, (∏ k₃ ∈ (U.filter (fun q => q.2 = k₂)).image Prod.fst,
          ∏ k₂' : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ j₁ k₂' k₃ links) ∂su3PWilsonProb (2 * M) β hβ0 := by
    refine Finset.prod_congr rfl fun k₂ _ => ?_
    have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3P_haar_coordPerm_measurePreserving (2 * M) _)
      (su3P_action_axisPerm_invariant (2 * M) π β)
      (fun links => ∏ k : Fin M, sliceSpatialSet M ε 1 2 (B k₂) ((2 * k.val : ℕ) : ZMod (2 * M)) links)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    simp_rw [hslice_eq k₂]
    exact Finset.prod_comm
  rw [hLHS, hRHS] at h0
  exact h0

private theorem su3P_het_step2
    (M : ℕ) [NeZero M] (β : ℝ) (hβ0 : 0 ≤ β) (ε : ℝ)
    (Tset : Finset (Fin M × Fin M × ZMod (2 * M))) :
    (∫ links, (∏ q ∈ Tset, ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ q.2.2 q.2.1 q.1 links) ∂su3PWilsonProb (2 * M) β hβ0) ^ (2 * M) ≤
      ∏ j₁ : ZMod (2 * M),
        ∫ links, (∏ q ∈ (Tset.filter (fun q => q.2.2 = j₁)).image (fun q => (q.1, q.2.1)),
          ∏ j₁' : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ j₁' q.2 q.1 links) ∂su3PWilsonProb (2 * M) β hβ0 := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let T := su3PCoordPermEquiv (2 * M) (su3PAxisCoordEquiv (2 * M) π)
  let B : ZMod (2 * M) → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)) := fun j₁ =>
    (Finset.univ : Finset (ZMod (2 * M))) ×ˢ
      ((Tset.filter (fun q => q.2.2 = j₁)).image (fun q =>
        (((2 * q.2.1.val : ℕ) : ZMod (2 * M)), ((2 * q.1.val : ℕ) : ZMod (2 * M)))))
  have h0 := su3_het_replicate_axis0_temporal M β hβ0 ε B
  have hslice_eq : ∀ (j₁ j : ZMod (2 * M)) links,
      slice01Set M ε (B j₁) j (T links) =
        ∏ q ∈ (Tset.filter (fun q => q.2.2 = j₁)).image (fun q => (q.1, q.2.1)),
          ∏ j₀ : ZMod (2 * M), su3P_E_final M ε j₀ j q.2 q.1 links := by
    intro j₁ j links
    dsimp [slice01Set, B]
    rw [Finset.prod_product, Finset.prod_comm]
    have himgL := Finset.prod_image
      (f := fun z : ZMod (2 * M) × ZMod (2 * M) => ∏ x : ZMod (2 * M),
        su3PlaqCostEvent (2 * M) ε
          (fun α => if α = 0 then j else if α = 1 then x else if α = 2 then z.1 else z.2)
          0 1 (T links))
      (s := Tset.filter (fun q => q.2.2 = j₁))
      (g := fun q : Fin M × Fin M × ZMod (2 * M) =>
        (((2 * q.2.1.val : ℕ) : ZMod (2 * M)), ((2 * q.1.val : ℕ) : ZMod (2 * M))))
      (fun a₁ ha₁ a₂ ha₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
        have h2 : a₁.2.1 = a₂.2.1 := by
          have hv := congrArg (fun z : ZMod (2 * M) × ZMod (2 * M) => z.1.val) h
          dsimp only at hv
          rw [ZMod.val_natCast_of_lt (by have := a₁.2.1.isLt; omega),
            ZMod.val_natCast_of_lt (by have := a₂.2.1.isLt; omega)] at hv
          exact Fin.ext (by omega)
        have h1 : a₁.1 = a₂.1 := by
          have hv := congrArg (fun z : ZMod (2 * M) × ZMod (2 * M) => z.2.val) h
          dsimp only at hv
          rw [ZMod.val_natCast_of_lt (by have := a₁.1.isLt; omega),
            ZMod.val_natCast_of_lt (by have := a₂.1.isLt; omega)] at hv
          exact Fin.ext (by omega)
        have h3 : a₁.2.2 = a₂.2.2 := ha₁.2.trans ha₂.2.symm
        rcases a₁ with ⟨x1, y1, z1⟩
        rcases a₂ with ⟨x2, y2, z2⟩
        simp_all)
    have himgR := Finset.prod_image
      (f := fun q : Fin M × Fin M => ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j q.2 q.1 links)
      (s := Tset.filter (fun q => q.2.2 = j₁))
      (g := fun q : Fin M × Fin M × ZMod (2 * M) => (q.1, q.2.1))
      (fun q₁ hq₁ q₂ hq₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        rcases q₁ with ⟨a1, b1, c1⟩
        rcases q₂ with ⟨a2, b2, c2⟩
        simp only [Prod.mk.injEq] at h
        have hc : c1 = c2 := hq₁.2.trans hq₂.2.symm
        simp [h.1, h.2, hc])
    rw [himgL, himgR]
    refine Finset.prod_congr rfl fun q _ => ?_
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    rw [su3PlaqCostEvent_axisPerm]
    have hsite :
        su3PAxisSiteMap (2 * M) π
            (fun α : Fin 4 => if α = 0 then j else if α = 1 then j₀
              else if α = 2 then ((2 * q.2.1.val : ℕ) : ZMod (2 * M))
              else ((2 * q.1.val : ℕ) : ZMod (2 * M))) =
          (fun α : Fin 4 => if α = 0 then j₀ else if α = 1 then j
            else if α = 2 then ((2 * q.2.1.val : ℕ) : ZMod (2 * M))
            else ((2 * q.1.val : ℕ) : ZMod (2 * M))) := by
      have hp0 : π.symm 0 = 1 := by decide
      have hp1 : π.symm 1 = 0 := by decide
      have hp2 : π.symm 2 = 2 := by decide
      have hp3 : π.symm 3 = 3 := by decide
      ext α
      fin_cases α <;> simp [su3PAxisSiteMap, hp0, hp1, hp2, hp3]
    have hdir0 : π 0 = 1 := by decide
    have hdir1 : π 1 = 0 := by decide
    rw [hsite, hdir0, hdir1, su3PlaqCostEvent_swap_dir]
    rfl
  have hLHS :
      (∫ links, (∏ j : ZMod (2 * M), slice01Set M ε (B j) j links)
        ∂su3PWilsonProb (2 * M) β hβ0) =
      ∫ links, (∏ q ∈ Tset, ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ q.2.2 q.2.1 q.1 links) ∂su3PWilsonProb (2 * M) β hβ0 := by
    have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3P_haar_coordPerm_measurePreserving (2 * M) _)
      (su3P_action_axisPerm_invariant (2 * M) π β)
      (fun links => ∏ j : ZMod (2 * M), slice01Set M ε (B j) j links)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    simp_rw [hslice_eq]
    have hfib := Finset.prod_fiberwise_of_maps_to (s := Tset)
      (t := (Finset.univ : Finset (ZMod (2 * M)))) (g := fun q => q.2.2)
      (fun q _ => Finset.mem_univ q.2.2)
      (f := fun q => ∏ j₀ : ZMod (2 * M), su3P_E_final M ε j₀ q.2.2 q.2.1 q.1 links)
    rw [← hfib]
    refine Finset.prod_congr rfl fun j₁ _ => ?_
    have himg := Finset.prod_image
      (f := fun q : Fin M × Fin M => ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ q.2 q.1 links)
      (s := Tset.filter (fun q => q.2.2 = j₁))
      (g := fun q : Fin M × Fin M × ZMod (2 * M) => (q.1, q.2.1))
      (fun q₁ hq₁ q₂ hq₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        rcases q₁ with ⟨a1, b1, c1⟩
        rcases q₂ with ⟨a2, b2, c2⟩
        simp only [Prod.mk.injEq] at h
        have hc : c1 = c2 := hq₁.2.trans hq₂.2.symm
        simp [h.1, h.2, hc])
    rw [himg]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.mp hq).2]
  have hRHS :
      (∏ j₁ : ZMod (2 * M), ∫ links, (∏ j : ZMod (2 * M), slice01Set M ε (B j₁) j links)
        ∂su3PWilsonProb (2 * M) β hβ0) =
      ∏ j₁ : ZMod (2 * M),
        ∫ links, (∏ q ∈ (Tset.filter (fun q => q.2.2 = j₁)).image (fun q => (q.1, q.2.1)),
          ∏ j₁' : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ j₁' q.2 q.1 links) ∂su3PWilsonProb (2 * M) β hβ0 := by
    refine Finset.prod_congr rfl fun j₁ _ => ?_
    have hinv := su3P_wilson_expectation_invariant (2 * M) β hβ0 T
      (su3P_haar_coordPerm_measurePreserving (2 * M) _)
      (su3P_action_axisPerm_invariant (2 * M) π β)
      (fun links => ∏ j : ZMod (2 * M), slice01Set M ε (B j₁) j links)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    simp_rw [hslice_eq j₁]
    exact Finset.prod_comm
  rw [hLHS, hRHS] at h0
  exact h0

private theorem su3P_het_step1
    (M : ℕ) [NeZero M] (β : ℝ) (hβ0 : 0 ≤ β) (ε : ℝ)
    (S : Finset (PFinalIdx M)) :
    (∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links)
        ∂su3PWilsonProb (2 * M) β hβ0) ^ (2 * M) ≤
      ∏ j₀ : ZMod (2 * M),
        ∫ links, (∏ q ∈ (S.filter (fun q => q.2.2.2 = j₀)).image (fun q => (q.1, q.2.1, q.2.2.1)),
          ∏ j₀' : ZMod (2 * M), su3P_E_final M ε j₀' q.2.2 q.2.1 q.1 links)
          ∂su3PWilsonProb (2 * M) β hβ0 := by
  let B : ZMod (2 * M) → Finset (ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M)) := fun j₀ =>
    ((S.filter (fun q => q.2.2.2 = j₀)).image (fun q => (q.1, q.2.1, q.2.2.1))).image
      (fun q => (q.2.2, ((2 * q.2.1.val : ℕ) : ZMod (2 * M)), ((2 * q.1.val : ℕ) : ZMod (2 * M))))
  have h0 := su3_het_replicate_axis0_temporal M β hβ0 ε B
  have hslice_eq : ∀ (j₀ j : ZMod (2 * M)) links,
      slice01Set M ε (B j₀) j links =
        ∏ q ∈ (S.filter (fun q => q.2.2.2 = j₀)).image (fun q => (q.1, q.2.1, q.2.2.1)),
          su3P_E_final M ε j q.2.2 q.2.1 q.1 links := by
    intro j₀ j links
    dsimp [slice01Set, B]
    refine Finset.prod_image fun a₁ _ a₂ _ h => ?_
    have h3 : a₁.2.2 = a₂.2.2 := congrArg Prod.fst h
    have h2 : a₁.2.1 = a₂.2.1 := by
      have hv := congrArg (fun z : ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M) => z.2.1.val) h
      dsimp only at hv
      rw [ZMod.val_natCast_of_lt (by have := a₁.2.1.isLt; omega),
        ZMod.val_natCast_of_lt (by have := a₂.2.1.isLt; omega)] at hv
      exact Fin.ext (by omega)
    have h1 : a₁.1 = a₂.1 := by
      have hv := congrArg (fun z : ZMod (2 * M) × ZMod (2 * M) × ZMod (2 * M) => z.2.2.val) h
      dsimp only at hv
      rw [ZMod.val_natCast_of_lt (by have := a₁.1.isLt; omega),
        ZMod.val_natCast_of_lt (by have := a₂.1.isLt; omega)] at hv
      exact Fin.ext (by omega)
    rcases a₁ with ⟨x1, y1, z1⟩
    rcases a₂ with ⟨x2, y2, z2⟩
    simp_all
  have hLHS :
      (∫ links, (∏ j : ZMod (2 * M), slice01Set M ε (B j) j links)
        ∂su3PWilsonProb (2 * M) β hβ0) =
      ∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links)
        ∂su3PWilsonProb (2 * M) β hβ0 := by
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    simp_rw [hslice_eq]
    have hfib := Finset.prod_fiberwise_of_maps_to (s := S)
      (t := (Finset.univ : Finset (ZMod (2 * M)))) (g := fun q => q.2.2.2)
      (fun q _ => Finset.mem_univ q.2.2.2)
      (f := fun q => su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links)
    rw [← hfib]
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    have himg := Finset.prod_image
      (f := fun q : Fin M × Fin M × ZMod (2 * M) =>
        su3P_E_final M ε j₀ q.2.2 q.2.1 q.1 links)
      (s := S.filter (fun q => q.2.2.2 = j₀))
      (g := fun q : PFinalIdx M => (q.1, q.2.1, q.2.2.1))
      (fun q₁ hq₁ q₂ hq₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        rcases q₁ with ⟨a1, b1, c1, d1⟩
        rcases q₂ with ⟨a2, b2, c2, d2⟩
        simp only [Prod.mk.injEq] at h
        have hd : d1 = d2 := hq₁.2.trans hq₂.2.symm
        simp [h.1, h.2.1, h.2.2, hd])
    rw [himg]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.mp hq).2]
  have hRHS :
      (∏ j₀ : ZMod (2 * M), ∫ links, (∏ j : ZMod (2 * M), slice01Set M ε (B j₀) j links)
        ∂su3PWilsonProb (2 * M) β hβ0) =
      ∏ j₀ : ZMod (2 * M),
        ∫ links, (∏ q ∈ (S.filter (fun q => q.2.2.2 = j₀)).image (fun q => (q.1, q.2.1, q.2.2.1)),
          ∏ j₀' : ZMod (2 * M), su3P_E_final M ε j₀' q.2.2 q.2.1 q.1 links)
          ∂su3PWilsonProb (2 * M) β hβ0 := by
    refine Finset.prod_congr rfl fun j₀ _ => ?_
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only
    simp_rw [hslice_eq j₀]
    exact Finset.prod_comm
  rw [hLHS, hRHS] at h0
  exact h0

private theorem su3_pfinal_subset_exponential_suppression
    (M : ℕ) [NeZero M] (β : ℝ) (hβ1 : 1 ≤ β) {ε : ℝ} (_hε : 0 < ε)
    (S : Finset (PFinalIdx M)) :
    (∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links)
        ∂su3PWilsonProb (2 * M) β (by linarith)) ≤
      (su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε))) ^ S.card := by
  have hβ0 : 0 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hM : 0 < M := NeZero.pos M
  let μ := su3PWilsonProb (2 * M) β hβ0
  let I₄ : ℝ := ∫ links, (∏ k₃ : Fin M, ∏ k₂ : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
    su3P_E_final M ε j₀ j₁ k₂ k₃ links) ∂μ
  have hI4_nonneg : 0 ≤ I₄ := MeasureTheory.integral_nonneg fun links =>
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
        (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
  have hchain2 : ∀ U : Finset (Fin M × Fin M),
      (∫ links, (∏ q ∈ U, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ q.2 q.1 links) ∂μ) ^ (M * M) ≤ I₄ ^ U.card := by
    intro U
    let U2 : Fin M → Finset (Fin M) := fun k₂ => (U.filter (fun q => q.2 = k₂)).image Prod.fst
    have hI2_nonneg : 0 ≤ ∫ links, (∏ q ∈ U, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ q.2 q.1 links) ∂μ :=
      MeasureTheory.integral_nonneg fun links =>
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
    have hI3_nonneg : ∀ k₂ : Fin M,
        0 ≤ ∫ links, (∏ k₃ ∈ U2 k₂, ∏ k₂' : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
          su3P_E_final M ε j₀ j₁ k₂' k₃ links) ∂μ := fun k₂ =>
      MeasureTheory.integral_nonneg fun links =>
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
            (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
    have hs3 := su3P_het_step3 M β hβ0 ε U
    have hcardU : ∑ k₂ : Fin M, (U2 k₂).card = U.card := by
      have hcard_eq : ∀ k₂ : Fin M, (U2 k₂).card = (U.filter (fun q => q.2 = k₂)).card := by
        intro k₂
        exact Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h => by
          simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
          exact Prod.ext h (hq₁.2.trans hq₂.2.symm)
      simp_rw [hcard_eq]
      simp only [Finset.card_eq_sum_ones]
      exact Finset.sum_fiberwise_of_maps_to (s := U) (t := (Finset.univ : Finset (Fin M)))
        (g := Prod.snd) (fun q _ => Finset.mem_univ q.2) (fun _ => 1)
    calc
      (∫ links, (∏ q ∈ U, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
          su3P_E_final M ε j₀ j₁ q.2 q.1 links) ∂μ) ^ (M * M)
        = ((∫ links, (∏ q ∈ U, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ j₁ q.2 q.1 links) ∂μ) ^ M) ^ M := by rw [pow_mul]
      _ ≤ (∏ k₂ : Fin M, ∫ links, (∏ k₃ ∈ U2 k₂, ∏ k₂' : Fin M, ∏ j₁ : ZMod (2 * M),
            ∏ j₀ : ZMod (2 * M), su3P_E_final M ε j₀ j₁ k₂' k₃ links) ∂μ) ^ M :=
            pow_le_pow_left₀ (pow_nonneg hI2_nonneg _) hs3 M
      _ = ∏ k₂ : Fin M, (∫ links, (∏ k₃ ∈ U2 k₂, ∏ k₂' : Fin M, ∏ j₁ : ZMod (2 * M),
            ∏ j₀ : ZMod (2 * M), su3P_E_final M ε j₀ j₁ k₂' k₃ links) ∂μ) ^ M := by
            rw [Finset.prod_pow]
      _ ≤ ∏ k₂ : Fin M, I₄ ^ (U2 k₂).card :=
            Finset.prod_le_prod (fun k₂ _ => pow_nonneg (hI3_nonneg k₂) _)
              (fun k₂ _ => su3P_het_step4 M β hβ0 ε (U2 k₂))
      _ = I₄ ^ (∑ k₂ : Fin M, (U2 k₂).card) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = I₄ ^ U.card := by rw [hcardU]
  have hchain1 : ∀ Tset : Finset (Fin M × Fin M × ZMod (2 * M)),
      (∫ links, (∏ q ∈ Tset, ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ q.2.2 q.2.1 q.1 links) ∂μ) ^ (2 * M * (M * M)) ≤ I₄ ^ Tset.card := by
    intro Tset
    let T1 : ZMod (2 * M) → Finset (Fin M × Fin M) := fun j₁ =>
      (Tset.filter (fun q => q.2.2 = j₁)).image (fun q => (q.1, q.2.1))
    have hI1_nonneg : 0 ≤ ∫ links, (∏ q ∈ Tset, ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ q.2.2 q.2.1 q.1 links) ∂μ :=
      MeasureTheory.integral_nonneg fun links =>
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
    have hI2_nonneg : ∀ j₁ : ZMod (2 * M),
        0 ≤ ∫ links, (∏ q ∈ T1 j₁, ∏ j₁' : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
          su3P_E_final M ε j₀ j₁' q.2 q.1 links) ∂μ := fun j₁ =>
      MeasureTheory.integral_nonneg fun links =>
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
    have hs2 := su3P_het_step2 M β hβ0 ε Tset
    have hcardT : ∑ j₁ : ZMod (2 * M), (T1 j₁).card = Tset.card := by
      have hcard_eq : ∀ j₁ : ZMod (2 * M), (T1 j₁).card = (Tset.filter (fun q => q.2.2 = j₁)).card := by
        intro j₁
        exact Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h => by
          simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
          rcases q₁ with ⟨a1, b1, c1⟩
          rcases q₂ with ⟨a2, b2, c2⟩
          simp only [Prod.mk.injEq] at h
          simp_all
      simp_rw [hcard_eq]
      simp only [Finset.card_eq_sum_ones]
      exact Finset.sum_fiberwise_of_maps_to (s := Tset)
        (t := (Finset.univ : Finset (ZMod (2 * M)))) (g := fun q => q.2.2)
        (fun q _ => Finset.mem_univ q.2.2) (fun _ => 1)
    calc
      (∫ links, (∏ q ∈ Tset, ∏ j₀ : ZMod (2 * M),
          su3P_E_final M ε j₀ q.2.2 q.2.1 q.1 links) ∂μ) ^ (2 * M * (M * M))
        = ((∫ links, (∏ q ∈ Tset, ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ q.2.2 q.2.1 q.1 links) ∂μ) ^ (2 * M)) ^ (M * M) := by rw [pow_mul]
      _ ≤ (∏ j₁ : ZMod (2 * M), ∫ links, (∏ q ∈ T1 j₁, ∏ j₁' : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ j₁' q.2 q.1 links) ∂μ) ^ (M * M) :=
            pow_le_pow_left₀ (pow_nonneg hI1_nonneg _) hs2 (M * M)
      _ = ∏ j₁ : ZMod (2 * M), (∫ links, (∏ q ∈ T1 j₁, ∏ j₁' : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
            su3P_E_final M ε j₀ j₁' q.2 q.1 links) ∂μ) ^ (M * M) := by
            rw [Finset.prod_pow]
      _ ≤ ∏ j₁ : ZMod (2 * M), I₄ ^ (T1 j₁).card :=
            Finset.prod_le_prod (fun j₁ _ => pow_nonneg (hI2_nonneg j₁) _)
              (fun j₁ _ => hchain2 (T1 j₁))
      _ = I₄ ^ (∑ j₁ : ZMod (2 * M), (T1 j₁).card) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = I₄ ^ Tset.card := by rw [hcardT]
  let S0 : ZMod (2 * M) → Finset (Fin M × Fin M × ZMod (2 * M)) := fun j₀ =>
    (S.filter (fun q => q.2.2.2 = j₀)).image (fun q => (q.1, q.2.1, q.2.2.1))
  have hIS_nonneg : 0 ≤ ∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links) ∂μ :=
    MeasureTheory.integral_nonneg fun links =>
      Finset.prod_nonneg fun _ _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
  have hI1_nonneg : ∀ j₀ : ZMod (2 * M),
      0 ≤ ∫ links, (∏ q ∈ S0 j₀, ∏ j₀' : ZMod (2 * M),
        su3P_E_final M ε j₀' q.2.2 q.2.1 q.1 links) ∂μ := fun j₀ =>
    MeasureTheory.integral_nonneg fun links =>
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
        (su3PlaqCostEvent_bounds _ _ _ _ _ _).1
  have hcardS : ∑ j₀ : ZMod (2 * M), (S0 j₀).card = S.card := by
    have hcard_eq : ∀ j₀ : ZMod (2 * M), (S0 j₀).card = (S.filter (fun q => q.2.2.2 = j₀)).card := by
      intro j₀
      exact Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        rcases q₁ with ⟨a1, b1, c1, d1⟩
        rcases q₂ with ⟨a2, b2, c2, d2⟩
        simp only [Prod.mk.injEq] at h
        simp_all
    simp_rw [hcard_eq]
    simp only [Finset.card_eq_sum_ones]
    exact Finset.sum_fiberwise_of_maps_to (s := S)
      (t := (Finset.univ : Finset (ZMod (2 * M)))) (g := fun q => q.2.2.2)
      (fun q _ => Finset.mem_univ q.2.2.2) (fun _ => 1)
  have hIS_pow :
      (∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links) ∂μ) ^ (4 * M ^ 4) ≤
        I₄ ^ S.card := by
    have hexp4 : 2 * M * (2 * M * (M * M)) = 4 * M ^ 4 := by ring
    rw [← hexp4]
    calc
      (∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links) ∂μ) ^
          (2 * M * (2 * M * (M * M)))
        = ((∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links) ∂μ) ^ (2 * M)) ^
            (2 * M * (M * M)) := by rw [pow_mul]
      _ ≤ (∏ j₀ : ZMod (2 * M), ∫ links, (∏ q ∈ S0 j₀, ∏ j₀' : ZMod (2 * M),
            su3P_E_final M ε j₀' q.2.2 q.2.1 q.1 links) ∂μ) ^ (2 * M * (M * M)) :=
            pow_le_pow_left₀ (pow_nonneg hIS_nonneg _) (su3P_het_step1 M β hβ0 ε S) _
      _ = ∏ j₀ : ZMod (2 * M), (∫ links, (∏ q ∈ S0 j₀, ∏ j₀' : ZMod (2 * M),
            su3P_E_final M ε j₀' q.2.2 q.2.1 q.1 links) ∂μ) ^ (2 * M * (M * M)) := by
            rw [Finset.prod_pow]
      _ ≤ ∏ j₀ : ZMod (2 * M), I₄ ^ (S0 j₀).card :=
            Finset.prod_le_prod (fun j₀ _ => pow_nonneg (hI1_nonneg j₀) _)
              (fun j₀ _ => hchain1 (S0 j₀))
      _ = I₄ ^ (∑ j₀ : ZMod (2 * M), (S0 j₀).card) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = I₄ ^ S.card := by rw [hcardS]
  let P_final : Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :=
    (Finset.univ : Finset (PFinalIdx M)).map ⟨pFinalToPlaq M, pFinalToPlaq_inj M⟩
  have hP_sub : P_final ⊆ fourDimensionalPlaquetteSet (2 * M) := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨idx, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : Fin 4) < 1 by decide⟩
  have hP_card : P_final.card = 4 * M ^ 4 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  have hI₄_prod : ∀ links,
      (∏ k₃ : Fin M, ∏ k₂ : Fin M, ∏ j₁ : ZMod (2 * M), ∏ j₀ : ZMod (2 * M),
        su3P_E_final M ε j₀ j₁ k₂ k₃ links) =
      ∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links := by
    intro links
    rw [Finset.prod_map, Function.Embedding.coeFn_mk, Fintype.prod_prod_type]
    simp_rw [Fintype.prod_prod_type]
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
            ∂su3PHaar (2 * M)) / su3WilsonPartition (2 * M) β := by
      dsimp [I₄]
      simp_rw [hI₄_prod]
      change (∫ links, (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links)
        ∂((su3PHaar (2 * M)).tilted
          (fun links => -(fourDimensionalClassAction (2 * M) su3ClassCost links β)))) = _
      rw [MeasureTheory.integral_tilted]
      have hZ :
          (∫ links, Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
            ∂su3PHaar (2 * M)) = su3WilsonPartition (2 * M) β := rfl
      simp_rw [smul_eq_mul, hZ, div_mul_eq_mul_div, mul_comm
        (Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost _ β)))]
      rw [MeasureTheory.integral_div]
    rw [htilted]
    have hZpos : 0 < su3WilsonPartition (2 * M) β := su3_wilson_partition_pos (2 * M) β hβ0
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    letI : IsProbabilityMeasure (su3PHaar (2 * M)) := by
      dsimp [su3PHaar]; infer_instance
    have hint :
        Integrable (fun links : FourDimensionalGroupLinks SU3Matrix (2 * M) =>
          (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) *
            Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β)))
          (su3PHaar (2 * M)) := by
      refine Integrable.of_bound ?_ (Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)))
        (ae_of_all _ fun links => by
          rw [Real.norm_of_nonneg (mul_nonneg
            (Finset.prod_nonneg fun q _ => (su3PlaqCostEvent_bounds _ _ _ _ _ _).1)
            (Real.exp_pos _).le)]
          exact hpt links)
      refine (Finset.measurable_prod P_final fun q _ =>
        su3PlaqCostEvent_measurable _ _ _ _ _).mul
        (su3_four_dimensional_class_action_measurable (2 * M) β)
      |>.aestronglyMeasurable
    calc
      (∫ links,
          (∏ q ∈ P_final, su3PlaqCostEvent (2 * M) ε q.1 q.2.1 q.2.2 links) *
            Real.exp (-(fourDimensionalClassAction (2 * M) su3ClassCost links β))
          ∂su3PHaar (2 * M))
        ≤ ∫ _links, Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) ∂su3PHaar (2 * M) :=
            MeasureTheory.integral_mono hint (integrable_const _) hpt
      _ = Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) := by
            simp [MeasureTheory.integral_const, probReal_univ]
  let r : ℝ := 1 / (6 * β)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 6 := by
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
  have hZ_pos : 0 < su3WilsonPartition (2 * M) β := lt_of_lt_of_le hZlow_pos hpart
  have hI4_pow : I₄ ≤ (Base * Real.exp (-(β * ε))) ^ (4 * M ^ 4) := by
    have hexp_pow : Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) = Real.exp (-(β * ε)) ^ (4 * M ^ 4) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      I₄ ≤ Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) / su3WilsonPartition (2 * M) β := hI₄_upper
      _ = Real.exp (-(4 * (M ^ 4 : ℝ) * β * ε)) * (1 / su3WilsonPartition (2 * M) β) :=
            div_eq_mul_one_div _ _
      _ ≤ Real.exp (-(β * ε)) ^ (4 * M ^ 4) * (1 / Z_low) :=
            mul_le_mul hexp_pow.le (one_div_le_one_div_of_le hZlow_pos hpart)
              (one_div_nonneg.mpr hZ_pos.le) (pow_nonneg (Real.exp_pos _).le _)
      _ = (Base * Real.exp (-(β * ε))) ^ (4 * M ^ 4) := by
            rw [hZlow_inv, ← mul_pow, mul_comm Base]
  have hcomb :
      (∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links) ∂μ) ^ (4 * M ^ 4) ≤
        ((Base * Real.exp (-(β * ε))) ^ S.card) ^ (4 * M ^ 4) := by
    calc
      (∫ links, (∏ q ∈ S, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links) ∂μ) ^ (4 * M ^ 4)
        ≤ I₄ ^ S.card := hIS_pow
      _ ≤ ((Base * Real.exp (-(β * ε))) ^ (4 * M ^ 4)) ^ S.card :=
            pow_le_pow_left₀ hI4_nonneg hI4_pow S.card
      _ = ((Base * Real.exp (-(β * ε))) ^ S.card) ^ (4 * M ^ 4) := by
            rw [← pow_mul, mul_comm (4 * M ^ 4), pow_mul]
  have hpow4_pos : 0 < 4 * M ^ 4 := by positivity
  exact le_of_pow_le_pow_left₀ hpow4_pos.ne'
    (pow_nonneg (mul_nonneg hBase0 (Real.exp_pos _).le) _) hcomb

end JointPFinalSuppression

section OrientationParityPartitionAndHolder

private abbrev PlaqDirPair := {d : Fin 4 × Fin 4 // d.1 < d.2}

private abbrev PlaqCosetClass := PlaqDirPair × Bool × Bool

private theorem plaqCosetClass_card : Fintype.card PlaqCosetClass = 24 := by
  decide

private def classPerm (d : PlaqDirPair) : Equiv.Perm (Fin 4) :=
  if d.1 = (0, 1) then 1
  else if d.1 = (0, 2) then Equiv.swap 1 2
  else if d.1 = (0, 3) then Equiv.swap 1 3
  else if d.1 = (1, 2) then (Equiv.swap 0 1) * (Equiv.swap 1 2)
  else if d.1 = (1, 3) then (Equiv.swap 0 1) * (Equiv.swap 1 3)
  else (Equiv.swap 0 2) * (Equiv.swap 1 3)

private theorem classPerm_apply_01 (d : PlaqDirPair) :
    classPerm d 0 = d.1.1 ∧ classPerm d 1 = d.1.2 := by
  rcases d with ⟨⟨μ, ν⟩, hlt⟩
  fin_cases μ <;> fin_cases ν <;> (try exact absurd hlt (by decide)) <;> dsimp [classPerm] <;> decide

private def plaqDirClass (M : ℕ) [NeZero M]
    (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) : PlaqCosetClass :=
  if h : p.2.1 < p.2.2 then
    let d : PlaqDirPair := ⟨p.2, h⟩
    let π := classPerm d
    (d, decide ((p.1 (π 2)).val % 2 = 1), decide ((p.1 (π 3)).val % 2 = 1))
  else
    (⟨(0, 1), by decide⟩, false, false)

private def classShift (L : ℕ) (b₂ b₃ : Bool) : FourDimensionalTorusSite L :=
  fun α => if α = 2 ∧ b₂ then 1 else if α = 3 ∧ b₃ then 1 else 0

private lemma zmod_add_classShift_even_half
    (M : ℕ) [NeZero M] (x : ZMod (2 * M)) (b : Bool) (hb : decide (x.val % 2 = 1) = b) :
    ∃ k : Fin M, x + (if b then (-1 : ZMod (2 * M)) else 0) = ((2 * k.val : ℕ) : ZMod (2 * M)) := by
  have hM : 0 < M := NeZero.pos M
  have hx : x.val < 2 * M := ZMod.val_lt x
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hmod : x.val % 2 = 0 := by
      simp only [decide_eq_false_iff_not] at hb
      omega
    refine ⟨⟨x.val / 2, by omega⟩, ?_⟩
    have h2 : 2 * (x.val / 2) = x.val := by omega
    rw [h2, ZMod.natCast_zmod_val]
  · simp only [↓reduceIte]
    have hmod : x.val % 2 = 1 := by simpa using hb
    refine ⟨⟨(x.val - 1) / 2, by omega⟩, ?_⟩
    have h2 : 2 * ((x.val - 1) / 2) = x.val - 1 := by omega
    have hsub : (x.val - 1) + 1 = x.val := by omega
    have hcast : ((x.val - 1 : ℕ) : ZMod (2 * M)) + 1 = x := by
      have := congrArg (Nat.cast (R := ZMod (2 * M))) hsub
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
    rw [h2]
    linear_combination -hcast

private noncomputable def su3DefectEventSet
    (L : ℕ) (ε : ℝ) (Γ : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ∀ p ∈ Γ, ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}

private theorem su3DefectEventSet_measurable
    (L : ℕ) (ε : ℝ) (Γ : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) :
    MeasurableSet (su3DefectEventSet L ε Γ) := by
  have heq :
      su3DefectEventSet L ε Γ =
        ⋂ p ∈ Γ, {links : FourDimensionalGroupLinks SU3Matrix L |
          ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)} := by
    ext links
    simp [su3DefectEventSet]
  rw [heq]
  apply Finset.measurableSet_biInter
  intro p _
  refine measurableSet_le measurable_const (su3_class_cost_measurable.comp ?_)
  unfold fourDimensionalPlaquette
  have heval : ∀ y ρ, Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      links y ρ) := fun y ρ => (measurable_pi_apply ρ).comp (measurable_pi_apply y)
  exact (((heval p.1 p.2.1).mul (heval (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
    (heval (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul (heval p.1 p.2.2).inv

private theorem su3_coset_defect_exponential_suppression
    (M : ℕ) [NeZero M] (β : ℝ) (hβ1 : 1 ≤ β) {ε : ℝ} (hε : 0 < ε)
    (c : PlaqCosetClass)
    {Γc : Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)}
    (hΓc : ∀ p ∈ Γc, p ∈ fourDimensionalPlaquetteSet (2 * M) ∧ plaqDirClass M p = c) :
    ((su3PWilsonProb (2 * M) β (by linarith) (su3DefectEventSet (2 * M) ε Γc)).toReal) ≤
      (su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε))) ^ Γc.card := by
  have hβ0 : 0 ≤ β := by linarith
  let π := classPerm c.1
  let a : FourDimensionalTorusSite (2 * M) := classShift (2 * M) c.2.1 c.2.2
  let Tperm := su3PCoordPermEquiv (2 * M) (su3PAxisCoordEquiv (2 * M) π)
  let Tshift := su3PCoordPermEquiv (2 * M) (su3PSiteTranslateEquiv (2 * M) a)
  let T := Tperm.trans Tshift
  have hT_inv : ∀ f : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ,
      (∫ links, f (T links) ∂su3PWilsonProb (2 * M) β hβ0) =
        ∫ links, f links ∂su3PWilsonProb (2 * M) β hβ0 := by
    intro f
    have h1 := su3P_wilson_expectation_invariant (2 * M) β hβ0 Tshift
      (su3P_haar_coordPerm_measurePreserving (2 * M) _)
      (su3P_action_siteTranslate_invariant (2 * M) _ β) f
    have h2 := su3P_wilson_expectation_invariant (2 * M) β hβ0 Tperm
      (su3P_haar_coordPerm_measurePreserving (2 * M) _)
      (su3P_action_axisPerm_invariant (2 * M) π β) (fun links => f (Tshift links))
    simpa [T, MeasurableEquiv.trans_apply] using h2.trans h1
  let mapIdx (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) : PFinalIdx M :=
    let x2 : ZMod (2 * M) := p.1 (π 2) + (if c.2.1 then -1 else 0)
    let x3 : ZMod (2 * M) := p.1 (π 3) + (if c.2.2 then -1 else 0)
    (⟨x3.val / 2, by have := ZMod.val_lt x3; omega⟩,
     ⟨x2.val / 2, by have := ZMod.val_lt x2; omega⟩,
     p.1 (π 1), p.1 (π 0))
  have hmap_spec : ∀ (p : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) (_hp : p ∈ Γc) links,
      let q := mapIdx p
      su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 (T links) =
        su3PlaqCostEvent (2 * M) ε p.1 p.2.1 p.2.2 links := by
    intro p hp links
    rcases hΓc p hp with ⟨hpSet, hpClass⟩
    have hp_lt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hpSet).2
    have hclass : plaqDirClass M p = c := hpClass
    dsimp [plaqDirClass] at hclass
    rw [dif_pos hp_lt] at hclass
    have hd_eq : (⟨p.2, hp_lt⟩ : PlaqDirPair) = c.1 := congrArg Prod.fst hclass
    have hb2_eq : decide ((p.1 (classPerm ⟨p.2, hp_lt⟩ 2)).val % 2 = 1) = c.2.1 :=
      congrArg (fun z : PlaqCosetClass => z.2.1) hclass
    have hb3_eq : decide ((p.1 (classPerm ⟨p.2, hp_lt⟩ 3)).val % 2 = 1) = c.2.2 :=
      congrArg (fun z : PlaqCosetClass => z.2.2) hclass
    have hπ_eq : classPerm ⟨p.2, hp_lt⟩ = π := congrArg classPerm hd_eq
    rw [hπ_eq] at hb2_eq hb3_eq
    obtain ⟨k2, hk2⟩ := zmod_add_classShift_even_half M (p.1 (π 2)) c.2.1 hb2_eq
    obtain ⟨k3, hk3⟩ := zmod_add_classShift_even_half M (p.1 (π 3)) c.2.2 hb3_eq
    have h01 := classPerm_apply_01 c.1
    have hdir0 : π 0 = p.2.1 := by
      simpa [π, ← hd_eq] using h01.1
    have hdir1 : π 1 = p.2.2 := by
      simpa [π, ← hd_eq] using h01.2
    dsimp [su3P_E_final, mapIdx, T, MeasurableEquiv.trans_apply, Tshift]
    rw [su3PlaqCostEvent_siteTranslate]
    have hsite_add :
        (fun α : Fin 4 =>
          if α = 0 then p.1 (π 0)
          else if α = 1 then p.1 (π 1)
          else if α = 2 then
            ((2 * ((p.1 (π 2) + (if c.2.1 then -1 else 0)).val / 2) : ℕ) : ZMod (2 * M))
          else ((2 * ((p.1 (π 3) + (if c.2.2 then -1 else 0)).val / 2) : ℕ) : ZMod (2 * M))) + a =
          fun α => p.1 (π α) := by
      have h2' : ((2 * ((p.1 (π 2) + (if c.2.1 then -1 else 0)).val / 2) : ℕ) : ZMod (2 * M)) =
          p.1 (π 2) + (if c.2.1 then -1 else 0) := by
        have hM : 0 < M := NeZero.pos M
        have hval : (p.1 (π 2) + (if c.2.1 then -1 else 0)).val = 2 * k2.val := by
          rw [hk2, ZMod.val_natCast_of_lt (by have := k2.isLt; omega)]
        rw [hval, Nat.mul_div_right _ (by decide), hk2]
      have h3' : ((2 * ((p.1 (π 3) + (if c.2.2 then -1 else 0)).val / 2) : ℕ) : ZMod (2 * M)) =
          p.1 (π 3) + (if c.2.2 then -1 else 0) := by
        have hM : 0 < M := NeZero.pos M
        have hval : (p.1 (π 3) + (if c.2.2 then -1 else 0)).val = 2 * k3.val := by
          rw [hk3, ZMod.val_natCast_of_lt (by have := k3.isLt; omega)]
        rw [hval, Nat.mul_div_right _ (by decide), hk3]
      ext α
      fin_cases α
      · simp [a, classShift]
      · simp [a, classShift]
      · simp only [Pi.add_apply, h2', a, classShift]
        by_cases hcb : c.2.1 <;> simp [hcb]
      · simp only [Pi.add_apply, h3', a, classShift]
        by_cases hcb : c.2.2 <;> simp [hcb]
    rw [hsite_add]
    dsimp [Tperm]
    rw [su3PlaqCostEvent_axisPerm]
    have hsite_perm : su3PAxisSiteMap (2 * M) π (fun α => p.1 (π α)) = p.1 := by
      ext β; simp [su3PAxisSiteMap]
    rw [hsite_perm, hdir0, hdir1]
  have hmap_inj : Set.InjOn mapIdx (↑Γc) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hΓ₁ := hΓc p₁ hp₁
    have hΓ₂ := hΓc p₂ hp₂
    have hlt₁ : p₁.2.1 < p₁.2.2 := (Finset.mem_filter.mp hΓ₁.1).2
    have hlt₂ : p₂.2.1 < p₂.2.2 := (Finset.mem_filter.mp hΓ₂.1).2
    have hc₁ : plaqDirClass M p₁ = c := hΓ₁.2
    have hc₂ : plaqDirClass M p₂ = c := hΓ₂.2
    dsimp [plaqDirClass] at hc₁ hc₂
    rw [dif_pos hlt₁] at hc₁
    rw [dif_pos hlt₂] at hc₂
    have hd₁ : (⟨p₁.2, hlt₁⟩ : PlaqDirPair) = c.1 := congrArg Prod.fst hc₁
    have hd₂ : (⟨p₂.2, hlt₂⟩ : PlaqDirPair) = c.1 := congrArg Prod.fst hc₂
    have hdir : p₁.2 = p₂.2 := by
      have h1 : (⟨p₁.2, hlt₁⟩ : PlaqDirPair).1 = c.1.1 := congrArg Subtype.val hd₁
      have h2 : (⟨p₂.2, hlt₂⟩ : PlaqDirPair).1 = c.1.1 := congrArg Subtype.val hd₂
      exact h1.trans h2.symm
    have h0 : p₁.1 (π 0) = p₂.1 (π 0) := congrArg (fun q : PFinalIdx M => q.2.2.2) heq
    have h1 : p₁.1 (π 1) = p₂.1 (π 1) := congrArg (fun q : PFinalIdx M => q.2.2.1) heq
    have hb2₁ : decide ((p₁.1 (π 2)).val % 2 = 1) = c.2.1 := by
      have h := congrArg (fun z : PlaqCosetClass => z.2.1) hc₁
      simpa [congrArg classPerm hd₁] using h
    have hb2₂ : decide ((p₂.1 (π 2)).val % 2 = 1) = c.2.1 := by
      have h := congrArg (fun z : PlaqCosetClass => z.2.1) hc₂
      simpa [congrArg classPerm hd₂] using h
    have hb3₁ : decide ((p₁.1 (π 3)).val % 2 = 1) = c.2.2 := by
      have h := congrArg (fun z : PlaqCosetClass => z.2.2) hc₁
      simpa [congrArg classPerm hd₁] using h
    have hb3₂ : decide ((p₂.1 (π 3)).val % 2 = 1) = c.2.2 := by
      have h := congrArg (fun z : PlaqCosetClass => z.2.2) hc₂
      simpa [congrArg classPerm hd₂] using h
    obtain ⟨k2₁, hk2₁⟩ := zmod_add_classShift_even_half M (p₁.1 (π 2)) c.2.1 hb2₁
    obtain ⟨k2₂, hk2₂⟩ := zmod_add_classShift_even_half M (p₂.1 (π 2)) c.2.1 hb2₂
    obtain ⟨k3₁, hk3₁⟩ := zmod_add_classShift_even_half M (p₁.1 (π 3)) c.2.2 hb3₁
    obtain ⟨k3₂, hk3₂⟩ := zmod_add_classShift_even_half M (p₂.1 (π 3)) c.2.2 hb3₂
    have hM : 0 < M := NeZero.pos M
    have h2 : p₁.1 (π 2) = p₂.1 (π 2) := by
      have hv : ((p₁.1 (π 2) + (if c.2.1 then -1 else 0)).val / 2) =
          ((p₂.1 (π 2) + (if c.2.1 then -1 else 0)).val / 2) :=
        congrArg Fin.val (congrArg (fun q : PFinalIdx M => q.2.1) heq)
      have hv1 : (p₁.1 (π 2) + (if c.2.1 then -1 else 0)).val = 2 * k2₁.val := by
        rw [hk2₁, ZMod.val_natCast_of_lt (by have := k2₁.isLt; omega)]
      have hv2 : (p₂.1 (π 2) + (if c.2.1 then -1 else 0)).val = 2 * k2₂.val := by
        rw [hk2₂, ZMod.val_natCast_of_lt (by have := k2₂.isLt; omega)]
      rw [hv1, hv2] at hv
      have hk_eq : k2₁ = k2₂ := Fin.ext (by omega)
      have hadd_eq : p₁.1 (π 2) + (if c.2.1 then -1 else 0) =
          p₂.1 (π 2) + (if c.2.1 then -1 else 0) := by
        rw [hk2₁, hk2₂, hk_eq]
      exact add_right_cancel hadd_eq
    have h3 : p₁.1 (π 3) = p₂.1 (π 3) := by
      have hv : ((p₁.1 (π 3) + (if c.2.2 then -1 else 0)).val / 2) =
          ((p₂.1 (π 3) + (if c.2.2 then -1 else 0)).val / 2) :=
        congrArg Fin.val (congrArg (fun q : PFinalIdx M => q.1) heq)
      have hv1 : (p₁.1 (π 3) + (if c.2.2 then -1 else 0)).val = 2 * k3₁.val := by
        rw [hk3₁, ZMod.val_natCast_of_lt (by have := k3₁.isLt; omega)]
      have hv2 : (p₂.1 (π 3) + (if c.2.2 then -1 else 0)).val = 2 * k3₂.val := by
        rw [hk3₂, ZMod.val_natCast_of_lt (by have := k3₂.isLt; omega)]
      rw [hv1, hv2] at hv
      have hk_eq : k3₁ = k3₂ := Fin.ext (by omega)
      have hadd_eq : p₁.1 (π 3) + (if c.2.2 then -1 else 0) =
          p₂.1 (π 3) + (if c.2.2 then -1 else 0) := by
        rw [hk3₁, hk3₂, hk_eq]
      exact add_right_cancel hadd_eq
    have hsite : p₁.1 = p₂.1 := by
      ext α
      obtain ⟨β, rfl⟩ := π.surjective α
      fin_cases β <;> assumption
    exact Prod.ext hsite hdir
  let Sc : Finset (PFinalIdx M) := Γc.image mapIdx
  have hcardSc : Sc.card = Γc.card := Finset.card_image_of_injOn hmap_inj
  have hprob_eq :
      (su3PWilsonProb (2 * M) β hβ0 (su3DefectEventSet (2 * M) ε Γc)).toReal =
        ∫ links, (∏ q ∈ Sc, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links)
          ∂su3PWilsonProb (2 * M) β hβ0 := by
    have hind : (su3DefectEventSet (2 * M) ε Γc).indicator (1 : FourDimensionalGroupLinks SU3Matrix (2 * M) → ℝ) =
        fun links => ∏ p ∈ Γc, su3PlaqCostEvent (2 * M) ε p.1 p.2.1 p.2.2 links := by
      funext links
      by_cases hl : links ∈ su3DefectEventSet (2 * M) ε Γc
      · rw [Set.indicator_of_mem hl, Pi.one_apply]
        refine (Finset.prod_eq_one fun p hp => ?_).symm
        simp [su3PlaqCostEvent, hl p hp]
      · rw [Set.indicator_of_notMem hl]
        dsimp [su3DefectEventSet] at hl
        push_neg at hl
        rcases hl with ⟨p₀, hp₀, hlt⟩
        exact (Finset.prod_eq_zero hp₀ (by simp [su3PlaqCostEvent, not_le.mpr hlt])).symm
    have hm_int : (su3PWilsonProb (2 * M) β hβ0 (su3DefectEventSet (2 * M) ε Γc)).toReal =
        ∫ links, (∏ p ∈ Γc, su3PlaqCostEvent (2 * M) ε p.1 p.2.1 p.2.2 links)
          ∂su3PWilsonProb (2 * M) β hβ0 := by
      rw [← hind, MeasureTheory.integral_indicator_one (su3DefectEventSet_measurable (2 * M) ε Γc),
        Measure.real_def]
    rw [hm_int, ← hT_inv (fun links => ∏ q ∈ Sc, su3P_E_final M ε q.2.2.2 q.2.2.1 q.2.1 q.1 links)]
    refine integral_congr_ae (ae_of_all _ fun links => ?_)
    dsimp only [Sc]
    rw [Finset.prod_image (fun p₁ hp₁ p₂ hp₂ h => hmap_inj hp₁ hp₂ h)]
    refine (Finset.prod_congr rfl fun p hp => hmap_spec p hp links).symm
  rw [hprob_eq, ← hcardSc]
  exact su3_pfinal_subset_exponential_suppression M β hβ1 hε Sc

/-- Per-plaquette defect suppression factor for arbitrary multi-plaquette sets on even 4D tori:
`su3DefectPerPlaquetteWeight β ε = su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 24))`. -/
noncomputable def su3DefectPerPlaquetteWeight (β ε : ℝ) : ℝ :=
  su3WeakCouplingEntropyCoeff β * Real.exp (-(β * ε / 24))

theorem su3_defect_per_plaquette_weight_nonneg (β ε : ℝ) :
    0 ≤ su3DefectPerPlaquetteWeight β ε := by
  unfold su3DefectPerPlaquetteWeight su3WeakCouplingEntropyCoeff
  have hc : 0 < su3HaarBallLowerCoeff := su3_haar_ball_lower_coeff_pos
  positivity

/-- **L-uniform joint multi-plaquette exponential defect-set bound** on even 4D tori `L = 2 * M`:
for every `M ≥ 1`, every `β ≥ 1`, every threshold `ε > 0`, and EVERY finite subset
`Γ ⊆ fourDimensionalPlaquetteSet (2 * M)` (with arbitrary shared links/corners),
`P_{2M,β}(∀ p ∈ Γ, ε ≤ su3ClassCost (P_p)) ≤ (su3DefectPerPlaquetteWeight β ε) ^ Γ.card`.
Proved by decomposing `Γ` into the `6 × 4 = 24` `(orientation, even-transverse parity)` cosets,
applying 24-way generalized Hölder (`ENNReal.lintegral_prod_norm_pow_le`), and bounding each coset
by heterogeneous 4D site-hyperplane chessboard RP (`het_chessboard_full_circle` and
`het_chessboard_even_finM`). -/
theorem su3_wilson_even_torus_joint_defect_set_exponential_suppression
    (M : ℕ) [NeZero M] (β : ℝ) (hβ1 : 1 ≤ β) {ε : ℝ} (hε : 0 < ε)
    {Γ : Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)}
    (hΓ : Γ ⊆ fourDimensionalPlaquetteSet (2 * M)) :
    ((((su3FiniteWilsonProbability (2 * M) β (by linarith) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
        {links | ∀ p ∈ Γ,
          ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal) ≤
      (su3DefectPerPlaquetteWeight β ε) ^ Γ.card := by
  have hβ0 : 0 ≤ β := by linarith
  let μ := su3PWilsonProb (2 * M) β hβ0
  letI : IsProbabilityMeasure μ := by dsimp [μ, su3PWilsonProb]; infer_instance
  let Γc : PlaqCosetClass → Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :=
    fun c => Γ.filter (fun p => plaqDirClass M p = c)
  let f : PlaqCosetClass → FourDimensionalGroupLinks SU3Matrix (2 * M) → ENNReal :=
    fun c => (su3DefectEventSet (2 * M) ε (Γc c)).indicator 1
  have hf_meas : ∀ c ∈ (Finset.univ : Finset PlaqCosetClass), AEMeasurable (f c) μ := fun c _ =>
    (measurable_const.indicator (su3DefectEventSet_measurable (2 * M) ε (Γc c))).aemeasurable
  have hp_sum : ∑ _c ∈ (Finset.univ : Finset PlaqCosetClass), ((1 : ℝ) / 24) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, plaqCosetClass_card, nsmul_eq_mul]
    norm_num
  have hholder := ENNReal.lintegral_prod_norm_pow_le (μ := μ)
    (Finset.univ : Finset PlaqCosetClass) hf_meas hp_sum (fun _ _ => by norm_num)
  have hprod_lhs :
      (∫⁻ links, (∏ c ∈ (Finset.univ : Finset PlaqCosetClass), f c links ^ ((1 : ℝ) / 24)) ∂μ) =
        μ (su3DefectEventSet (2 * M) ε Γ) := by
    have hfun : (fun links => ∏ c ∈ (Finset.univ : Finset PlaqCosetClass), f c links ^ ((1 : ℝ) / 24)) =
        (su3DefectEventSet (2 * M) ε Γ).indicator 1 := by
      funext links
      have hrpow : ∀ c, f c links ^ ((1 : ℝ) / 24) = f c links := by
        intro c
        dsimp [f]
        by_cases hl : links ∈ su3DefectEventSet (2 * M) ε (Γc c)
        · simp [Set.indicator_of_mem hl]
        · simp [Set.indicator_of_notMem hl]
      simp_rw [hrpow]
      by_cases hall : links ∈ su3DefectEventSet (2 * M) ε Γ
      · rw [Set.indicator_of_mem hall]
        refine Finset.prod_eq_one fun c _ => ?_
        have hsub : links ∈ su3DefectEventSet (2 * M) ε (Γc c) := fun p hp =>
          hall p (Finset.mem_filter.mp hp).1
        simp [f, Set.indicator_of_mem hsub]
      · rw [Set.indicator_of_notMem hall]
        dsimp [su3DefectEventSet] at hall
        push_neg at hall
        rcases hall with ⟨p₀, hp₀, hlt⟩
        have hnot : links ∉ su3DefectEventSet (2 * M) ε (Γc (plaqDirClass M p₀)) := by
          intro hmem
          have hp₀_c : p₀ ∈ Γc (plaqDirClass M p₀) := Finset.mem_filter.mpr ⟨hp₀, rfl⟩
          exact (not_le.mpr hlt) (hmem p₀ hp₀_c)
        exact Finset.prod_eq_zero (Finset.mem_univ (plaqDirClass M p₀))
          (by simp [f, Set.indicator_of_notMem hnot])
    rw [hfun, MeasureTheory.lintegral_indicator_one (su3DefectEventSet_measurable (2 * M) ε Γ)]
  have hprod_rhs : ∀ c : PlaqCosetClass, (∫⁻ links, f c links ∂μ) = μ (su3DefectEventSet (2 * M) ε (Γc c)) :=
    fun c => MeasureTheory.lintegral_indicator_one (su3DefectEventSet_measurable (2 * M) ε (Γc c))
  rw [hprod_lhs] at hholder
  simp_rw [hprod_rhs] at hholder
  have hμ_all_ne_top : μ (su3DefectEventSet (2 * M) ε Γ) ≠ ⊤ := measure_ne_top μ _
  have hμ_prod_ne_top : (∏ c : PlaqCosetClass, μ (su3DefectEventSet (2 * M) ε (Γc c)) ^ ((1 : ℝ) / 24)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun c _ => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have htoReal :
      (μ (su3DefectEventSet (2 * M) ε Γ)).toReal ≤
        ∏ c : PlaqCosetClass, ((μ (su3DefectEventSet (2 * M) ε (Γc c))).toReal) ^ ((1 : ℝ) / 24) := by
    have h1 := ENNReal.toReal_mono hμ_prod_ne_top hholder
    rw [ENNReal.toReal_prod] at h1
    simpa [ENNReal.toReal_rpow] using h1
  let Base : ℝ := su3WeakCouplingEntropyCoeff β
  have hBase_ge1 : 1 ≤ Base := by
    have hc_pos : 0 < su3HaarBallLowerCoeff := su3_haar_ball_lower_coeff_pos
    have hc_le1 : su3HaarBallLowerCoeff ≤ 1 := su3_haar_ball_lower_coeff_le_one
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
  have hBase0 : 0 ≤ Base := by linarith
  have hcoset_bound : ∀ c : PlaqCosetClass,
      ((μ (su3DefectEventSet (2 * M) ε (Γc c))).toReal) ^ ((1 : ℝ) / 24) ≤
        (su3DefectPerPlaquetteWeight β ε) ^ (Γc c).card := by
    intro c
    have hcos := su3_coset_defect_exponential_suppression M β hβ1 hε c
      (fun p hp => ⟨hΓ (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
    have hrpow :
        ((μ (su3DefectEventSet (2 * M) ε (Γc c))).toReal) ^ ((1 : ℝ) / 24) ≤
          ((Base * Real.exp (-(β * ε))) ^ (Γc c).card) ^ ((1 : ℝ) / 24) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hcos (by norm_num)
    have hbase_rpow : Base ^ ((1 : ℝ) / 24) ≤ Base := by
      calc
        Base ^ ((1 : ℝ) / 24) ≤ Base ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hBase_ge1 (by norm_num)
        _ = Base := Real.rpow_one Base
    have hexp_rpow : Real.exp (-(β * ε)) ^ ((1 : ℝ) / 24) = Real.exp (-(β * ε / 24)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have halg :
        ((Base * Real.exp (-(β * ε))) ^ (Γc c).card) ^ ((1 : ℝ) / 24) =
          (Base ^ ((1 : ℝ) / 24) * Real.exp (-(β * ε)) ^ ((1 : ℝ) / 24)) ^ (Γc c).card := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hBase0 (Real.exp_pos _).le),
        mul_comm ((Γc c).card : ℝ), Real.rpow_mul (mul_nonneg hBase0 (Real.exp_pos _).le),
        Real.rpow_natCast, Real.mul_rpow hBase0 (Real.exp_pos _).le]
    have hterm_le :
        (Base ^ ((1 : ℝ) / 24) * Real.exp (-(β * ε)) ^ ((1 : ℝ) / 24)) ^ (Γc c).card ≤
          (su3DefectPerPlaquetteWeight β ε) ^ (Γc c).card := by
      dsimp [su3DefectPerPlaquetteWeight, Base]
      rw [hexp_rpow]
      exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hBase0 _) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right hbase_rpow (Real.exp_pos _).le) _
    exact hrpow.trans (halg ▸ hterm_le)
  have hsum_card : ∑ c : PlaqCosetClass, (Γc c).card = Γ.card := by
    dsimp only [Γc]
    simp only [Finset.card_eq_sum_ones]
    exact Finset.sum_fiberwise_of_maps_to (s := Γ) (t := (Finset.univ : Finset PlaqCosetClass))
      (g := fun p => plaqDirClass M p) (fun p _ => Finset.mem_univ (plaqDirClass M p))
      (fun _ => 1)
  calc
    ((((su3FiniteWilsonProbability (2 * M) β (by linarith) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
        {links | ∀ p ∈ Γ,
          ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal)
      ≤ ∏ c : PlaqCosetClass, ((μ (su3DefectEventSet (2 * M) ε (Γc c))).toReal) ^ ((1 : ℝ) / 24) := htoReal
    _ ≤ ∏ c : PlaqCosetClass, (su3DefectPerPlaquetteWeight β ε) ^ (Γc c).card :=
          Finset.prod_le_prod (fun c _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
            (fun c _ => hcoset_bound c)
    _ = (su3DefectPerPlaquetteWeight β ε) ^ (∑ c : PlaqCosetClass, (Γc c).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ = (su3DefectPerPlaquetteWeight β ε) ^ Γ.card := by rw [hsum_card]

/-- Even-`L` wrapper for `su3_wilson_even_torus_joint_defect_set_exponential_suppression`. -/
theorem su3_wilson_even_L_joint_defect_set_exponential_suppression
    (L : ℕ) [NeZero L] (hEven : Even L) (β : ℝ) (hβ1 : 1 ≤ β) {ε : ℝ} (hε : 0 < ε)
    {Γ : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)}
    (hΓ : Γ ⊆ fourDimensionalPlaquetteSet L) :
    ((((su3FiniteWilsonProbability L β (by linarith) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L))
        {links | ∀ p ∈ Γ,
          ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal) ≤
      (su3DefectPerPlaquetteWeight β ε) ^ Γ.card := by
  obtain ⟨M, rfl⟩ := hEven
  haveI : NeZero M := ⟨fun hM0 => by subst hM0; exact (NeZero.ne (0 + 0)) rfl⟩
  suffices h : ∀ (L' : ℕ) [NeZero L'] (hEq : L' = 2 * M)
      {Δ : Finset (FourDimensionalTorusSite L' × Fin 4 × Fin 4)}
      (hΔ : Δ ⊆ fourDimensionalPlaquetteSet L'),
      ((((su3FiniteWilsonProbability L' β (by linarith) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L')) :
        Measure (FourDimensionalGroupLinks SU3Matrix L'))
          {links | ∀ p ∈ Δ,
            ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal) ≤
        (su3DefectPerPlaquetteWeight β ε) ^ Δ.card from
    h (M + M) (two_mul M).symm hΓ
  intro L' _ hEq Δ hΔ
  subst hEq
  exact su3_wilson_even_torus_joint_defect_set_exponential_suppression M β hβ1 hε hΔ

end OrientationParityPartitionAndHolder

section PeierlsContourCrossover

/-- Explicit large-coupling threshold `β₀(ε) ≥ 1` above which `257 ^ 2` lattice-animal
contour branching entropy is beaten by the per-plaquette `SU(3)` chessboard weight
(`257 ^ 2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / 2`).
Derived algebraically from `Real.pow_div_factorial_le_exp` at Taylor degree `65`. -/
noncomputable def su3PeierlsCrossoverBeta (ε : ℝ) : ℝ :=
  max 1 ((Nat.factorial 65 : ℝ) * 24 ^ 65 *
    (2 * (257 : ℝ) ^ 2 * (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64) /
    ε ^ 65)

theorem su3_peierls_crossover_beta_ge_one (ε : ℝ) :
    1 ≤ su3PeierlsCrossoverBeta ε :=
  le_max_left 1 _

/-- **Explicit Peierls entropy domination above crossover:**
for every `ε > 0` and every `β ≥ su3PeierlsCrossoverBeta ε`,
`(257 : ℝ) ^ 2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / 2`. -/
theorem su3_peierls_entropy_domination_of_ge_crossover
    {ε β : ℝ} (hε : 0 < ε) (hβ : su3PeierlsCrossoverBeta ε ≤ β) :
    (257 : ℝ) ^ 2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / 2 := by
  have hc_pos : 0 < su3HaarBallLowerCoeff := su3_haar_ball_lower_coeff_pos
  have hβ1 : 1 ≤ β := (su3_peierls_crossover_beta_ge_one ε).trans hβ
  have hβ0 : 0 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  let A₀ : ℝ := 2 * (257 : ℝ) ^ 2 * (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
  have hcrit : (Nat.factorial 65 : ℝ) * 24 ^ 65 * A₀ / ε ^ 65 ≤ β :=
    (le_max_right 1 _).trans hβ
  have hmul : (Nat.factorial 65 : ℝ) * 24 ^ 65 * A₀ ≤ β * ε ^ 65 :=
    (div_le_iff₀ (pow_pos hε 65)).mp hcrit
  have htaylor : (β * ε / 24) ^ 65 / (Nat.factorial 65 : ℝ) ≤ Real.exp (β * ε / 24) :=
    Real.pow_div_factorial_le_exp (β * ε / 24) (div_nonneg (mul_nonneg hβ0 hε.le) (by norm_num)) 65
  have hpoly : A₀ * β ^ 64 ≤ (β * ε / 24) ^ 65 / (Nat.factorial 65 : ℝ) := by
    have hfac_pos : (0 : ℝ) < (24 : ℝ) ^ 65 * (Nat.factorial 65 : ℝ) := by positivity
    rw [div_pow, div_div, le_div_iff₀ hfac_pos]
    calc
      A₀ * β ^ 64 * ((24 : ℝ) ^ 65 * (Nat.factorial 65 : ℝ))
        = ((Nat.factorial 65 : ℝ) * 24 ^ 65 * A₀) * β ^ 64 := by ring
      _ ≤ (β * ε ^ 65) * β ^ 64 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hβ0 64)
      _ = (β * ε) ^ 65 := by ring
  have hexp_ge : A₀ * β ^ 64 ≤ Real.exp (β * ε / 24) := hpoly.trans htaylor
  have hexp_inv : A₀ * β ^ 64 * Real.exp (-(β * ε / 24)) ≤ 1 := by
    rw [Real.exp_neg]
    calc
      A₀ * β ^ 64 * (Real.exp (β * ε / 24))⁻¹
        ≤ Real.exp (β * ε / 24) * (Real.exp (β * ε / 24))⁻¹ :=
          mul_le_mul_of_nonneg_right hexp_ge (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hrew :
      2 * ((257 : ℝ) ^ 2 * su3DefectPerPlaquetteWeight β ε) =
        A₀ * β ^ 64 * Real.exp (-(β * ε / 24)) := by
    dsimp [su3DefectPerPlaquetteWeight, su3WeakCouplingEntropyCoeff, A₀]
    rw [mul_pow (6 : ℝ) β 64]
    ring
  linarith

/-- Rooted connected 4D lattice-plaquette contours on `FourDimensionalTorusSite L × Fin 4 × Fin 4`
containing `root`, reusing `nativeConnectedPolymers` from `YangMills.NativeSU2WilsonConnectedWalk`
(shared geometric carrier: `NativePlaquetteIndex L = FourDimensionalTorusSite L × Fin 4 × Fin 4`). -/
noncomputable def su3ConnectedRootedContours
    (L : ℕ) [NeZero L] (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Finset (Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) := by
  classical
  exact (Finset.univ : Finset (Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4))).filter
    (fun γ => γ ∈ nativeConnectedPolymers L ∧ root ∈ γ)

theorem su3_connected_contour_subset_plaquettes
    {L : ℕ} [NeZero L] {γ : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)}
    (hγ : γ ∈ nativeConnectedPolymers L) :
    γ ⊆ fourDimensionalPlaquetteSet L := by
  classical
  rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset] at hγ
  exact hγ.1

/-- **Size-graded Peierls contour union bound above crossover** (uniform in `M ≥ 1`):
for every `ε > 0`, `β ≥ su3PeierlsCrossoverBeta ε`, `root`, and contour size `n + 1`,
the sum of defect probabilities over all connected lattice contours through `root` of size `n + 1`
is bounded by `su3DefectPerPlaquetteWeight β ε * (1 / 2) ^ n`. -/
theorem su3_wilson_even_torus_connected_contour_size_sum_le
    (M : ℕ) [NeZero M] {ε β : ℝ} (hε : 0 < ε) (hβ : su3PeierlsCrossoverBeta ε ≤ β)
    (root : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) (n : ℕ) :
    ∑ γ ∈ (su3ConnectedRootedContours (2 * M) root).filter (fun γ => γ.card = n + 1),
      ((((su3FiniteWilsonProbability (2 * M) β
          (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
          {links | ∀ p ∈ γ,
            ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal) ≤
      su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ n := by
  classical
  have hβ1 : 1 ≤ β := (su3_peierls_crossover_beta_ge_one ε).trans hβ
  let w : ℝ := su3DefectPerPlaquetteWeight β ε
  have hw0 : 0 ≤ w := su3_defect_per_plaquette_weight_nonneg β ε
  have hdom : (257 : ℝ) ^ 2 * w ≤ 1 / 2 := su3_peierls_entropy_domination_of_ge_crossover hε hβ
  let F : Finset (Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)) :=
    (su3ConnectedRootedContours (2 * M) root).filter (fun γ => γ.card = n + 1)
  have hterm : ∀ γ ∈ F,
      ((((su3FiniteWilsonProbability (2 * M) β (by linarith) : _) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
          {links | ∀ p ∈ γ,
            ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal) ≤
        w ^ (n + 1) := by
    intro γ hγF
    have h1 := Finset.mem_filter.mp hγF
    have h2 := Finset.mem_filter.mp h1.1
    have hsub : γ ⊆ fourDimensionalPlaquetteSet (2 * M) :=
      su3_connected_contour_subset_plaquettes h2.2.1
    have hb := su3_wilson_even_torus_joint_defect_set_exponential_suppression M β hβ1 hε hsub
    simpa [w, h1.2] using hb
  have hcardF : F.card ≤ 257 ^ (2 * n) := by
    have hEq : F = (Finset.univ : Finset (Finset (NativePlaquetteIndex (2 * M)))).filter
        (fun γ => root ∈ γ ∧ γ ∈ nativeConnectedPolymers (2 * M) ∧ γ.card = n + 1) := by
      ext γ
      simp [F, su3ConnectedRootedContours, and_left_comm, and_comm]
    rw [hEq]
    exact NativeWalk.nativeConnectedPolymer_card_through_le root n
  calc
    ∑ γ ∈ F,
        ((((su3FiniteWilsonProbability (2 * M) β (by linarith) : _) :
          Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
            {links | ∀ p ∈ γ,
              ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal)
      ≤ ∑ _γ ∈ F, w ^ (n + 1) := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * w ^ (n + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((257 ^ (2 * n) : ℕ) : ℝ) * w ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (pow_nonneg hw0 _)
    _ = w * ((257 : ℝ) ^ 2 * w) ^ n := by
          push_cast
          rw [pow_mul, mul_pow, pow_succ]
          ring
    _ ≤ w * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (by norm_num) hw0) hdom n) hw0

/-- **Full connected lattice-contour Peierls union bound above crossover** (uniform in all `M ≥ 1`):
for every `ε > 0`, every `β ≥ su3PeierlsCrossoverBeta ε`, and every `root`,
the sum of defect probabilities over ALL connected lattice contours through `root` satisfies
`∑ γ ∈ su3ConnectedRootedContours (2 * M) root, P_{2M,β}(DefectEvent γ) ≤ 2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / 257 ^ 2 < 1`. -/
theorem su3_wilson_even_torus_rooted_connected_contour_peierls_sum_le
    (M : ℕ) [NeZero M] {ε β : ℝ} (hε : 0 < ε) (hβ : su3PeierlsCrossoverBeta ε ≤ β)
    (root : FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) :
    (∑ γ ∈ su3ConnectedRootedContours (2 * M) root,
      ((((su3FiniteWilsonProbability (2 * M) β
          (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
        Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
          {links | ∀ p ∈ γ,
            ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal)) ≤
      2 * su3DefectPerPlaquetteWeight β ε ∧
      2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / (257 : ℝ) ^ 2 := by
  classical
  let w : ℝ := su3DefectPerPlaquetteWeight β ε
  have hw0 : 0 ≤ w := su3_defect_per_plaquette_weight_nonneg β ε
  have hdom : (257 : ℝ) ^ 2 * w ≤ 1 / 2 := su3_peierls_entropy_domination_of_ge_crossover hε hβ
  let N : ℕ := Fintype.card (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)
  have hmaps : ∀ γ ∈ su3ConnectedRootedContours (2 * M) root, γ.card - 1 ∈ Finset.range N := by
    intro γ hγ
    have hroot : root ∈ γ := (Finset.mem_filter.mp hγ).2.2
    have hpos : 0 < γ.card := Finset.card_pos.mpr ⟨root, hroot⟩
    have hle : γ.card ≤ N := Finset.card_le_univ γ
    rw [Finset.mem_range]
    omega
  let term : Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4) → ℝ := fun γ =>
    ((((su3FiniteWilsonProbability (2 * M) β
        (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M))) :
      Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
        {links | ∀ p ∈ γ,
          ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal)
  have hfib : (∑ γ ∈ su3ConnectedRootedContours (2 * M) root, term γ) =
      ∑ n ∈ Finset.range N, ∑ γ ∈ (su3ConnectedRootedContours (2 * M) root).filter
        (fun γ => γ.card - 1 = n), term γ := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps term).symm
  have hgeom : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n ≤ 2 := by
    have hrec : ∀ m : ℕ, ∑ n ∈ Finset.range m, (1 / 2 : ℝ) ^ n = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [hrec N]
    have hnonneg : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
    linarith
  have hsum_le : (∑ γ ∈ su3ConnectedRootedContours (2 * M) root, term γ) ≤ 2 * w := by
    rw [hfib]
    calc
      ∑ n ∈ Finset.range N, ∑ γ ∈ (su3ConnectedRootedContours (2 * M) root).filter
          (fun γ => γ.card - 1 = n), term γ
        ≤ ∑ n ∈ Finset.range N, w * (1 / 2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hfilter_eq : (su3ConnectedRootedContours (2 * M) root).filter (fun γ => γ.card - 1 = n) =
                (su3ConnectedRootedContours (2 * M) root).filter (fun γ => γ.card = n + 1) := by
              ext γ
              simp only [Finset.mem_filter, su3ConnectedRootedContours]
              constructor
              · rintro ⟨⟨h1, h2⟩, hcard⟩
                have hpos : 0 < γ.card := Finset.card_pos.mpr ⟨root, h2.2⟩
                exact ⟨⟨h1, h2⟩, by omega⟩
              · rintro ⟨h1, hcard⟩
                exact ⟨h1, by omega⟩
            rw [hfilter_eq]
            exact su3_wilson_even_torus_connected_contour_size_sum_le M hε hβ root n
      _ = w * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by rw [Finset.mul_sum]
      _ ≤ w * 2 := mul_le_mul_of_nonneg_left hgeom hw0
      _ = 2 * w := mul_comm w 2
  refine ⟨hsum_le, ?_⟩
  have h257 : (0 : ℝ) < (257 : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ h257]
  linarith

/-- Even-`L` wrapper for `su3_wilson_even_torus_rooted_connected_contour_peierls_sum_le`. -/
theorem su3_wilson_even_L_rooted_connected_contour_peierls_sum_le
    (L : ℕ) [NeZero L] (hEven : Even L) {ε β : ℝ} (hε : 0 < ε)
    (hβ : su3PeierlsCrossoverBeta ε ≤ β)
    (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    (∑ γ ∈ su3ConnectedRootedContours L root,
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L))
          {links | ∀ p ∈ γ,
            ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal)) ≤
      2 * su3DefectPerPlaquetteWeight β ε ∧
      2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / (257 : ℝ) ^ 2 := by
  obtain ⟨M, rfl⟩ := hEven
  haveI : NeZero M := ⟨fun hM0 => by subst hM0; exact (NeZero.ne (0 + 0)) rfl⟩
  suffices h : ∀ (L' : ℕ) [NeZero L'] (hEq : L' = 2 * M)
      (r' : FourDimensionalTorusSite L' × Fin 4 × Fin 4),
      (∑ γ ∈ su3ConnectedRootedContours L' r',
        ((((su3FiniteWilsonProbability L' β
            (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L')) :
          Measure (FourDimensionalGroupLinks SU3Matrix L'))
            {links | ∀ p ∈ γ,
              ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}).toReal)) ≤
        2 * su3DefectPerPlaquetteWeight β ε ∧
        2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / (257 : ℝ) ^ 2 from
    h (M + M) (two_mul M).symm root
  intro L' _ hEq r'
  subst hEq
  exact su3_wilson_even_torus_rooted_connected_contour_peierls_sum_le M hε hβ r'

end PeierlsContourCrossover

end RequestProject.YangMills

