import Mathlib
import AgdaMirror.Moonshine

/-! Original JMD prime-acquisition specimen: finite block-cost and Bellman lemmas.
The Agda companion and independently evaluated fixture are at
https://github.com/chboishabba/dashi_agda/commit/ae0eefb82aeacc51eb0bbf78a154e199d0a4a8da
No claim about arbitrary interleaved words, group normalization, native clock,
or uniform SAT witness discovery. -/
namespace AgdaMirror.JMDMonsterAcquisition

/-- All unit edges of a one-coordinate chain are numbered from zero. -/
def blockEdges : List Nat → Finset Nat
  | [] => ∅
  | n :: ns => Finset.range n ∪ blockEdges ns

def blockMax : List Nat → Nat
  | [] => 0
  | n :: ns => max n (blockMax ns)

/-- Exact shared cost in one fibre: union of initial segments is the longest. -/
theorem blockEdges_eq_range (ns : List Nat) :
    blockEdges ns = Finset.range (blockMax ns) := by
  induction ns with
  | nil => simp [blockEdges, blockMax]
  | cons n ns ih =>
    simp only [blockEdges, blockMax, ih]
    ext k
    simp only [Finset.mem_union, Finset.mem_range]
    by_cases h : n ≤ blockMax ns
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left (by omega : blockMax ns ≤ n)]
      omega

theorem blockCost_exact (ns : List Nat) :
    (blockEdges ns).card = blockMax ns := by
  rw [blockEdges_eq_range, Finset.card_range]

/-- Nonempty finite decision tree. Choice is alternative; both is a
    disjoint-subproblem sum. Disjointness must be proved by the caller. -/
inductive CostTree where
  | leaf : Nat → CostTree
  | choice : CostTree → CostTree → CostTree
  | both : CostTree → CostTree → CostTree

def optimum : CostTree → Nat
  | .leaf n => n
  | .choice l r => min (optimum l) (optimum r)
  | .both l r => optimum l + optimum r

inductive Realizes : CostTree → Nat → Prop where
  | leaf (n : Nat) : Realizes (.leaf n) n
  | left {l r n} : Realizes l n → Realizes (.choice l r) n
  | right {l r n} : Realizes r n → Realizes (.choice l r) n
  | both {l r n m} : Realizes l n → Realizes r m →
      Realizes (.both l r) (n + m)

/-- Every admissible policy costs at least the Bellman value. -/
theorem optimum_lower {t : CostTree} {n : Nat} (h : Realizes t n) :
    optimum t ≤ n := by
  induction h with
  | leaf n => exact le_rfl
  | left h ih => exact le_trans (min_le_left _ _) ih
  | right h ih => exact le_trans (min_le_right _ _) ih
  | both h₁ h₂ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂

/-- The finite Bellman value is attained, not just a lower bound. -/
theorem optimum_realizes (t : CostTree) : Realizes t (optimum t) := by
  induction t with
  | leaf n => exact Realizes.leaf n
  | choice l r hl hr =>
    by_cases h : optimum l ≤ optimum r
    · rw [optimum, min_eq_left h]
      exact Realizes.left hl
    · rw [optimum, min_eq_right (by omega : optimum r ≤ optimum l)]
      exact Realizes.right hr
  | both l r hl hr => exact Realizes.both hl hr

theorem optimum_exact (t : CostTree) :
    Realizes t (optimum t) ∧ ∀ n, Realizes t n → optimum t ≤ n :=
  ⟨optimum_realizes t, fun _ h => optimum_lower h⟩

/-! Unit-grid rank-cut certificates and binary hierarchy accounting.
The executable subset search is in the Agda companion repository.
Neither theorem assumes that a greedy hierarchy is optimal. -/
abbrev Grid (d : Nat) := Fin d → Nat

def gridRank {d : Nat} (v : Grid d) : Nat := ∑ i, v i

def gridMeet {d : Nat} (u v : Grid d) : Grid d :=
  fun i => min (u i) (v i)

/-- A shared predecessor cannot exceed the meet rank. -/
theorem predecessor_rank_le_meet {d : Nat} {p u v : Grid d}
    (hu : ∀ i, p i ≤ u i) (hv : ∀ i, p i ≤ v i) :
    gridRank p ≤ gridRank (gridMeet u v) := by
  unfold gridRank gridMeet
  exact Finset.sum_le_sum (fun i _ => le_min (hu i) (hv i))

/-- Two demands separated at rank r cannot use the same rank-r node. -/
theorem rank_cut_separated {d : Nat} {r : Nat} {p u v : Grid d}
    (hp : gridRank p = r) (hu : ∀ i, p i ≤ u i)
    (hv : ∀ i, p i ≤ v i) (hsep : gridRank (gridMeet u v) < r) :
    False := by
  have h := predecessor_rank_le_meet hu hv
  omega

/-- All certified witness pairs (rank, demand) inject into the network
    by their actual rank-crossing vertex. Different ranks also separate.
    The caller must supply crossings from the original unit-step paths. -/
theorem rank_cut_card_le {d : Nat}
    (W : Finset (Nat × Grid d)) (N : Finset (Grid d))
    (crossing : Nat × Grid d → Grid d)
    (mem : ∀ a ∈ W, crossing a ∈ N)
    (hr : ∀ a ∈ W, gridRank (crossing a) = a.1)
    (below : ∀ a ∈ W, ∀ i, crossing a i ≤ a.2 i)
    (sep : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → a.1 = b.1 →
      gridRank (gridMeet a.2 b.2) < a.1) :
    W.card ≤ N.card := by
  classical
  apply Finset.card_le_card_of_injOn crossing mem
  intro a ha b hb heq
  by_contra hne
  have hrs : a.1 = b.1 := (hr a ha).symm.trans
    ((congrArg gridRank heq).trans (hr b hb))
  apply rank_cut_separated (hr a ha) (below a ha)
    (fun i => by rw [heq]; exact below b hb i) (sep a ha b hb hne hrs)

/-- Local signed accounting for a binary branch. Increasing the
    branch rank by delta reduces total incoming-plus-outgoing cost
    by delta, provided the new point stays between parent and children. -/
theorem binary_branch_raise (p b b' l r : Int)
    (h : b ≤ b') :
    (b' - p) + (l - b') + (r - b') ≤
      (b - p) + (l - b) + (r - b) := by omega

/-- A binary hierarchy of rank-labelled vertices, with a root-to-node
    entry charged separately. Signed telescoping avoids truncated subtraction. -/
inductive RankHierarchy where
  | terminal : Int → RankHierarchy
  | branch : Int → RankHierarchy → RankHierarchy → RankHierarchy

def rootRank : RankHierarchy → Int
  | .terminal r => r
  | .branch r _ _ => r

def terminalRanks : RankHierarchy → Int
  | .terminal r => r
  | .branch _ a b => terminalRanks a + terminalRanks b

def branchRanks : RankHierarchy → Int
  | .terminal _ => 0
  | .branch r a b => r + branchRanks a + branchRanks b

def edgeCost : RankHierarchy → Int
  | .terminal _ => 0
  | .branch r a b =>
      rootRank a - r + (rootRank b - r) + edgeCost a + edgeCost b

theorem hierarchy_telescopes (t : RankHierarchy) :
    rootRank t + edgeCost t = terminalRanks t - branchRanks t := by
  induction t with
  | terminal r => simp [rootRank, edgeCost, terminalRanks, branchRanks]
  | branch r a b ha hb =>
    simp only [rootRank, edgeCost, terminalRanks, branchRanks]
    omega

/-- Three demands can be pairwise compatible but collectively incompatible. -/
theorem triple_rank_separated {d : Nat} {r : Nat} {p a b c : Grid d}
    (hr : gridRank p = r) (ha : ∀ i, p i ≤ a i)
    (hb : ∀ i, p i ≤ b i) (hc : ∀ i, p i ≤ c i)
    (hsep : gridRank (gridMeet (gridMeet a b) c) < r) : False := by
  have h := predecessor_rank_le_meet
    (u := gridMeet a b) (v := c) (p := p)
    (fun i => le_min (ha i) (hb i)) hc
  omega

/-- A triple certificate guarantees at least two distinct crossing vertices. -/
theorem triple_crossings_not_all_equal {d : Nat} {r : Nat}
    {p q s a b c : Grid d}
    (hr : gridRank p = r)
    (ha : ∀ i, p i ≤ a i) (hb : ∀ i, q i ≤ b i)
    (hc : ∀ i, s i ≤ c i)
    (hsep : gridRank (gridMeet (gridMeet a b) c) < r) :
    p ≠ q ∨ p ≠ s := by
  by_cases hq : p = q
  · right
    intro hs
    apply triple_rank_separated hr ha
      (fun i => by rw [hq]; exact hb i)
      (fun i => by rw [hs]; exact hc i) hsep
  · exact Or.inl hq

/-- A monotone unit-rank walk retains its entire sequence of vertices.
    The unit coordinate steps of the original executor imply these guards. -/
inductive UnitRankWalk {d : Nat} : Grid d → Grid d → List (Grid d) → Prop where
  | stop (u : Grid d) : UnitRankWalk u u [u]
  | step {u v w : Grid d} {xs : List (Grid d)}
      (mono : ∀ i, u i ≤ v i)
      (inc : gridRank v = gridRank u + 1)
      (tail : UnitRankWalk v w xs) : UnitRankWalk u w (u :: xs)

theorem unitRankWalk_mono {d : Nat} {u v : Grid d} {xs : List (Grid d)}
    (h : UnitRankWalk u v xs) : ∀ i, u i ≤ v i := by
  induction h with
  | stop u => intro i; exact le_rfl
  | step hm hi ht ih => intro i; exact le_trans (hm i) (ih i)

/-- Every intermediate rank has a crossing on the original walk, and
    that vertex is a coordinatewise predecessor of the original endpoint. -/
theorem unitRankWalk_crossing {d : Nat} {u v : Grid d} {xs : List (Grid d)}
    (h : UnitRankWalk u v xs) :
    ∀ r, gridRank u ≤ r → r ≤ gridRank v →
      ∃ p ∈ xs, gridRank p = r ∧ ∀ i, p i ≤ v i := by
  induction h with
  | stop u =>
    intro r hl hu
    exact ⟨u, by simp, by omega, fun _ => le_rfl⟩
  | @step u v w xs hm hi ht ih =>
    intro r hl hu
    by_cases he : r = gridRank u
    · exact ⟨u, by simp, he.symm,
        fun i => le_trans (hm i) (unitRankWalk_mono ht i)⟩
    · obtain ⟨p, hp, hr, hmono⟩ := ih r (by omega) hu
      exact ⟨p, by simp [hp], hr, hmono⟩

/-- Adjacent boundary compatibility: a retained vertex has an actual
    predecessor in the previous boundary, not merely a previous count. -/
def BoundaryCompatible {d : Nat} (P Q : Finset (Grid d)) : Prop :=
  ∀ q ∈ Q, ∃ p ∈ P, (∀ i, p i ≤ q i) ∧ gridRank q = gridRank p + 1

theorem boundary_reachable {d : Nat} (P Q : Finset (Grid d))
    (h : BoundaryCompatible P Q) (Reach : Grid d → Prop)
    (start : ∀ p ∈ P, Reach p)
    (step : ∀ p q, Reach p → (∀ i, p i ≤ q i) →
      gridRank q = gridRank p + 1 → Reach q) :
    ∀ q ∈ Q, Reach q := by
  intro q hq
  obtain ⟨p, hp, hm, hr⟩ := h q hq
  exact step p q (start p hp) hm hr

/-- Any nonnegative coordinate list can be lowered to any smaller total.
    The retained support remains feasible when a prefix overshoots the rank. -/
theorem trimRank (xs : List Nat) : ∀ r ≤ xs.sum,
    ∃ ys : List Nat, List.Forall₂ (· ≤ ·) ys xs ∧ ys.sum = r := by
  induction xs with
  | nil =>
    intro r h
    have hr : r = 0 := by simpa using h
    exact ⟨[], .nil, by simp [hr]⟩
  | cons x xs ih =>
    intro r h
    let k := min x r
    have hkx : k ≤ x := min_le_left _ _
    have hkr : k ≤ r := min_le_right _ _
    have hrest : r - k ≤ xs.sum := by
      simp only [List.sum_cons] at h
      dsimp [k]
      omega
    obtain ⟨ys, hy, hs⟩ := ih (r - k) hrest
    refine ⟨k :: ys, .cons hkx hy, ?_⟩
    simp only [List.sum_cons, hs]
    omega

/-- Equal retained support with a greater prefix rank preserves every
    sufficient suffix. This is a cover-consumer dominance, not trace identity. -/
theorem support_rank_dominates (r a b suffix : Nat)
    (hab : a ≤ b) (h : r ≤ a + suffix) : r ≤ b + suffix := by omega

/-- A demand whose remaining coordinate capacity cannot reach the target
    rank is not supported by any completion of this prefix. -/
theorem suffix_exclusion (r prefix capacity suffix : Nat)
    (hcap : suffix ≤ capacity) (hmiss : prefix + capacity < r) :
    ¬ r ≤ prefix + suffix := by omega

/-- Cumulative count of positive ranks in a fixed inclusive window. -/
def clippedRank (lo hi r : Int) : Int := max 0 (min hi r - lo + 1)

theorem clippedRank_mono (lo hi : Int) {a b : Int} (h : a ≤ b) :
    clippedRank lo hi a ≤ clippedRank lo hi b := by
  unfold clippedRank
  have hmin : min hi a ≤ min hi b := min_le_min_left hi h
  exact max_le_max_left 0 (by omega)

/-- Raising a normalized branch cannot increase the cost of any rank window. -/
theorem clipped_branch_raise (lo hi p b b' l r : Int) (h : b ≤ b') :
    (clippedRank lo hi b' - clippedRank lo hi p) +
    (clippedRank lo hi l - clippedRank lo hi b') +
    (clippedRank lo hi r - clippedRank lo hi b') ≤
    (clippedRank lo hi b - clippedRank lo hi p) +
    (clippedRank lo hi l - clippedRank lo hi b) +
    (clippedRank lo hi r - clippedRank lo hi b) := by
  exact binary_branch_raise _ _ _ _ _ (clippedRank_mono lo hi h)

/-- Separated components at the lower boundary cannot share any crossing
    in the entire higher rank window. -/
theorem window_component_separated {d : Nat} {lo : Nat}
    {p u v : Grid d} (hr : lo ≤ gridRank p)
    (hu : ∀ i, p i ≤ u i) (hv : ∀ i, p i ≤ v i)
    (hsep : gridRank (gridMeet u v) < lo) : False := by
  have h := predecessor_rank_le_meet hu hv
  omega

/-- Integer weighted set-cover certificate. A cover of U by F costs at
    least the total demand weight divided by the maximum weight of one
    admissible support. No numerical optimizer is trusted by this theorem. -/
theorem weighted_cover_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (F : Finset (Finset α)) (w : α → Nat) (cap : Nat)
    (cover : ∀ x ∈ U, ∃ s ∈ F, x ∈ s)
    (bounded : ∀ s ∈ F, (∑ x ∈ U, if x ∈ s then w x else 0) ≤ cap) :
    (∑ x ∈ U, w x) ≤ F.card * cap := by
  classical
  calc
    (∑ x ∈ U, w x) ≤
        ∑ x ∈ U, ∑ s ∈ F, if x ∈ s then w x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨s, hs, hxs⟩ := cover x hx
      have h := Finset.single_le_sum
        (f := fun s : Finset α => if x ∈ s then w x else 0)
        (fun _ _ => Nat.zero_le _) hs
      simpa [hxs] using h
    _ = ∑ s ∈ F, ∑ x ∈ U, if x ∈ s then w x else 0 := Finset.sum_comm
    _ ≤ ∑ s ∈ F, cap := Finset.sum_le_sum bounded
    _ = F.card * cap := by simp

/-- Monotonicity of the original coordinate rank. -/
theorem gridRank_mono {d : Nat} {a b : Grid d}
    (h : ∀ i, a i ≤ b i) : gridRank a ≤ gridRank b := by
  unfold gridRank
  exact Finset.sum_le_sum (fun i _ => h i)

/-- An anchored coordinate box contains every intermediate integer rank. -/
theorem anchored_rank_exists {d : Nat} (a m : Grid d)
    (ham : ∀ i, a i ≤ m i) :
    ∀ r, gridRank a ≤ r → r ≤ gridRank m →
      ∃ q : Grid d, (∀ i, a i ≤ q i) ∧
        (∀ i, q i ≤ m i) ∧ gridRank q = r := by
  classical
  intro r
  induction r with
  | zero =>
    intro ha hm
    exact ⟨a, fun _ => le_rfl, ham, by omega⟩
  | succ r ih =>
    intro ha hm
    by_cases he : gridRank a = r + 1
    · exact ⟨a, fun _ => le_rfl, ham, he⟩
    · obtain ⟨q, haq, hqm, hqr⟩ := ih (by omega) (by omega)
      have hex : ∃ i, q i < m i := by
        by_contra hn
        push_neg at hn
        have heq : q = m := funext (fun i => le_antisymm (hqm i) (hn i))
        rw [heq] at hqr
        omega
      obtain ⟨i, hi⟩ := hex
      let next : Grid d := fun j => q j + if j = i then 1 else 0
      refine ⟨next, ?_, ?_, ?_⟩
      · intro j
        exact le_trans (haq j) (Nat.le_add_right _ _)
      · intro j
        by_cases hj : j = i
        · subst j
          simpa [next] using (Nat.succ_le_of_lt hi)
        · simpa [next, hj] using hqm j
      · have hsum : gridRank next = gridRank q + 1 := by
          unfold gridRank
          simp [next, Finset.sum_add_distrib]
        omega


/-- Necessary and sufficient geometric condition, including the
    predecessor anchor. This is independent of any enumeration cap. -/
theorem anchored_rank_iff {d : Nat} (a m : Grid d) (r : Nat) :
    (∃ q : Grid d, (∀ i, a i ≤ q i) ∧
      (∀ i, q i ≤ m i) ∧ gridRank q = r) ↔
    (∀ i, a i ≤ m i) ∧ gridRank a ≤ r ∧ r ≤ gridRank m := by
  constructor
  · rintro ⟨q, haq, hqm, hqr⟩
    refine ⟨fun i => le_trans (haq i) (hqm i), ?_, ?_⟩
    · rw [← hqr]
      exact gridRank_mono haq
    · rw [← hqr]
      exact gridRank_mono hqm
  · rintro ⟨ham, ha, hm⟩
    exact anchored_rank_exists a m ham r ha hm

/-- A support includes exactly the original demands above a vertex. -/
def rankSupport {d : Nat} (U : Finset (Grid d)) (p : Grid d) :
    Finset (Grid d) :=
  U.filter (fun u => ∀ i, p i ≤ u i)

/-- Given a maximal rank-r support, an anchored point beneath its common
    coordinate bound realizes that exact support. The bound is supplied
    by the meet owner; maximality is not inferred from a partial search. -/
theorem maximal_support_reopens {d : Nat} (U S : Finset (Grid d))
    (a m : Grid d) (r : Nat)
    (hSU : S ⊆ U)
    (hbound : ∀ u ∈ S, ∀ i, m i ≤ u i)
    (ham : ∀ i, a i ≤ m i)
    (ha : gridRank a ≤ r) (hm : r ≤ gridRank m)
    (hmax : ∀ q : Grid d, gridRank q = r →
      S ⊆ rankSupport U q → rankSupport U q ⊆ S) :
    ∃ q : Grid d, (∀ i, a i ≤ q i) ∧
      (∀ i, q i ≤ m i) ∧ gridRank q = r ∧ rankSupport U q = S := by
  classical
  obtain ⟨q, haq, hqm, hqr⟩ := anchored_rank_exists a m ham r ha hm
  have hs : S ⊆ rankSupport U q := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨hSU hu, fun i => le_trans (hqm i) (hbound u hu i)⟩
  refine ⟨q, haq, hqm, hqr, ?_⟩
  exact Finset.Subset.antisymm (hmax q hqr hs) hs

/-- A branch below the window contributes exactly zero clipped reward. -/
theorem clippedRank_below (lo hi b : Int) (h : b < lo) :
    clippedRank lo hi b = 0 := by
  unfold clippedRank
  have hb : min hi b ≤ b := min_le_right _ _
  exact max_eq_left (by omega)

def clippedSavings (lo hi : Int) : RankHierarchy → Int
  | .terminal _ => 0
  | .branch r a b =>
      clippedRank lo hi r + clippedSavings lo hi a + clippedSavings lo hi b

/-- Cut only below-window branching vertices; retain complete subtrees. -/
def positiveForest (lo : Int) : RankHierarchy → List RankHierarchy
  | .terminal r => [.terminal r]
  | .branch r a b =>
      if lo ≤ r then [.branch r a b]
      else positiveForest lo a ++ positiveForest lo b

theorem clipped_forest_savings (lo hi : Int) (t : RankHierarchy) :
    ((positiveForest lo t).map (clippedSavings lo hi)).sum =
      clippedSavings lo hi t := by
  induction t with
  | terminal r => simp [positiveForest, clippedSavings]
  | branch r a b ha hb =>
    by_cases h : lo ≤ r
    · simp [positiveForest, h]
    · have hz := clippedRank_below lo hi r (by omega)
      simp [positiveForest, h, List.map_append, List.sum_append,
        ha, hb, clippedSavings, hz]

/-- The resources of a packing dual may be original terminal identities or
    additional conflict cliques. Each is consumed by at most one selected group. -/
theorem packing_dual_bound {G R : Type*} [DecidableEq G] [DecidableEq R]
    (selected : Finset G) (resources : Finset R)
    (incidence : G → R → Bool) (price : R → Nat)
    (reward : G → Nat) (scale : Nat)
    (dominates : ∀ g ∈ selected, scale * reward g ≤
      ∑ r ∈ resources, if incidence g r then price r else 0)
    (exclusive : ∀ r ∈ resources, ∀ g ∈ selected, ∀ h ∈ selected,
      incidence g r = true → incidence h r = true → g = h) :
    scale * (∑ g ∈ selected, reward g) ≤ ∑ r ∈ resources, price r := by
  classical
  have hcap : ∀ r ∈ resources,
      (∑ g ∈ selected, if incidence g r then price r else 0) ≤ price r := by
    intro r hr
    by_cases hex : ∃ g ∈ selected, incidence g r = true
    · obtain ⟨g, hg, hi⟩ := hex
      have heq :
          (∑ h ∈ selected, if incidence h r then price r else 0) =
            (if incidence g r then price r else 0) := by
        apply Finset.sum_eq_single g
        · intro h hh hne
          have hf : incidence h r = false := by
            cases hb : incidence h r
            · rfl
            · exact False.elim (hne (exclusive r hr h hh g hg hb hi))
          simp [hf]
        · intro hn
          exact False.elim (hn hg)
      rw [heq]
      simp [hi]
    · have hz : (∑ g ∈ selected, if incidence g r then price r else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro g hg
        have hf : incidence g r = false := by
          cases hb : incidence g r
          · rfl
          · exact False.elim (hex ⟨g, hg, hb⟩)
        simp [hf]
      rw [hz]
      exact Nat.zero_le _
  calc
    scale * (∑ g ∈ selected, reward g) =
        ∑ g ∈ selected, scale * reward g := by rw [Finset.mul_sum]
    _ ≤ ∑ g ∈ selected, ∑ r ∈ resources,
        if incidence g r then price r else 0 := Finset.sum_le_sum dominates
    _ = ∑ r ∈ resources, ∑ g ∈ selected,
        if incidence g r then price r else 0 := Finset.sum_comm
    _ ≤ ∑ r ∈ resources, price r := Finset.sum_le_sum hcap

/-- Pairwise-intersecting groups constitute an exclusive resource for
    a disjoint forest packing, even without a common terminal. -/
theorem conflict_clique_exclusive {α : Type*} [DecidableEq α]
    (selected clique : Finset (Finset α))
    (disjointGroups : ∀ g ∈ selected, ∀ h ∈ selected, g ≠ h →
      Disjoint g h)
    (conflicts : ∀ g ∈ clique, ∀ h ∈ clique, g ≠ h →
      ¬ Disjoint g h) :
    ∀ g ∈ selected, ∀ h ∈ selected, g ∈ clique → h ∈ clique → g = h := by
  intro g hg h hh gc hc
  by_contra hne
  exact conflicts g gc h hc hne (disjointGroups g hg h hh hne)

/-- Reconcile an integer upper bound on forest savings with a lower
    bound on clipped acquisition expenditure. -/
theorem window_cost_lower (baseline saving cap : Int) (h : saving ≤ cap) :
    baseline - cap ≤ baseline - saving := by omega

/-- A single nonnegative reduced cost cannot exceed the total reduced cost
    of a selected disjoint forest. Signed arithmetic avoids truncation. -/
theorem forest_group_slack_bound {G : Type*} [DecidableEq G]
    (selected : Finset G) (price reward : G → Int)
    (scale total target : Int)
    (dominates : ∀ g ∈ selected, 0 ≤ price g - scale * reward g)
    (capacity : (∑ g ∈ selected, price g) ≤ total)
    (required : scale * target ≤ scale * (∑ g ∈ selected, reward g))
    (g : G) (hg : g ∈ selected) :
    price g - scale * reward g ≤ total - scale * target := by
  classical
  have hs : price g - scale * reward g ≤
      ∑ h ∈ selected, (price h - scale * reward h) :=
    Finset.single_le_sum (fun h hh => dominates h hh) hg
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  omega

/-- Exact budget-conditioned exclusion; not a claim that zero reduced cost
    implies equal geometric attachment or an optimal global continuation. -/
theorem forest_group_excluded {G : Type*} [DecidableEq G]
    (selected : Finset G) (price reward : G → Int)
    (scale total target : Int)
    (dominates : ∀ g ∈ selected, 0 ≤ price g - scale * reward g)
    (capacity : (∑ g ∈ selected, price g) ≤ total)
    (required : scale * target ≤ scale * (∑ g ∈ selected, reward g))
    (g : G)
    (excess : total - scale * target < price g - scale * reward g) :
    g ∉ selected := by
  intro hg
  have h := forest_group_slack_bound selected price reward scale total target
    dominates capacity required g hg
  omega

/-- An anchored attachment charges exactly the portion of a monotone
    unit path below the cutoff. Shared attachments may cost less in union;
    adding per-root distances is an upper bound, not a packing dual. -/
theorem attachment_below_cut (cut a m : Int) (ha : a ≤ cut) (ham : a ≤ m) :
    0 ≤ min cut m - a := by
  have h : a ≤ min cut m := le_min ha ham
  omega

/-- The branch suppressed by deleting a leaf lies below both the deleted
    terminal and any terminal of its sibling subtree. Its clipped reward
    is bounded by that actual pair's meet reward. -/
theorem deleted_parent_reward_le_pair {d : Nat} (lo hi : Int)
    {b t u : Grid d} (ht : ∀ i, b i ≤ t i) (hu : ∀ i, b i ≤ u i) :
    clippedRank lo hi (gridRank b : Int) ≤
      clippedRank lo hi (gridRank (gridMeet t u) : Int) := by
  apply clippedRank_mono
  exact_mod_cast predecessor_rank_le_meet ht hu

/-- Family deletion: the price of the omitted terminal covers the maximum
    possible lost branch reward. Verifying the residual dual suffices.
    The marginal bound is obtained by leaf suppression and normalization;
    it does not say that the omitted groups have the same geometry. -/
theorem priced_leaf_deletion (D p rest full small marginal : Int)
    (hD : 0 ≤ D) (hLoss : full ≤ small + marginal)
    (hPrice : D * marginal ≤ p)
    (hResidual : D * small ≤ rest) :
    D * full ≤ rest + p := by
  calc
    D * full ≤ D * (small + marginal) :=
      mul_le_mul_of_nonneg_left hLoss hD
    _ = D * small + D * marginal := by ring
    _ ≤ rest + p := add_le_add hResidual hPrice

/-- Strict price surplus may exclude a group under a known slack budget.
    Non-strict deletion is enough for verification but not for selection. -/
theorem priced_leaf_slack (D p rest full small marginal : Int)
    (hD : 0 ≤ D) (hLoss : full ≤ small + marginal) :
    (rest - D * small) + (p - D * marginal) ≤
      rest + p - D * full := by
  have h := mul_le_mul_of_nonneg_left hLoss hD
  rw [mul_add] at h
  omega

/-- Lowering the cutoff by one adds at most one reward per branch. -/
theorem clippedRank_adjacent_le (lo hi r : Int) :
    clippedRank lo hi r ≤ clippedRank (lo + 1) hi r + 1 := by
  unfold clippedRank
  by_cases h : min hi r ≤ lo
  · rw [max_eq_left (by omega : min hi r - (lo + 1) + 1 ≤ 0)]
    exact max_le (by omega) (by omega)
  · rw [max_eq_right (by omega : 0 ≤ min hi r - lo + 1)]
    rw [max_eq_right (by omega : 0 ≤ min hi r - (lo + 1) + 1)]
    omega

/-- A branch admitted at the lower cutoff gains exactly one, provided
    the window is nonempty and includes that cutoff. -/
theorem clippedRank_adjacent_eq (lo hi r : Int)
    (h : lo ≤ min hi r) :
    clippedRank lo hi r = clippedRank (lo + 1) hi r + 1 := by
  unfold clippedRank
  rw [max_eq_right (by omega : 0 ≤ min hi r - lo + 1)]
  rw [max_eq_right (by omega : 0 ≤ min hi r - (lo + 1) + 1)]
  omega

def hierarchyBranches : RankHierarchy → Int
  | .terminal _ => 0
  | .branch _ a b => 1 + hierarchyBranches a + hierarchyBranches b

theorem hierarchy_adjacent_savings_le (lo hi : Int) (t : RankHierarchy) :
    clippedSavings lo hi t ≤
      clippedSavings (lo + 1) hi t + hierarchyBranches t := by
  induction t with
  | terminal r => simp [clippedSavings, hierarchyBranches]
  | branch r a b ha hb =>
    have hr := clippedRank_adjacent_le lo hi r
    simp only [clippedSavings, hierarchyBranches]
    omega

/-- The checked higher-cutoff bound can be reused without recomputing
    the reward at the lower cutoff; the branch count is explicitly paid. -/
theorem donor_reward_bound (D lower higher branches price : Int)
    (hD : 0 ≤ D) (hstep : lower ≤ higher + branches)
    (hprior : D * higher ≤ price) :
    D * lower ≤ price + D * branches := by
  have h := mul_le_mul_of_nonneg_left hstep hD
  rw [mul_add] at h
  omega

/-- Optional members can only worsen a family slack by their negative
    contributions. Unselected members are charged zero in the actual sum. -/
theorem optional_slack_floor {α : Type*} [DecidableEq α]
    (pool : Finset α) (selected : α → Bool) (delta : α → Int) :
    (∑ i ∈ pool, min 0 (delta i)) ≤
      ∑ i ∈ pool, if selected i then delta i else 0 := by
  apply Finset.sum_le_sum
  intro i hi
  cases h : selected i
  · simp [h, min_le_left]
  · simp [h, min_le_right]

/-- A checked upper bound and a realized lower reward meeting it give
    exactness; neither the greedy construction nor its estimate alone does. -/
theorem reward_sandwich_exact (realized optimum upper : Int)
    (hl : realized ≤ optimum) (hu : optimum ≤ upper)
    (h : realized = upper) : optimum = realized := by omega

/-- Root-constrained spanning-forest bound, after graph witnesses pay
    their bridging and maximum-spanning-tree inequalities. -/
theorem root_constrained_tree_bound (childSum bridge treeMax bottleneck root : Int)
    (hbridge : bottleneck ≤ bridge)
    (htree : childSum + bridge ≤ treeMax) :
    root + childSum ≤ treeMax - bottleneck + root := by omega

/-- Two verified prices, expressed on their common signed chart, yield
    a minimum bound. Neither donor orientation is erased. -/
theorem signed_donor_upper (reward mean direction : Int)
    (hplus : reward ≤ mean + direction)
    (hminus : reward ≤ mean - direction) :
    reward ≤ mean - |direction| := by
  by_cases h : 0 ≤ direction
  · rw [abs_of_nonneg h]
    exact hminus
  · rw [abs_of_nonpos (by omega : direction ≤ 0)]
    omega

/-- The family verifier may use a rational orientation lambda=num/den.
    A pointwise linear enclosure below the scale implies the signed rebate
    inequality, without evaluating both full hierarchy rewards. -/
theorem signed_rebate_from_linear (den num scale rebate direction : Int)
    (hd : 0 < den) (hl : -den ≤ num) (hu : num ≤ den)
    (h : den * rebate - num * direction ≤ den * scale) :
    rebate ≤ scale + |direction| := by
  by_cases hs : 0 ≤ direction
  · rw [abs_of_nonneg hs]
    have hm := mul_le_mul_of_nonneg_right hu hs
    by_contra hn
    have hh := mul_lt_mul_of_pos_left (show scale + direction < rebate by omega) hd
    rw [mul_add] at hh
    omega
  · rw [abs_of_nonpos (by omega : direction ≤ 0)]
    have hm := mul_le_mul_of_nonpos_right hl (by omega : direction ≤ 0)
    rw [neg_mul] at hm
    by_contra hn
    have hh := mul_lt_mul_of_pos_left (show scale + -direction < rebate by omega) hd
    rw [mul_add, mul_neg] at hh
    omega

/-- Positive-part support envelope applies to every selected subset of
    the maximal support, including nonmaximal and empty selections. -/
theorem signed_family_linear_bound {α : Type*} [DecidableEq α]
    (M : Finset α) (selected : α → Bool) (v : α → Int) :
    (∑ i ∈ M, if selected i then v i else 0) ≤
      ∑ i ∈ M, max 0 (v i) := by
  apply Finset.sum_le_sum
  intro i hi
  cases h : selected i
  · simp [h]
  · simp [h]

/-- Adjacent donor transport and signed rebates combine in one payment.
    'higher' is the retained higher-window forest saving, not necessarily
    the reward of a single higher-admissible group. -/
theorem signed_adjacent_rebate (lower higher mean direction rebate scale card : Int)
    (hstep : lower ≤ higher + scale * (card - 1))
    (hp : higher ≤ mean + direction)
    (hm : higher ≤ mean - direction)
    (hq : rebate ≤ scale + |direction|) :
    lower ≤ mean + scale * card - rebate := by
  have hu := signed_donor_upper higher mean direction hp hm
  rw [mul_sub, mul_one] at hstep
  omega

/-- Integral rewards permit rounding a donor bound downward, once the
    Euclidean quotient's strict upper inequality has been established. -/
theorem integer_reward_from_donor (D reward total quotient : Int)
    (hD : 0 < D) (h : D * reward ≤ total)
    (hq : total < D * (quotient + 1)) : reward ≤ quotient := by
  by_contra hn
  have hr : quotient + 1 ≤ reward := by omega
  have hm := mul_le_mul_of_nonneg_left hr (le_of_lt hD)
  omega

/-- A fixed part's residue is retained; optional nonnegative donor
    contributions are bounded by their individual upper quotients. -/
theorem optional_rounded_donor_upper (D fixed extra q ceilExtra : Int)
    (hfixed : fixed < D * (q + 1))
    (hextra : extra ≤ D * ceilExtra) :
    fixed + extra < D * (q + ceilExtra + 1) := by
  calc
    fixed + extra < D * (q + 1) + D * ceilExtra := by omega
    _ = D * (q + ceilExtra + 1) := by ring

/-- Given a checked rounded donor sum and a family envelope in shifted
    prices, the entire selected group is admitted without optimizing
    its lower hierarchy. -/
theorem rounded_family_admission (D reward shiftedPrice q ceilExtra card : Int)
    (hD : 0 ≤ D)
    (hreward : reward ≤ q + ceilExtra + card - 1)
    (hfamily : D * q + D * ceilExtra - shiftedPrice ≤ D) :
    D * reward ≤ shiftedPrice + D * card := by
  have h := mul_le_mul_of_nonneg_left hreward hD
  rw [mul_sub, mul_add, mul_add, mul_one] at h
  omega

/-- Distinct verified donors may be used separately at every family.
    A certificate selecting one is sufficient; no equality of their
    directional residues is required. -/
theorem chosen_integer_donor {ι : Type*} (D reward : Int)
    (total quotient : ι → Int) (j : ι)
    (hD : 0 < D) (h : ∀ i, D * reward ≤ total i)
    (hq : total j < D * (quotient j + 1)) : reward ≤ quotient j :=
  integer_reward_from_donor D reward (total j) (quotient j) hD (h j) hq

/-- Rank-local cover consumer only: an acquired point below the smaller
    active demand also covers the larger demand. This is not equality
    of coupled predecessor/continuation states. -/
theorem dominated_demand_covered {d : Nat} {p u v : Grid d}
    (hpu : ∀ i, p i ≤ u i) (huv : ∀ i, u i ≤ v i) :
    ∀ i, p i ≤ v i :=
  fun i => le_trans (hpu i) (huv i)

/-- A forced-member separation certificate bounds every affected group.
    In the scalar group-price ledger, a decrement is charged only when
    that group contains the changed coordinate. -/
theorem conditional_slack_decrement (reward price delta : Int)
    (member : Bool) (hvalid : reward ≤ price)
    (haffected : member = true → reward + delta ≤ price) :
    reward ≤ price - (if member then delta else 0) := by
  cases h : member
  · simpa [h] using hvalid
  · have hs := haffected h
    simp [h]
    omega

/-- Investing price in a pivot preserves every previously admitted group,
    before the subsequent exact conditional reductions are performed. -/
theorem pivot_increase_admission (reward price delta : Int)
    (member : Bool) (hvalid : reward ≤ price) (hdelta : 0 ≤ delta) :
    reward ≤ price + (if member then delta else 0) := by
  cases h : member
  · simpa [h] using hvalid
  · simp [h]
    omega

/-- A coupled exchange is productive exactly when its verified rebates
    exceed the investment. This is a price-objective statement, not
    an ordinary-machine expenditure bound. -/
theorem productive_exchange_decrease (old investment rebates : Int)
    (h : investment < rebates) :
    old + investment - rebates < old := by omega

/-- A positive violation maximum gives a uniform safe repair when every
    nontrivial group has at least two members. This only applies to a
    certified global maximum, not to a first discovered violation. -/
theorem uniform_violation_repair (reward price cap delta card : Int)
    (hviol : reward - price ≤ cap) (hcap : cap ≤ 2 * delta)
    (hdelta : 0 ≤ delta) (hcard : 2 ≤ card) :
    reward ≤ price + card * delta := by
  have h := mul_le_mul_of_nonneg_right hcard hdelta
  omega

end AgdaMirror.JMDMonsterAcquisition
