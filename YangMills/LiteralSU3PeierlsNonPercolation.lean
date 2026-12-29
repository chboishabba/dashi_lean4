import YangMills.LiteralSU3PeierlsContourCrossover

/-!
# Literal SU(3) Peierls Non-Percolation and Finite-Box Local Small-Field Dominance

## Source Attribution
- **External sources (calibration / classical mathematical framework):**
  - R. Peierls, "On Ising's model of ferromagnetism",
    *Mathematical Proceedings of the Cambridge Philosophical Society* 32 (1936), 477–481,
    DOI `10.1017/S0305004100019174`
    (Peierls contour union-bound / non-percolation argument via connected defect clusters).
  - K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
    *Annals of Physics* 110 (1978), 440–471,
    DOI `10.1016/0003-4916(78)90039-8`, together with
    K. G. Wilson, "Confinement of quarks",
    *Physical Review D* 10 (1974), 2445–2459,
    DOI `10.1103/PhysRevD.10.2445`
    (lattice Wilson plaquette action, high-cost defect sets, and weak-coupling small-field region).
- **DASHI formalization & exact scope boundary:**
  - Builds directly on the prebuilt `L`-uniform chessboard/Hölder/crossover theorems in
    `YangMills.LiteralSU3PeierlsContourCrossover` (`d51319d459` / `e9e05abad`), specifically:
    `su3_wilson_even_L_rooted_connected_contour_peierls_sum_le`,
    `su3_wilson_even_torus_connected_contour_size_sum_le`,
    `su3_wilson_even_L_joint_defect_set_exponential_suppression`,
    `su3PeierlsCrossoverBeta`, and `su3DefectPerPlaquetteWeight`.
  - Reuses the connected polymer / component decomposition infrastructure
    (`nativePlaquetteSupport`, `nativePlaquetteGraph`, `nativePlaquetteConnected`,
    `nativeConnectedPolymers`, `nativeComponentFinset`, `nativeComponents`,
    `nativeComponents_mem_compatible`, `mem_nativeComponentFinset_iff`) from
    `YangMills.NativeSU2WilsonHaarResponse` (recall `NativePlaquetteIndex L` and
    `nativePlaquetteSet L` are definitionally `FourDimensionalTorusSite L × Fin 4 × Fin 4`
    and `fourDimensionalPlaquetteSet L`).
  - **What is proved here (constructive, fixed-lattice on all even 4D tori `L = 2 * M`,
    preserving the literal `SU3Matrix` carrier and `su3FiniteWilsonProbability`):**
    1. `su3_even_L_rooted_contour_event_prob_le`: union bound for the existence of ANY
       connected high-cost defect contour through `root`, bounded uniformly in even `L` by
       `2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / 257 ^ 2` for all `β ≥ su3PeierlsCrossoverBeta ε`.
    2. `su3_even_L_rooted_large_contour_prob_le`: exponential decay in minimum contour size `n + 1`
       for the event that a connected defect contour of cardinality `≥ n + 1` passes through `root`,
       bounded uniformly in even `L` by
       `2 * su3DefectPerPlaquetteWeight β ε * (1 / 2) ^ n ≤ (1 / 257 ^ 2) * (1 / 2) ^ n`.
    3. `su3_even_L_defect_percolation_walk_le` and `su3_even_L_rooted_box_escape_nonpercolation_le`:
       non-percolation for maximal connected defect clusters (`nativeComponents (su3DefectPlaquetteSet L ε links)`)
       reaching graph-hop distance `n` (or torus coordinate Lee displacement `R`) from `root`,
       bounded by the same uniform geometric tail `(1 / 257 ^ 2) * (1 / 2) ^ n` / `(1 / 2) ^ R`.
    4. `su3_even_L_local_small_field_contour_lower_bound` and `su3_even_L_box_small_field_dominance`:
       finite-region small-field event `{links | ∀ p ∈ B, su3ClassCost (P_p) < ε}` probability lower
       bound `1 - (B.card) * (2 * su3DefectPerPlaquetteWeight β ε)`, and explicit `L`-uniform threshold
       `su3BoxSmallFieldBeta B.card ε δ` yielding `1 - δ ≤ P_{L,β}(su3LocalSmallFieldEvent L ε B)`
       for all `β ≥ su3BoxSmallFieldBeta B.card ε δ` and all even `L`.
  - **What is NOT claimed:** odd-`L` Peierls bounds, continuum/`β → ∞` RG limits beyond fixed
    finite lattices, physical-time `C₀`/generator, continuum mass gap, `D1`/`E1`/`D2`/`N1`,
    or Clay promotion.
-/

namespace RequestProject.YangMills

open MeasureTheory

section DefectEventsAndComponents

/-- Single-plaquette high-cost defect event `{links | ε ≤ su3ClassCost (P_p)}` on the literal
`SU3Matrix` carrier. -/
noncomputable def su3PlaquetteDefectEvent
    (L : ℕ) (ε : ℝ) (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}

theorem su3PlaquetteDefectEvent_measurable
    (L : ℕ) (ε : ℝ) (p : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    MeasurableSet (su3PlaquetteDefectEvent L ε p) := by
  refine measurableSet_le measurable_const (su3_class_cost_measurable.comp ?_)
  unfold fourDimensionalPlaquette
  have heval : ∀ y ρ, Measurable (fun links : FourDimensionalGroupLinks SU3Matrix L =>
      links y ρ) := fun y ρ => (measurable_pi_apply ρ).comp (measurable_pi_apply y)
  exact (((heval p.1 p.2.1).mul (heval (fourDimensionalShift p.1 p.2.1) p.2.2)).mul
    (heval (fourDimensionalShift p.1 p.2.2) p.2.1).inv).mul (heval p.1 p.2.2).inv

/-- Joint defect-contour event `{links | ∀ p ∈ γ, ε ≤ su3ClassCost (P_p)}`. -/
noncomputable def su3DefectContourEvent
    (L : ℕ) (ε : ℝ) (γ : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ∀ p ∈ γ, ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}

theorem su3DefectContourEvent_measurable
    (L : ℕ) (ε : ℝ) (γ : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) :
    MeasurableSet (su3DefectContourEvent L ε γ) := by
  have heq :
      su3DefectContourEvent L ε γ = ⋂ p ∈ γ, su3PlaquetteDefectEvent L ε p := by
    ext links
    simp [su3DefectContourEvent, su3PlaquetteDefectEvent]
  rw [heq]
  apply Finset.measurableSet_biInter
  intro p _
  exact su3PlaquetteDefectEvent_measurable L ε p

/-- Event that some connected lattice contour through `root` is entirely high-cost (`≥ ε`). -/
noncomputable def su3RootedContourEvent
    (L : ℕ) [NeZero L] (ε : ℝ) (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ∃ γ ∈ su3ConnectedRootedContours L root,
    ∀ p ∈ γ, ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}

theorem su3RootedContourEvent_eq_biUnion
    (L : ℕ) [NeZero L] (ε : ℝ) (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    su3RootedContourEvent L ε root =
      ⋃ γ ∈ su3ConnectedRootedContours L root, su3DefectContourEvent L ε γ := by
  ext links
  simp [su3RootedContourEvent, su3DefectContourEvent]

theorem su3RootedContourEvent_measurable
    (L : ℕ) [NeZero L] (ε : ℝ) (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    MeasurableSet (su3RootedContourEvent L ε root) := by
  rw [su3RootedContourEvent_eq_biUnion]
  exact Finset.measurableSet_biUnion _ fun γ _ => su3DefectContourEvent_measurable L ε γ

/-- Event that some connected lattice contour through `root` of cardinality at least `n + 1`
is entirely high-cost (`≥ ε`). -/
noncomputable def su3RootedLargeContourEvent
    (L : ℕ) [NeZero L] (ε : ℝ) (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) (n : ℕ) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ∃ γ ∈ su3ConnectedRootedContours L root, n + 1 ≤ γ.card ∧
    ∀ p ∈ γ, ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)}

theorem su3RootedLargeContourEvent_eq_biUnion
    (L : ℕ) [NeZero L] (ε : ℝ) (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) (n : ℕ) :
    su3RootedLargeContourEvent L ε root n =
      ⋃ γ ∈ (su3ConnectedRootedContours L root).filter (fun γ => n + 1 ≤ γ.card),
        su3DefectContourEvent L ε γ := by
  ext links
  simp [su3RootedLargeContourEvent, su3DefectContourEvent, and_assoc]

theorem su3RootedLargeContourEvent_measurable
    (L : ℕ) [NeZero L] (ε : ℝ) (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) (n : ℕ) :
    MeasurableSet (su3RootedLargeContourEvent L ε root n) := by
  rw [su3RootedLargeContourEvent_eq_biUnion]
  exact Finset.measurableSet_biUnion _ fun γ _ => su3DefectContourEvent_measurable L ε γ

/-- Finite-box / finite-region small-field event: every plaquette in `B` has class cost `< ε`. -/
noncomputable def su3LocalSmallFieldEvent
    (L : ℕ) (ε : ℝ) (B : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ∀ p ∈ B, su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) < ε}

theorem su3LocalSmallFieldEvent_compl_eq_biUnion
    (L : ℕ) (ε : ℝ) (B : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) :
    (su3LocalSmallFieldEvent L ε B)ᶜ = ⋃ p ∈ B, su3PlaquetteDefectEvent L ε p := by
  ext links
  simp [su3LocalSmallFieldEvent, su3PlaquetteDefectEvent]

theorem su3LocalSmallFieldEvent_measurable
    (L : ℕ) (ε : ℝ) (B : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) :
    MeasurableSet (su3LocalSmallFieldEvent L ε B) := by
  rw [← MeasurableSet.compl_iff, su3LocalSmallFieldEvent_compl_eq_biUnion]
  exact Finset.measurableSet_biUnion B fun p _ => su3PlaquetteDefectEvent_measurable L ε p

/-- Exact finite set of high-cost (`≥ ε`) defect plaquettes of a link configuration `links`. -/
noncomputable def su3DefectPlaquetteSet
    (L : ℕ) [NeZero L] (ε : ℝ) (links : FourDimensionalGroupLinks SU3Matrix L) :
    Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4) := by
  classical
  exact (fourDimensionalPlaquetteSet L).filter
    (fun p => ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2))

theorem su3DefectPlaquetteSet_fiber_measurable
    (L : ℕ) [NeZero L] (ε : ℝ) (S : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) :
    MeasurableSet {links : FourDimensionalGroupLinks SU3Matrix L |
      su3DefectPlaquetteSet L ε links = S} := by
  classical
  by_cases hS : S ⊆ fourDimensionalPlaquetteSet L
  · have heq :
        {links : FourDimensionalGroupLinks SU3Matrix L |
            su3DefectPlaquetteSet L ε links = S} =
          (⋂ p ∈ S, su3PlaquetteDefectEvent L ε p) ∩
            (⋂ p ∈ (fourDimensionalPlaquetteSet L \ S), (su3PlaquetteDefectEvent L ε p)ᶜ) := by
      ext links
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Finset.mem_sdiff, su3DefectPlaquetteSet, su3PlaquetteDefectEvent]
      constructor
      · intro h
        refine ⟨fun p hp => ?_, fun p ⟨hpL, hpS⟩ => ?_⟩
        · have hpF : p ∈ (fourDimensionalPlaquetteSet L).filter
              (fun p => ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2)) := by
            rw [h]; exact hp
          exact (Finset.mem_filter.mp hpF).2
        · intro hcost
          apply hpS
          rw [← h]
          exact Finset.mem_filter.mpr ⟨hpL, hcost⟩
      · rintro ⟨h1, h2⟩
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hpL, hcost⟩
          by_contra hpS
          exact h2 p ⟨hpL, hpS⟩ hcost
        · intro hpS
          exact ⟨hS hpS, h1 p hpS⟩
    rw [heq]
    refine (Finset.measurableSet_biInter S fun p _ => su3PlaquetteDefectEvent_measurable L ε p).inter ?_
    exact Finset.measurableSet_biInter _ fun p _ => (su3PlaquetteDefectEvent_measurable L ε p).compl
  · have heq :
        {links : FourDimensionalGroupLinks SU3Matrix L |
            su3DefectPlaquetteSet L ε links = S} = ∅ := by
      ext links
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hS
      rw [← h]
      exact Finset.filter_subset _ _
    rw [heq]
    exact MeasurableSet.empty

theorem su3DefectPlaquetteSet_pred_measurable
    (L : ℕ) [NeZero L] (ε : ℝ) (P : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4) → Prop) :
    MeasurableSet {links : FourDimensionalGroupLinks SU3Matrix L |
      P (su3DefectPlaquetteSet L ε links)} := by
  classical
  have heq :
      {links : FourDimensionalGroupLinks SU3Matrix L | P (su3DefectPlaquetteSet L ε links)} =
        ⋃ S ∈ (fourDimensionalPlaquetteSet L).powerset.filter P,
          {links | su3DefectPlaquetteSet L ε links = S} := by
    ext links
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hP
      exact ⟨su3DefectPlaquetteSet L ε links, ⟨Finset.filter_subset _ _, hP⟩, rfl⟩
    · rintro ⟨S, ⟨_, hPS⟩, rfl⟩
      exact hPS
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun S _ => su3DefectPlaquetteSet_fiber_measurable L ε S

lemma singleton_mem_su3ConnectedRootedContours
    {L : ℕ} [NeZero L] {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hp : p ∈ fourDimensionalPlaquetteSet L) :
    ({p} : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)) ∈
      su3ConnectedRootedContours L p := by
  classical
  rw [su3ConnectedRootedContours, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, Finset.mem_singleton_self p⟩
  rw [nativeConnectedPolymers, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.singleton_subset_iff.mpr hp, ?_⟩
  refine ⟨Finset.singleton_nonempty p, ?_⟩
  intro u v
  have hu : u = ⟨p, Finset.mem_singleton_self p⟩ := Subtype.ext (Finset.mem_singleton.mp u.2)
  have hv : v = ⟨p, Finset.mem_singleton_self p⟩ := Subtype.ext (Finset.mem_singleton.mp v.2)
  rw [hu, hv]

end DefectEventsAndComponents

section RootedPeierlsNonPercolation

/-- **Rooted connected contour union bound (uniform in even `L = 2 * M`):**
for all even `L ≥ 2`, `ε > 0`, `β ≥ su3PeierlsCrossoverBeta ε`, and every plaquette `root`,
the probability that *any* connected lattice contour containing `root` is entirely high-cost (`≥ ε`)
is at most `2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / 257 ^ 2`. -/
theorem su3_even_L_rooted_contour_event_prob_le
    (L : ℕ) [NeZero L] (hEven : Even L) {ε β : ℝ} (hε : 0 < ε)
    (hβ : su3PeierlsCrossoverBeta ε ≤ β)
    (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) :
    ((((su3FiniteWilsonProbability L β
        (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)).real
        (su3RootedContourEvent L ε root)) ≤
      2 * su3DefectPerPlaquetteWeight β ε) ∧
      2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / (257 : ℝ) ^ 2 := by
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsum := su3_wilson_even_L_rooted_connected_contour_peierls_sum_le L hEven hε hβ root
  have hunion :
      μ.real (su3RootedContourEvent L ε root) ≤
        ∑ γ ∈ su3ConnectedRootedContours L root, μ.real (su3DefectContourEvent L ε γ) := by
    rw [su3RootedContourEvent_eq_biUnion]
    exact measureReal_biUnion_finset_le (μ := μ) (su3ConnectedRootedContours L root)
      (su3DefectContourEvent L ε)
  refine ⟨hunion.trans ?_, hsum.2⟩
  simpa [μ, Measure.real_def, su3DefectContourEvent] using hsum.1

/-- **Size-graded rooted Peierls non-percolation bound (uniform in even `L = 2 * M`):**
for all even `L ≥ 2`, `ε > 0`, `β ≥ su3PeierlsCrossoverBeta ε`, every `root`, and every `n : ℕ`,
the probability that there exists a connected high-cost defect contour through `root` of cardinality
at least `n + 1` decays geometrically in `n` as
`2 * su3DefectPerPlaquetteWeight β ε * (1 / 2) ^ n ≤ (1 / 257 ^ 2) * (1 / 2) ^ n`. -/
theorem su3_even_L_rooted_large_contour_prob_le
    (L : ℕ) [NeZero L] (hEven : Even L) {ε β : ℝ} (hε : 0 < ε)
    (hβ : su3PeierlsCrossoverBeta ε ≤ β)
    (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) (n : ℕ) :
    ((((su3FiniteWilsonProbability L β
        (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)).real
        (su3RootedLargeContourEvent L ε root n)) ≤
      2 * su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ n) ∧
      2 * su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ n ≤
        (1 / (257 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n := by
  classical
  obtain ⟨M, rfl⟩ := hEven
  haveI : NeZero M := ⟨fun hM0 => by subst hM0; exact (NeZero.ne (0 + 0)) rfl⟩
  suffices h : ∀ (L' : ℕ) [NeZero L'] (hEq : L' = 2 * M)
      (r' : FourDimensionalTorusSite L' × Fin 4 × Fin 4),
      ((((su3FiniteWilsonProbability L' β
          (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L')) :
        Measure (FourDimensionalGroupLinks SU3Matrix L')).real
          (su3RootedLargeContourEvent L' ε r' n)) ≤
        2 * su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ n) ∧
        2 * su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ n ≤
          (1 / (257 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n from
    h (M + M) (two_mul M).symm root
  intro L' _ hEq r'
  subst hEq
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix (2 * M)) :=
    (su3FiniteWilsonProbability (2 * M) β
      (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix (2 * M)))
  let w : ℝ := su3DefectPerPlaquetteWeight β ε
  have hw0 : 0 ≤ w := su3_defect_per_plaquette_weight_nonneg β ε
  have hdom : (257 : ℝ) ^ 2 * w ≤ 1 / 2 := su3_peierls_entropy_domination_of_ge_crossover hε hβ
  have htwo_w : 2 * w ≤ 1 / (257 : ℝ) ^ 2 := by
    have h257 : (0 : ℝ) < (257 : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ h257]
    linarith
  let Fn : Finset (Finset (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)) :=
    (su3ConnectedRootedContours (2 * M) r').filter (fun γ => n + 1 ≤ γ.card)
  have hunion :
      μ.real (su3RootedLargeContourEvent (2 * M) ε r' n) ≤
        ∑ γ ∈ Fn, μ.real (su3DefectContourEvent (2 * M) ε γ) := by
    rw [su3RootedLargeContourEvent_eq_biUnion]
    exact measureReal_biUnion_finset_le (μ := μ) Fn (su3DefectContourEvent (2 * M) ε)
  let N : ℕ := Fintype.card (FourDimensionalTorusSite (2 * M) × Fin 4 × Fin 4)
  have hmaps : ∀ γ ∈ Fn, γ.card - 1 ∈ Finset.Ico n (max n N) := by
    intro γ hγ
    have h1 := Finset.mem_filter.mp hγ
    have hle : γ.card ≤ N := Finset.card_le_univ γ
    rw [Finset.mem_Ico]
    omega
  have hfib :
      (∑ γ ∈ Fn, μ.real (su3DefectContourEvent (2 * M) ε γ)) =
        ∑ k ∈ Finset.Ico n (max n N),
          ∑ γ ∈ Fn.filter (fun γ => γ.card - 1 = k),
            μ.real (su3DefectContourEvent (2 * M) ε γ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hgeom : ∑ k ∈ Finset.Ico n (max n N), (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ n := by
    let m : ℕ := max n N - n
    have hm : max n N = n + m := by omega
    have hrec : ∀ t : ℕ, ∑ k ∈ Finset.Ico n (n + t), (1 / 2 : ℝ) ^ k =
        (1 / 2 : ℝ) ^ n * (2 - 2 * (1 / 2 : ℝ) ^ t) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : n ≤ n + t), ih, pow_add, pow_succ]
        ring
    rw [hm, hrec m]
    have hsub : 2 - 2 * (1 / 2 : ℝ) ^ m ≤ 2 := by
      have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
      linarith
    calc
      (1 / 2 : ℝ) ^ n * (2 - 2 * (1 / 2 : ℝ) ^ m) ≤ (1 / 2 : ℝ) ^ n * 2 :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ n := mul_comm _ 2
  have hsum_le :
      (∑ γ ∈ Fn, μ.real (su3DefectContourEvent (2 * M) ε γ)) ≤ 2 * w * (1 / 2 : ℝ) ^ n := by
    rw [hfib]
    calc
      ∑ k ∈ Finset.Ico n (max n N),
          ∑ γ ∈ Fn.filter (fun γ => γ.card - 1 = k),
            μ.real (su3DefectContourEvent (2 * M) ε γ)
        ≤ ∑ k ∈ Finset.Ico n (max n N), w * (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_ge : n ≤ k := (Finset.mem_Ico.mp hk).1
            have hfilter_eq :
                Fn.filter (fun γ => γ.card - 1 = k) =
                  (su3ConnectedRootedContours (2 * M) r').filter (fun γ => γ.card = k + 1) := by
              ext γ
              simp only [Finset.mem_filter, Fn, su3ConnectedRootedContours]
              constructor
              · rintro ⟨⟨⟨h1, h2⟩, hge⟩, hcard⟩
                exact ⟨⟨h1, h2⟩, by omega⟩
              · rintro ⟨⟨h1, h2⟩, hcard⟩
                exact ⟨⟨⟨h1, h2⟩, by omega⟩, by omega⟩
            rw [hfilter_eq]
            simpa [μ, Measure.real_def, su3DefectContourEvent, w] using
              su3_wilson_even_torus_connected_contour_size_sum_le M hε hβ r' k
      _ = w * ∑ k ∈ Finset.Ico n (max n N), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ w * (2 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hgeom hw0
      _ = 2 * w * (1 / 2 : ℝ) ^ n := by ring
  refine ⟨hunion.trans hsum_le, ?_⟩
  exact mul_le_mul_of_nonneg_right htwo_w (by positivity)

private lemma exists_walkLift
    {L : ℕ} {A B : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)} (hAB : A ⊆ B)
    {u v : ↥A} (w : (nativePlaquetteGraph A).Walk u v) :
    ∃ w' : (nativePlaquetteGraph B).Walk ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩,
      w'.length = w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hadj _ ih =>
    obtain ⟨w', hw'⟩ := ih
    have hadj' : (nativePlaquetteGraph B).Adj ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
      refine ⟨fun h => hadj.1 ?_, hadj.2⟩
      exact Subtype.ext (congrArg (fun z : ↥B => z.1) h)
    exact ⟨SimpleGraph.Walk.cons hadj' w', by simp [hw']⟩

private theorem connected_component_card_ge_of_walk_sep
    {L : ℕ} [NeZero L]
    {γ : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)}
    (hγ : γ ∈ nativeConnectedPolymers L)
    {root q : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hrootγ : root ∈ γ) (hqγ : q ∈ γ)
    {n : ℕ}
    (hrootL : root ∈ fourDimensionalPlaquetteSet L)
    (hqL : q ∈ fourDimensionalPlaquetteSet L)
    (hsep : ∀ w : (nativePlaquetteGraph (fourDimensionalPlaquetteSet L)).Walk
      ⟨root, hrootL⟩ ⟨q, hqL⟩, n ≤ w.length) :
    n + 1 ≤ γ.card := by
  classical
  have hγsub : γ ⊆ fourDimensionalPlaquetteSet L := su3_connected_contour_subset_plaquettes hγ
  have hconn : (nativePlaquetteGraph γ).Preconnected := by
    rw [nativeConnectedPolymers, Finset.mem_filter] at hγ
    exact hγ.2.2
  obtain ⟨w⟩ := hconn ⟨root, hrootγ⟩ ⟨q, hqγ⟩
  let p := w.toPath
  have hlen : n ≤ p.1.length := by
    obtain ⟨w', hw'⟩ := exists_walkLift hγsub p.1
    exact hw' ▸ hsep w'
  have hnodup : p.1.support.Nodup := p.2.support_nodup
  have hcard_supp : p.1.support.toFinset.card = p.1.support.length :=
    List.toFinset_card_of_nodup hnodup
  have hcard_le : p.1.support.toFinset.card ≤ Fintype.card ↥γ :=
    Finset.card_le_univ _
  have hsupp_len : p.1.support.length = p.1.length + 1 := p.1.length_support
  have hfin : Fintype.card ↥γ = γ.card := Fintype.card_coe γ
  omega

/-- **Maximal connected defect cluster non-percolation by support-graph hop separation:**
for any even torus `L = 2 * M`, any `ε > 0`, any `β ≥ su3PeierlsCrossoverBeta ε`, any
`root ∈ fourDimensionalPlaquetteSet L`, and any target set `T ⊆ fourDimensionalPlaquetteSet L`
such that every walk in `nativePlaquetteGraph (fourDimensionalPlaquetteSet L)` from `root`
to `T` has length at least `n`, the probability that a connected high-cost (`≥ ε`) defect
component in `su3DefectPlaquetteSet L ε links` reaches both `root` and `T` is at most
`2 * su3DefectPerPlaquetteWeight β ε * (1 / 2) ^ n ≤ (1 / 257 ^ 2) * (1 / 2) ^ n`. -/
theorem su3_even_L_defect_percolation_walk_le
    (L : ℕ) [NeZero L] (hEven : Even L) {ε β : ℝ} (hε : 0 < ε)
    (hβ : su3PeierlsCrossoverBeta ε ≤ β)
    {root : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hroot : root ∈ fourDimensionalPlaquetteSet L)
    (T : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4))
    (n : ℕ)
    (hsep : ∀ q ∈ T, ∃ hq : q ∈ fourDimensionalPlaquetteSet L,
      ∀ w : (nativePlaquetteGraph (fourDimensionalPlaquetteSet L)).Walk
        ⟨root, hroot⟩ ⟨q, hq⟩, n ≤ w.length) :
    ((((su3FiniteWilsonProbability L β
        (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)).real
        {links | ∃ γ ∈ nativeComponents (su3DefectPlaquetteSet L ε links),
          root ∈ γ ∧ ∃ q ∈ γ, q ∈ T}) ≤
      2 * su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ n) ∧
      2 * su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ n ≤
        (1 / (257 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n := by
  classical
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      {links : FourDimensionalGroupLinks SU3Matrix L |
          ∃ γ ∈ nativeComponents (su3DefectPlaquetteSet L ε links),
            root ∈ γ ∧ ∃ q ∈ γ, q ∈ T} ⊆
        su3RootedLargeContourEvent L ε root n := by
    intro links hlinks
    rcases hlinks with ⟨γ, hγcomp, hrootγ, q, hqγ, hqT⟩
    have hSsub : su3DefectPlaquetteSet L ε links ∈ (nativePlaquetteSet L).powerset := by
      rw [Finset.mem_powerset]
      dsimp [su3DefectPlaquetteSet]
      exact Finset.filter_subset _ _
    have hcompat := nativeComponents_mem_compatible hSsub
    rw [nativeCompatiblePolymerSets, Finset.mem_filter, Finset.mem_powerset] at hcompat
    have hγpoly : γ ∈ nativeConnectedPolymers L := hcompat.1 hγcomp
    obtain ⟨hqL, hqsep⟩ := hsep q hqT
    have hcard : n + 1 ≤ γ.card :=
      connected_component_card_ge_of_walk_sep hγpoly hrootγ hqγ hroot hqL hqsep
    have hγroot : γ ∈ su3ConnectedRootedContours L root := by
      rw [su3ConnectedRootedContours, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hγpoly, hrootγ⟩
    refine ⟨γ, hγroot, hcard, fun p hpγ => ?_⟩
    simp only [nativeComponents, Finset.mem_image, Finset.mem_univ, true_and] at hγcomp
    rcases hγcomp with ⟨c, rfl⟩
    have hpS := nativeComponentFinset_subset c hpγ
    have hpS' : p ∈ fourDimensionalPlaquetteSet L ∧
        ε ≤ su3ClassCost (fourDimensionalPlaquette links p.1 p.2.1 p.2.2) := by
      simpa [su3DefectPlaquetteSet] using hpS
    exact hpS'.2
  have hmain := su3_even_L_rooted_large_contour_prob_le L hEven hε hβ root n
  have hmono :
      μ.real {links : FourDimensionalGroupLinks SU3Matrix L |
          ∃ γ ∈ nativeComponents (su3DefectPlaquetteSet L ε links),
            root ∈ γ ∧ ∃ q ∈ γ, q ∈ T} ≤
        μ.real (su3RootedLargeContourEvent L ε root n) :=
    measureReal_mono hsub (measure_ne_top μ _)
  exact ⟨hmono.trans hmain.1, hmain.2⟩

/-- Symmetric Lee distance on `ZMod L`: `min (y - x).val (L - (y - x).val)`. -/
def zmodLeeDist (L : ℕ) (x y : ZMod L) : ℕ :=
  min (y - x).val (L - (y - x).val)

private lemma zmodAbs_add (L : ℕ) [NeZero L] (x y : ZMod L) :
    min (x + y).val (L - (x + y).val) ≤ min x.val (L - x.val) + min y.val (L - y.val) := by
  have hL : 0 < L := NeZero.pos L
  have hx : x.val < L := ZMod.val_lt x
  have hy : y.val < L := ZMod.val_lt y
  rw [ZMod.val_add]
  by_cases hsum : x.val + y.val < L
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hsp : x.val + y.val = L * 1 + (x.val + y.val - L) := by omega
    rw [hsp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma zmodAbs_neg (L : ℕ) [NeZero L] (x : ZMod L) :
    min (-x).val (L - (-x).val) = min x.val (L - x.val) := by
  have hL : 0 < L := NeZero.pos L
  have hx : x.val < L := ZMod.val_lt x
  by_cases hx0 : x = 0
  · subst hx0; simp
  · rw [ZMod.neg_val, if_neg hx0, Nat.sub_sub_self hx.le, min_comm]

private lemma plaquette_support_coord_step
    {L : ℕ} [NeZero L] {p : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    {e : FourDimensionalTorusSite L × Fin 4} (he : e ∈ nativePlaquetteSupport p)
    (α : Fin 4) :
    e.1 α - p.1 α = 0 ∨ e.1 α - p.1 α = 1 := by
  rw [nativePlaquetteSupport] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · left; simp
  · by_cases hα : α = p.2.1
    · right; subst hα; simp
    · left; simp [hα]
  · by_cases hα : α = p.2.2
    · right; subst hα; simp
    · left; simp [hα]
  · left; simp

private lemma incompatible_zmodLeeDist_le_one
    {L : ℕ} [NeZero L] {p q : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hpq : nativePlaquetteIncompatible p q) (α : Fin 4) :
    zmodLeeDist L (p.1 α) (q.1 α) ≤ 1 := by
  obtain ⟨e, he⟩ := hpq
  rw [Finset.mem_inter] at he
  have hp := plaquette_support_coord_step he.1 α
  have hq := plaquette_support_coord_step he.2 α
  have hL : 0 < L := NeZero.pos L
  have h1val : (1 : ZMod L).val ≤ 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast]
    exact Nat.mod_le 1 L
  dsimp [zmodLeeDist]
  have hdiff : q.1 α - p.1 α = (e.1 α - p.1 α) - (e.1 α - q.1 α) := by abel
  rw [hdiff]
  rcases hp with hp0 | hp1 <;> rcases hq with hq0 | hq1
  · rw [hp0, hq0, sub_zero, ZMod.val_zero]; omega
  · rw [hp0, hq1, zero_sub, zmodAbs_neg]; omega
  · rw [hp1, hq0, sub_zero]; omega
  · rw [hp1, hq1, sub_self, ZMod.val_zero]; omega

private lemma walk_zmodLeeDist_le_length
    {L : ℕ} [NeZero L] {S : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)}
    {u v : ↥S} (w : (nativePlaquetteGraph S).Walk u v) (α : Fin 4) :
    zmodLeeDist L (u.1.1 α) (v.1.1 α) ≤ w.length := by
  induction w with
  | nil => simp [zmodLeeDist]
  | @cons a b c hab _ ih =>
    have hstep : zmodLeeDist L (a.1.1 α) (b.1.1 α) ≤ 1 :=
      incompatible_zmodLeeDist_le_one hab.2 α
    have htri : zmodLeeDist L (a.1.1 α) (c.1.1 α) ≤
        zmodLeeDist L (a.1.1 α) (b.1.1 α) + zmodLeeDist L (b.1.1 α) (c.1.1 α) := by
      dsimp [zmodLeeDist]
      have hsum : c.1.1 α - a.1.1 α = (b.1.1 α - a.1.1 α) + (c.1.1 α - b.1.1 α) := by abel
      rw [hsum]
      exact zmodAbs_add L _ _
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Event that a maximal connected high-cost (`≥ ε`) defect component containing `root`
reaches some plaquette at 4D torus coordinate Lee displacement at least `R` from `root`. -/
noncomputable def su3RootedBoxEscapeDefectEvent
    (L : ℕ) [NeZero L] (ε : ℝ) (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) (R : ℕ) :
    Set (FourDimensionalGroupLinks SU3Matrix L) :=
  {links | ∃ γ ∈ nativeComponents (su3DefectPlaquetteSet L ε links),
    root ∈ γ ∧ ∃ q ∈ γ, ∃ α : Fin 4, R ≤ zmodLeeDist L (root.1 α) (q.1 α)}

theorem su3RootedBoxEscapeDefectEvent_measurable
    (L : ℕ) [NeZero L] (ε : ℝ) (root : FourDimensionalTorusSite L × Fin 4 × Fin 4) (R : ℕ) :
    MeasurableSet (su3RootedBoxEscapeDefectEvent L ε root R) :=
  su3DefectPlaquetteSet_pred_measurable L ε
    (fun S => ∃ γ ∈ nativeComponents S, root ∈ γ ∧ ∃ q ∈ γ, ∃ α : Fin 4,
      R ≤ zmodLeeDist L (root.1 α) (q.1 α))

/-- **Finite-torus spatial/spacetime defect non-percolation (uniform in even `L = 2 * M`):**
for any even torus `L ≥ 2`, `ε > 0`, `β ≥ su3PeierlsCrossoverBeta ε`, any plaquette
`root ∈ fourDimensionalPlaquetteSet L`, and any box radius `R : ℕ`,
the probability that a connected high-cost defect cluster rooted at `root` escapes
Lee distance `< R` in any torus coordinate is at most
`2 * su3DefectPerPlaquetteWeight β ε * (1 / 2) ^ R ≤ (1 / 257 ^ 2) * (1 / 2) ^ R`. -/
theorem su3_even_L_rooted_box_escape_nonpercolation_le
    (L : ℕ) [NeZero L] (hEven : Even L) {ε β : ℝ} (hε : 0 < ε)
    (hβ : su3PeierlsCrossoverBeta ε ≤ β)
    {root : FourDimensionalTorusSite L × Fin 4 × Fin 4}
    (hroot : root ∈ fourDimensionalPlaquetteSet L) (R : ℕ) :
    ((((su3FiniteWilsonProbability L β
        (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
        ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
      Measure (FourDimensionalGroupLinks SU3Matrix L)).real
        (su3RootedBoxEscapeDefectEvent L ε root R)) ≤
      2 * su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ R) ∧
      2 * su3DefectPerPlaquetteWeight β ε * (1 / 2 : ℝ) ^ R ≤
        (1 / (257 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ R := by
  classical
  let T : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4) :=
    (fourDimensionalPlaquetteSet L).filter
      (fun q => ∃ α : Fin 4, R ≤ zmodLeeDist L (root.1 α) (q.1 α))
  have hsep : ∀ q ∈ T, ∃ hq : q ∈ fourDimensionalPlaquetteSet L,
      ∀ w : (nativePlaquetteGraph (fourDimensionalPlaquetteSet L)).Walk
        ⟨root, hroot⟩ ⟨q, hq⟩, R ≤ w.length := by
    intro q hqT
    obtain ⟨hqL, α, hα⟩ := Finset.mem_filter.mp hqT
    refine ⟨hqL, fun w => ?_⟩
    exact hα.trans (walk_zmodLeeDist_le_length w α)
  have hperc := su3_even_L_defect_percolation_walk_le L hEven hε hβ hroot T R hsep
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hsub :
      su3RootedBoxEscapeDefectEvent L ε root R ⊆
        {links | ∃ γ ∈ nativeComponents (su3DefectPlaquetteSet L ε links),
          root ∈ γ ∧ ∃ q ∈ γ, q ∈ T} := by
    intro links ⟨γ, hγcomp, hrootγ, q, hqγ, α, hα⟩
    refine ⟨γ, hγcomp, hrootγ, q, hqγ, Finset.mem_filter.mpr ⟨?_, α, hα⟩⟩
    simp only [nativeComponents, Finset.mem_image, Finset.mem_univ, true_and] at hγcomp
    rcases hγcomp with ⟨c, rfl⟩
    have hqS := nativeComponentFinset_subset c hqγ
    have hqS' : q ∈ fourDimensionalPlaquetteSet L ∧
        ε ≤ su3ClassCost (fourDimensionalPlaquette links q.1 q.2.1 q.2.2) := by
      simpa [su3DefectPlaquetteSet] using hqS
    exact hqS'.1
  have hmono := measureReal_mono hsub (measure_ne_top μ _)
  exact ⟨hmono.trans hperc.1, hperc.2⟩

end RootedPeierlsNonPercolation

section LocalSmallFieldDominance

private theorem prob_real_sub_compl_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) :
    1 - μ.real Eᶜ ≤ μ.real E := by
  have huniv : μ.real (Set.univ : Set Ω) = 1 := by simp [Measure.real_def]
  have hle : μ.real (Set.univ : Set Ω) ≤ μ.real E + μ.real Eᶜ := by
    rw [← Set.union_compl_self E]
    exact measureReal_union_le E Eᶜ
  linarith

/-- **Finite-region local small-field lower bound via rooted contour union bound
(uniform in all even 4D tori `L = 2 * M`):**
for every even `L ≥ 2`, `ε > 0`, `β ≥ su3PeierlsCrossoverBeta ε`, and every finite plaquette
region `B ⊆ fourDimensionalPlaquetteSet L`,
`1 - (B.card : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) ≤ P_{L,β}(∀ p ∈ B, su3ClassCost (P_p) < ε)`,
and simultaneously `1 - (B.card : ℝ) / 257 ^ 2 ≤ P_{L,β}(su3LocalSmallFieldEvent L ε B)`.
Derived constructively from `su3_even_L_rooted_contour_event_prob_le` (consuming
`su3_wilson_even_L_rooted_connected_contour_peierls_sum_le`). -/
theorem su3_even_L_local_small_field_contour_lower_bound
    (L : ℕ) [NeZero L] (hEven : Even L) {ε β : ℝ} (hε : 0 < ε)
    (hβ : su3PeierlsCrossoverBeta ε ≤ β)
    {B : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)}
    (hB : B ⊆ fourDimensionalPlaquetteSet L) :
    (1 - (B.card : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          (su3LocalSmallFieldEvent L ε B)))) ∧
      1 - (B.card : ℝ) / (257 : ℝ) ^ 2 ≤
        (((su3FiniteWilsonProbability L β
            (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
            ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
          Measure (FourDimensionalGroupLinks SU3Matrix L)).real
            (su3LocalSmallFieldEvent L ε B)) := by
  let μ : Measure (FourDimensionalGroupLinks SU3Matrix L) :=
    (su3FiniteWilsonProbability L β
      (by linarith [su3_peierls_crossover_beta_ge_one ε]) :
      ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L))
  have hcompl_sub :
      (su3LocalSmallFieldEvent L ε B)ᶜ ⊆ ⋃ p ∈ B, su3RootedContourEvent L ε p := by
    intro links hlinks
    rw [su3LocalSmallFieldEvent_compl_eq_biUnion, Set.mem_iUnion₂] at hlinks
    rcases hlinks with ⟨p, hpB, hdef⟩
    rw [Set.mem_iUnion₂]
    refine ⟨p, hpB, {p}, singleton_mem_su3ConnectedRootedContours (hB hpB), ?_⟩
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact hdef
  have hbad_le_sum :
      μ.real (su3LocalSmallFieldEvent L ε B)ᶜ ≤
        ∑ p ∈ B, μ.real (su3RootedContourEvent L ε p) := by
    exact (measureReal_mono hcompl_sub (measure_ne_top μ _)).trans
      (measureReal_biUnion_finset_le B (su3RootedContourEvent L ε))
  have hsum_w :
      (∑ p ∈ B, μ.real (su3RootedContourEvent L ε p)) ≤
        (B.card : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) := by
    calc
      (∑ p ∈ B, μ.real (su3RootedContourEvent L ε p))
        ≤ ∑ _p ∈ B, (2 * su3DefectPerPlaquetteWeight β ε) :=
            Finset.sum_le_sum fun p _ =>
              (su3_even_L_rooted_contour_event_prob_le L hEven hε hβ p).1
      _ = (B.card : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have htwo_w : 2 * su3DefectPerPlaquetteWeight β ε ≤ 1 / (257 : ℝ) ^ 2 :=
    (su3_wilson_even_L_rooted_connected_contour_peierls_sum_le L hEven hε hβ
      (default, 0, 0)).2
  have hbad_w :
      μ.real (su3LocalSmallFieldEvent L ε B)ᶜ ≤
        (B.card : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) :=
    hbad_le_sum.trans hsum_w
  have hbad_257 :
      μ.real (su3LocalSmallFieldEvent L ε B)ᶜ ≤ (B.card : ℝ) / (257 : ℝ) ^ 2 := by
    calc
      μ.real (su3LocalSmallFieldEvent L ε B)ᶜ
        ≤ (B.card : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) := hbad_w
      _ ≤ (B.card : ℝ) * (1 / (257 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left htwo_w (Nat.cast_nonneg B.card)
      _ = (B.card : ℝ) / (257 : ℝ) ^ 2 := by ring
  have hprob := prob_real_sub_compl_le μ (su3LocalSmallFieldEvent L ε B)
  exact ⟨by linarith, by linarith⟩

/-- Explicit coupling threshold `β_{box}(K, ε, δ) ≥ su3PeierlsCrossoverBeta ε` for
`L`-uniform local small-field dominance with failure probability at most `δ` on any
finite region of size at most `K`. -/
noncomputable def su3BoxSmallFieldBeta (K : ℕ) (ε δ : ℝ) : ℝ :=
  max (su3PeierlsCrossoverBeta ε)
    ((Nat.factorial 65 : ℝ) * 24 ^ 65 *
      ((2 * (K : ℝ) / δ) *
        ((1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64)) /
      ε ^ 65)

theorem su3_box_small_field_beta_ge_crossover (K : ℕ) (ε δ : ℝ) :
    su3PeierlsCrossoverBeta ε ≤ su3BoxSmallFieldBeta K ε δ :=
  le_max_left _ _

/-- **Constructive finite-box local small-field dominance (uniform in even `L = 2 * M`):**
for any box cardinality bound `K`, tolerance `δ > 0`, threshold `ε > 0`, and
`β ≥ su3BoxSmallFieldBeta K ε δ`, EVERY even 4D torus `L = 2 * M` (`[NeZero L]`)
and EVERY region `B ⊆ fourDimensionalPlaquetteSet L` with `B.card ≤ K` satisfies
`1 - δ ≤ P_{L,β}(∀ p ∈ B, su3ClassCost (P_p) < ε)`. -/
theorem su3_even_L_box_small_field_dominance
    (L : ℕ) [NeZero L] (hEven : Even L) (K : ℕ) {ε δ β : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hβ : su3BoxSmallFieldBeta K ε δ ≤ β)
    {B : Finset (FourDimensionalTorusSite L × Fin 4 × Fin 4)}
    (hB : B ⊆ fourDimensionalPlaquetteSet L) (hBK : B.card ≤ K) :
    1 - δ ≤
      ((((su3FiniteWilsonProbability L β
          (by linarith [su3_peierls_crossover_beta_ge_one ε,
            su3_box_small_field_beta_ge_crossover K ε δ]) :
          ProbabilityMeasure (FourDimensionalGroupLinks SU3Matrix L)) :
        Measure (FourDimensionalGroupLinks SU3Matrix L)).real
          (su3LocalSmallFieldEvent L ε B))) := by
  have hc_pos : 0 < su3HaarBallLowerCoeff := su3_haar_ball_lower_coeff_pos
  have hβcross : su3PeierlsCrossoverBeta ε ≤ β :=
    (su3_box_small_field_beta_ge_crossover K ε δ).trans hβ
  have hβ1 : 1 ≤ β := (su3_peierls_crossover_beta_ge_one ε).trans hβcross
  have hβ0 : 0 ≤ β := by linarith
  let D₀ : ℝ := (1 / su3HaarBallLowerCoeff) ^ 16 * Real.exp 64 * 6 ^ 64
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  let A : ℝ := (2 * (K : ℝ) / δ) * D₀
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hcrit : (Nat.factorial 65 : ℝ) * 24 ^ 65 * A / ε ^ 65 ≤ β :=
    (le_max_right _ _).trans hβ
  have hmul : (Nat.factorial 65 : ℝ) * 24 ^ 65 * A ≤ β * ε ^ 65 :=
    (div_le_iff₀ (pow_pos hε 65)).mp hcrit
  have htaylor : (β * ε / 24) ^ 65 / (Nat.factorial 65 : ℝ) ≤ Real.exp (β * ε / 24) :=
    Real.pow_div_factorial_le_exp (β * ε / 24)
      (div_nonneg (mul_nonneg hβ0 hε.le) (by norm_num)) 65
  have hpoly : A * β ^ 64 ≤ (β * ε / 24) ^ 65 / (Nat.factorial 65 : ℝ) := by
    have hfac_pos : (0 : ℝ) < (24 : ℝ) ^ 65 * (Nat.factorial 65 : ℝ) := by positivity
    rw [div_pow, div_div, le_div_iff₀ hfac_pos]
    calc
      A * β ^ 64 * ((24 : ℝ) ^ 65 * (Nat.factorial 65 : ℝ))
        = ((Nat.factorial 65 : ℝ) * 24 ^ 65 * A) * β ^ 64 := by ring
      _ ≤ (β * ε ^ 65) * β ^ 64 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hβ0 64)
      _ = (β * ε) ^ 65 := by ring
  have hexp_ge : A * β ^ 64 ≤ Real.exp (β * ε / 24) := hpoly.trans htaylor
  have hexp_inv : A * β ^ 64 * Real.exp (-(β * ε / 24)) ≤ 1 := by
    rw [Real.exp_neg]
    calc
      A * β ^ 64 * (Real.exp (β * ε / 24))⁻¹
        ≤ Real.exp (β * ε / 24) * (Real.exp (β * ε / 24))⁻¹ :=
          mul_le_mul_of_nonneg_right hexp_ge (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hK_bound : (K : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) ≤ δ := by
    have hdiv : (K : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) / δ ≤ 1 := by
      have hrew :
          (K : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) / δ =
            A * β ^ 64 * Real.exp (-(β * ε / 24)) := by
        dsimp [A, D₀, su3DefectPerPlaquetteWeight, su3WeakCouplingEntropyCoeff]
        rw [mul_pow (6 : ℝ) β 64]
        ring
      rw [hrew]
      exact hexp_inv
    exact (div_le_one hδ).mp hdiv
  have hw0 : 0 ≤ 2 * su3DefectPerPlaquetteWeight β ε := by
    linarith [su3_defect_per_plaquette_weight_nonneg β ε]
  have hB_bound : (B.card : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) ≤ δ := by
    calc
      (B.card : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε)
        ≤ (K : ℝ) * (2 * su3DefectPerPlaquetteWeight β ε) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hBK) hw0
      _ ≤ δ := hK_bound
  have hbase := (su3_even_L_local_small_field_contour_lower_bound L hEven hε hβcross hB).1
  linarith

end LocalSmallFieldDominance

end RequestProject.YangMills
