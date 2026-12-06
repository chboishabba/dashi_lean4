/-
Johl Brown / DASHI: source-aligned formalization candidate, agent-assisted.
Michel Fliess, Matrices de Hankel, Journal de Mathématiques Pures et Appliquées 53 (1974), 197–222;
classical realization theorem; see also Fijalkow, Lagarde and Ohlmann,
Tight bounds using Hankel matrix for arithmetic circuits with unique parse
trees (2018), §2 Theorem 7 (citation also used by upstream).
CSLib Frontier 39bf4f39bb74e497204a508c06e3d308fa292e0f,
Weighted/Hankel.lean (Samuel Schlesinger, Olivia Daniels), Weighted/Rep.lean
(Anthropic, Samuel Schlesinger), and Noncommutative/Nisan.lean.
Upstream definitions imported, no copied implementation or new ownership
claim for classical results. Contextual interpretation reuses the original
DASHI/JMD observer and residual owners with their existing provenance;
Paper 8 directional manuscript #1567 b7519d8b.
Source-written; exact-head Lean elaboration / axiom audit NOT executed.
-/
import CslibFrontier.Computability.Automata.Weighted.Hankel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.Fin
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.RealLine
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.TwoSite
import CslibFrontier.Foundations.Geometry.CAT0.Geodesic

namespace Dashi.CSLibWeld

open Cslib.Automata.Weighted Matrix
open scoped BigOperators

variable {K Ω : Type*} [Field K]

def hankel (f : Series K Ω) : Matrix (List Ω) (List Ω) K :=
  Matrix.of fun u v => f (u ++ v)

def columnSpace (f : Series K Ω) : Submodule K (List Ω → K) :=
  Submodule.span K (Set.range (hankel f).col)

def column (f : Series K Ω) (v : List Ω) : columnSpace f :=
  ⟨(hankel f).col v, Submodule.subset_span ⟨v, rfl⟩⟩

private def shift (a : Ω) : (List Ω → K) →ₗ[K] (List Ω → K) :=
  LinearMap.funLeft K K (fun u => u ++ [a])

private theorem shift_column (f : Series K Ω) (a : Ω) (v : List Ω) :
    shift a (column f v : List Ω → K) = (column f (a :: v) : List Ω → K) := by
  funext u
  change f ((u ++ [a]) ++ v) = f (u ++ a :: v)
  simp [List.append_assoc]

private theorem shift_mem (f : Series K Ω) (a : Ω) :
    ∀ g ∈ columnSpace f, shift a g ∈ columnSpace f := by
  have h : columnSpace f ≤ (columnSpace f).comap (shift a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change shift a (column f v : List Ω → K) ∈ columnSpace f
    rw [shift_column]
    exact (column f (a :: v)).property
  exact fun g hg => h hg

private def shiftOn (f : Series K Ω) (a : Ω) :
    columnSpace f →ₗ[K] columnSpace f :=
  (shift a).restrict (shift_mem f a)

private theorem shiftOn_column (f : Series K Ω) (a : Ω) (v : List Ω) :
    shiftOn f a (column f v) = column f (a :: v) :=
  Subtype.ext (shift_column f a v)

section Basis

variable (f : Series K Ω) {Q : Type*} [Fintype Q]
variable (b : Module.Basis Q K (columnSpace f))

noncomputable def realization : Rep K Ω Q where
  lam i := (b i : List Ω → K) []
  mu a := Matrix.of fun i j => b.repr (shiftOn f a (b j)) i
  gam i := b.repr (column f []) i

private theorem shift_coordinates (a : Ω) (x : columnSpace f) :
    (realization f b).mu a *ᵥ (fun j => b.repr x j) =
      fun i => b.repr (shiftOn f a x) i := by
  classical
  funext i
  have h := congrArg (fun y : columnSpace f => b.repr (shiftOn f a y) i)
    (b.sum_repr x)
  change b.repr (shiftOn f a (∑ j, b.repr x j • b j)) i =
    b.repr (shiftOn f a x) i at h
  simpa [realization, Matrix.mulVec, dotProduct, map_sum, map_smul,
    smul_eq_mul, mul_comm] using h

theorem realization_tail (v : List Ω) :
    (realization f b).tail v = fun i => b.repr (column f v) i := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [Rep.tail, ih, shift_coordinates, shiftOn_column]

theorem realization_series : (realization f b).series = f := by
  classical
  funext v
  rw [Rep.series, realization_tail]
  have h := congrArg (fun y : columnSpace f => (y : List Ω → K) [])
    (b.sum_repr (column f v))
  change (∑ j, b.repr (column f v) j • b j : columnSpace f).val [] =
    f ([] ++ v) at h
  simpa [realization, dotProduct, Submodule.coe_sum, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm] using h

end Basis

theorem exists_rep_of_finite_columnSpace (f : Series K Ω)
    [FiniteDimensional K (columnSpace f)] :
    ∃ r : Rep K Ω (Fin (Module.finrank K (columnSpace f))), r.series = f :=
  ⟨realization f (Module.finBasis K (columnSpace f)),
    realization_series f (Module.finBasis K (columnSpace f))⟩

/-- Fliess converse at the actual infinite matrix cardinal rank.
The zero series is included: Fin 0 is a legitimate state type. -/
theorem exists_rep_of_cRank_eq_nat (f : Series K Ω) (n : ℕ)
    (h : (hankel f).cRank = n) :
    ∃ r : Rep K Ω (Fin n), r.series = f := by
  letI : Module.Finite K (columnSpace f) :=
    Module.finite_of_rank_eq_nat (show Module.rank K (columnSpace f) = n from h)
  have hn : Module.finrank K (columnSpace f) = n := by
    simpa [Matrix.cRank, columnSpace, Module.finrank] using congrArg Cardinal.toNat h
  rw [← hn]
  exact exists_rep_of_finite_columnSpace f

/-- The existing upstream lower bound applies to every competing realization. -/
theorem rank_le_every_rep (f : Series K Ω) {Q : Type*} [Fintype Q]
    (r : Rep K Ω Q) (hr : r.series = f) :
    (hankel f).cRank ≤ Fintype.card Q := by
  rw [← hr]
  exact r.cRank_hankel_le


/-- The original DASHI boundary-phase consumer, now on any finite
abelian group. Standard finite group automaton; the cross-domain
application is DASHI, not a claim to have invented the group automaton. -/
section Phase

variable {F G : Type} [Field F] [AddCommGroup G] [Fintype G] [DecidableEq G]

def phaseSeries (s : G) : Series F G := fun w =>
  if w.sum = s then 1 else 0

def phaseRep (s : G) : Rep F G G where
  lam i := if i = 0 then 1 else 0
  mu a := Matrix.of fun i j => if j = i + a then 1 else 0
  gam i := if i = s then 1 else 0

theorem phaseRep_tail (s : G) (w : List G) (i : G) :
    (phaseRep (F := F) s).tail w i = if i + w.sum = s then 1 else 0 := by
  induction w generalizing i with
  | nil => simp [Rep.tail, phaseRep]
  | cons a w ih =>
    rw [Rep.tail]
    change (∑ j : G, (if j = i + a then (1 : F) else 0) *
        (phaseRep (F := F) s).tail w j) =
      if i + (a :: w).sum = s then 1 else 0
    rw [Finset.sum_eq_single (i + a)]
    · simp [ih, List.sum_cons, add_assoc]
    · intro j _ hj
      simp [hj]
    · simp

theorem phaseRep_series (s : G) :
    (phaseRep (F := F) s).series = phaseSeries s := by
  funext w
  change (∑ i : G, (if i = 0 then (1 : F) else 0) *
      (phaseRep (F := F) s).tail w i) = _
  rw [Finset.sum_eq_single 0]
  · simp [phaseRep_tail, phaseSeries]
  · intro i _ hi
    simp [hi]
  · simp

/-- Full-size identity minor: a suffix labelled s-j cancels exactly
the prefix j. This survives characteristic dividing the group order. -/
theorem phase_hankel_identity_minor (s : G) :
    (hankel (phaseSeries (F := F) s)).submatrix
      (fun i : G => [i]) (fun j : G => [s-j]) = (1 : Matrix G G F) := by
  ext i j
  have h : i + (s - j) = s ↔ i = j := by
    constructor
    · intro he
      have he' := congrArg (fun x : G => x - s + j) he
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using he'
    · rintro rfl
      abel
  simp [hankel, phaseSeries, Matrix.submatrix, Matrix.one_apply, h]

theorem phase_hankel_rank (s : G) :
    (hankel (phaseSeries (F := F) s)).cRank = Fintype.card G := by
  apply le_antisymm
  · exact rank_le_every_rep _ (phaseRep s) (phaseRep_series s)
  · have h := Matrix.cRank_submatrix_le (hankel (phaseSeries (F := F) s))
      (fun i : G => [i]) (fun j : G => [s-j])
    rw [phase_hankel_identity_minor] at h
    simpa [Matrix.cRank_one] using h

end Phase

end Dashi.CSLibWeld

namespace Dashi.CSLibWeld.Price

open Cslib.PartyTensor

/-- Already proved upstream real-line price theorem, applied to an actual
two-ray coordinate chart. Not an all-ray tripod certificate. -/
theorem isPrice_of_real_chart (K : Type) [Field K] {Y : Type*} (c : Y → ℝ) :
    IsPrice K (fun a b => dist (c a) (c b)) :=
  (isPrice_real_dist K).comp c

/-- Three distinct leaf cut ranks have vector (8,1,1) and permutations.
Their direct sum has cut ranks (10,10,10). The proposed geometric mean
would give 10 > 2+2+2, violating the covering inequality.
Numeric exact cube comparison, not a claim that all spectral points fail. -/
theorem tripod_geomean_cover_obstruction : (8+1+1 : ℕ) > 3*2 := by decide


/-
Péter Vrana and Jeroen Zuiddam, The asymptotic spectrum of tensors is
connected, arXiv:2611.34664v1, posted 25 Nov 2026, Theorem 4.12
(credits Wigderson–Zuiddam, Theorem 12.23 and Lemma 8.8).
This theorem supplies a spectral point with simultaneous singleton
cut-mixture wire exponents over any field. The donor theorem itself
is not imported as an axiom here. The following conditional receiver
specifies its exact required output, and proves the metric lift using
CSLib's native price and geodesic definitions. See Agda roadmap §67.
-/

def unitStarDist {I : Type*} [DecidableEq I] (x y : Option I) : ℝ :=
  if x = y then 0 else if x = none ∨ y = none then 1 else 2

def spiderDist {I : Type*} [DecidableEq I] (x y : I × ℝ≥0) : ℝ :=
  if x.1 = y.1 then |(x.2 : ℝ) - (y.2 : ℝ)| else (x.2 : ℝ) + (y.2 : ℝ)

def leafWeight {I : Type*} (m : ℕ) (x : Option I) : ℝ :=
  match x with
  | none => 0
  | some _ => 1 / (m : ℝ)

/-- Source theorem receiver on a finite vertex set. The external
spectral existence is an explicit argument, not a postulate. -/
theorem unitStar_isPrice_of_wireMixture (K : Type) [Field K] (I : Type)
    [Fintype I] [DecidableEq I] [Nonempty I]
    (F : SpectralPoint K (Option I))
    (hF : ∀ a b, F.wireExponent a b =
      if a = b then 0 else leafWeight (Fintype.card I) a + leafWeight (Fintype.card I) b) :
    IsPrice K (unitStarDist (I := I)) := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h := (isPrice_wireExponent F).smul hm.le
  convert h using 1
  funext a b
  rw [hF]
  cases a <;> cases b <;> simp [unitStarDist, leafWeight, hm.ne'] <;>
    (try split_ifs) <;> field_simp <;> ring

/-- From a unit star admitted as a price, the CAT(0) completion
gives exact geodesic radial segments with distances to the other
arms forced by triangle equality. This covers arbitrary finite
placements of an unbounded spider after rescaling. -/
theorem spider_isPrice_of_unitStar (K : Type) [Field K] (I : Type)
    [DecidableEq I] (hstar : IsPrice K (unitStarDist (I := I))) :
    IsPrice K (spiderDist (I := I)) := by
  classical
  obtain ⟨X, _, _, f, hX, hf⟩ :=
    Cslib.Circuits.Arithmetic.Separation.Curvature.exists_completeCAT0Space_of_isPrice hstar
  have hone (a : I) : dist (f none) (f (some a)) = 1 := by
    rw [hf]
    simp [unitStarDist]
  have htwo (a b : I) (hab : a ≠ b) : dist (f (some a)) (f (some b)) = 2 := by
    rw [hf]
    simp [unitStarDist, hab]
  intro n g
  let r (i : Fin n) : ℝ := (g i).2
  let R : ℝ := 1 + ∑ i, r i
  have hr (i : Fin n) : 0 ≤ r i := (g i).2.property
  have hR : 0 < R := by
    dsimp [R]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hr i)]
  have hrR (i : Fin n) : r i ≤ R := by
    have hi := Finset.single_le_sum (f := r) (fun j _ => hr j) (Finset.mem_univ i)
    dsimp [R]
    linarith
  let t (i : Fin n) := r i / R
  have ht0 (i : Fin n) : 0 ≤ t i := div_nonneg (hr i) hR.le
  have ht1 (i : Fin n) : t i ≤ 1 := (div_le_one hR).2 (hrR i)
  let z (i : Fin n) := Cslib.CAT0.geod (f none) (f (some (g i).1)) (t i)
  have hz0 (i : Fin n) : dist (f none) (z i) = t i := by
    dsimp [z]
    rw [Cslib.CAT0.dist_geod_left _ _ (ht0 i) (ht1 i), hone, mul_one]
  have hz1 (i : Fin n) : dist (z i) (f (some (g i).1)) = 1 - t i := by
    dsimp [z]
    rw [Cslib.CAT0.dist_geod_right _ _ (ht0 i) (ht1 i), hone, mul_one]
  have hscale (i : Fin n) : R * t i = r i := by
    dsimp [t]
    field_simp [hR.ne']
  have hsame (i j : Fin n) (hij : (g i).1 = (g j).1) :
      dist (z i) (z j) = |t i - t j| := by
    rcases le_total (t i) (t j) with ht | ht
    · change dist (Cslib.CAT0.geod (f none) (f (some (g i).1)) (t i))
        (Cslib.CAT0.geod (f none) (f (some (g j).1)) (t j)) = _
      rw [hij, Cslib.CAT0.dist_geod_geod_self _ _ (ht0 j) (ht1 j) (ht0 i) ht,
        hone, mul_one, abs_of_nonpos (sub_nonpos.mpr ht)]
      ring
    · change dist (Cslib.CAT0.geod (f none) (f (some (g i).1)) (t i))
        (Cslib.CAT0.geod (f none) (f (some (g j).1)) (t j)) = _
      rw [hij, dist_comm (Cslib.CAT0.geod _ _ (t i)),
        Cslib.CAT0.dist_geod_geod_self _ _ (ht0 i) (ht1 i) (ht0 j) ht,
        hone, mul_one, abs_of_nonneg (sub_nonneg.mpr ht)]
  have hdiff (i j : Fin n) (hij : (g i).1 ≠ (g j).1) :
      dist (z i) (z j) = t i + t j := by
    have hu := dist_triangle (z i) (f none) (z j)
    rw [dist_comm (z i) (f none), hz0, hz0] at hu
    have h1 := dist_triangle (f (some (g i).1)) (z i) (f (some (g j).1))
    rw [htwo _ _ hij, dist_comm (f (some (g i).1)) (z i), hz1] at h1
    have h2 := dist_triangle (z i) (z j) (f (some (g j).1))
    rw [hz1] at h2
    linarith
  have heq : (fun i j => spiderDist (g i) (g j)) =
      (fun i j => R * dist (z i) (z j)) := by
    funext i j
    by_cases hij : (g i).1 = (g j).1
    · rw [spiderDist, if_pos hij, hsame i j hij]
      change |r i - r j| = R * |t i - t j|
      rw [← hscale i, ← hscale j, ← mul_sub, abs_mul, abs_of_nonneg hR.le]
    · rw [spiderDist, if_neg hij, hdiff i j hij, mul_add, hscale, hscale]
      rfl
  rw [heq]
  exact (hX.smul hR.le).mem z

/-- Orthogonal ray coordinates give a uniform squared-distance comparison.
This is the elementary Hilbert comparison, not a claim that the full
price-metric family embeds in Hilbert space. -/
def spiderHilbertSq {I : Type*} [DecidableEq I] (x y : I × ℝ≥0) : ℝ :=
  if x.1 = y.1 then ((x.2 : ℝ) - (y.2 : ℝ))^2
  else (x.2 : ℝ)^2 + (y.2 : ℝ)^2

theorem spider_squared_distortion {I : Type*} [DecidableEq I]
    (x y : I × ℝ≥0) :
    spiderHilbertSq x y ≤ (spiderDist x y)^2 ∧
    (spiderDist x y)^2 ≤ 2 * spiderHilbertSq x y := by
  by_cases h : x.1 = y.1
  · simp only [spiderHilbertSq, spiderDist, if_pos h, sq_abs]
    constructor
    · exact le_rfl
    · nlinarith [sq_nonneg ((x.2 : ℝ) - (y.2 : ℝ))]
  · simp only [spiderHilbertSq, spiderDist, if_neg h]
    constructor
    · nlinarith [mul_nonneg x.2.property y.2.property]
    · nlinarith [sq_nonneg ((x.2 : ℝ) - (y.2 : ℝ))]

end Dashi.CSLibWeld.Price
