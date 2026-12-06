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
import CslibFrontier.Foundations.Geometry.CAT0.Quadrilateral
import CslibFrontier.Foundations.Geometry.CAT0.ProdLp
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum
import CslibFrontier.Computability.Circuit.Boolean.SortingCheck
import Mathlib.Algebra.MvPolynomial.Eval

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

/- Johl Brown / DASHI, agent-assisted crossing receiver; classical CAT(0)
quadrilateral inequality; CSLib Vincent Liew Quadrilateral.lean and Anthropic /
Christian Reitwiessner price completion at 39bf4f39. Prior Vrana–Zuiddam
arXiv:2611.34664, non-crossing positive result; no priority claim. -/

namespace Dashi.CSLibWeld.Crossing

open Cslib.PartyTensor
open Cslib.Circuits.Arithmetic.Separation.Curvature

/-- Direct receiver of Anthropic's price completion and Vincent Liew's
CAT(0) quadrilateral theorem. No new spectral-point axiom. -/
theorem price_quad_nonneg {K V : Type} [Field K] {d : V → V → ℝ}
    (hd : IsPrice K d) (a b e c : V) :
    0 ≤ d a b ^ 2 + d b e ^ 2 + d e c ^ 2 + d c a ^ 2 -
        d a e ^ 2 - d b c ^ 2 := by
  obtain ⟨X, _, _, f, _, hf⟩ := exists_completeCAT0Space_of_isPrice hd
  simpa only [Cslib.CAT0.quadDefect, hf] using
    Cslib.CAT0.quadDefect_nonneg (f a) (f b) (f e) (f c)

/-- Four joint incidence cells. The three two-two cuts are the first
bit, second bit and their XOR. The remaining four nontrivial cuts
are singleton cuts. Restrict arbitrary ambient cuts to these cells
and coalesce complement-equivalent cuts before using this table. -/
abbrev Cell := Bool × Bool

def cutTable (a b c : ℝ) (s : Cell → ℝ) (u v : Cell) : ℝ :=
  if u = v then 0 else
    s u + s v +
    (if u.1 = v.1 then 0 else a) +
    (if u.2 = v.2 then 0 else b) +
    (if (u.1 == u.2) = (v.1 == v.2) then 0 else c)

def defect (d : Cell → Cell → ℝ) : ℝ :=
    d (false,false) (true,false)^2 +
    d (true,false) (true,true)^2 +
    d (true,true) (false,true)^2 +
    d (false,true) (false,false)^2 -
    d (false,false) (true,true)^2 -
    d (true,false) (false,true)^2

def singletonDebt (s : Cell → ℝ) : ℝ :=
  (s (false,false) - s (true,true))^2 +
  (s (true,false) - s (false,true))^2 +
  2 * (s (false,false) + s (true,true)) *
      (s (true,false) + s (false,true))

theorem cutTable_defect (a b c : ℝ) (s : Cell → ℝ) :
    defect (cutTable a b c s) =
      4 * (c * (a+b) + c^2 - a*b) +
      4*c*(s (false,false)+s (true,false)+s (true,true)+s (false,true)) +
      singletonDebt s := by
  norm_num [defect, cutTable, singletonDebt]
  <;> ring

theorem crossing_compensation_necessary {K : Type} [Field K]
    (a b c : ℝ) (s : Cell → ℝ) (h : IsPrice K (cutTable a b c s)) :
    4*a*b ≤ 4*(c*(a+b)+c^2) +
      4*c*(s (false,false)+s (true,false)+s (true,true)+s (false,true)) +
      singletonDebt s := by
  have hd : 0 ≤ defect (cutTable a b c s) :=
    price_quad_nonneg h (false,false) (true,false) (true,true) (false,true)
  rw [cutTable_defect] at hd
  linarith

theorem pure_crossing_not_price (K : Type) [Field K] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ¬ IsPrice K (cutTable a b 0 (fun _ => 0)) := by
  intro h
  have hn := crossing_compensation_necessary a b 0 (fun _ => 0) h
  have hp := mul_pos ha hb
  norm_num [singletonDebt] at hn
  nlinarith

/-- A crossing witness survives any pullback preserving its four
joint cells; do not claim that a quotient which erases them does. -/
theorem crossing_refutes_ambient_price {K V : Type} [Field K]
    {d : V → V → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : Cell → V)
    (hg : ∀ u v, d (g u) (g v) = cutTable a b 0 (fun _ => 0) u v) :
    ¬ IsPrice K d := by
  intro h
  apply pure_crossing_not_price K ha hb
  convert h.comp g using 1
  exact funext₂ fun u v => (hg u v).symm

/-- Robust four-cell obstruction. Squared distances of a price must
obey the quadrilateral inequality even if the target is approximate. -/
theorem approximate_crossing_debt {K : Type} [Field K]
    {d : Cell → Cell → ℝ} (hd : IsPrice K d)
    {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (hsmall : ε ≤ a+b)
    (hclose : ∀ u v, |d u v - cutTable a b 0 (fun _ => 0) u v| ≤ ε) :
    2*a*b ≤ 4*(a+b)*ε + ε^2 := by
  have bound (u v : Cell) : -ε ≤ d u v - cutTable a b 0 (fun _ => 0) u v ∧ d u v - cutTable a b 0 (fun _ => 0) u v ≤ ε := abs_le.mp (hclose u v)
  have h1 : d (false,false) (true,false) ≤ a+ε := by
    have h := (bound (false,false) (true,false)).2
    norm_num [cutTable] at h
    linarith
  have h2 : d (true,false) (true,true) ≤ b+ε := by
    have h := (bound (true,false) (true,true)).2
    norm_num [cutTable] at h
    linarith
  have h3 : d (true,true) (false,true) ≤ a+ε := by
    have h := (bound (true,true) (false,true)).2
    norm_num [cutTable] at h
    linarith
  have h4 : d (false,true) (false,false) ≤ b+ε := by
    have h := (bound (false,true) (false,false)).2
    norm_num [cutTable] at h
    linarith
  have h5 : a+b-ε ≤ d (false,false) (true,true) := by
    have h := (bound (false,false) (true,true)).1
    norm_num [cutTable] at h
    linarith
  have h6 : a+b-ε ≤ d (true,false) (false,true) := by
    have h := (bound (true,false) (false,true)).1
    norm_num [cutTable] at h
    linarith
  have hq := price_quad_nonneg hd (false,false) (true,false) (true,true) (false,true)
  have p1 := pow_le_pow_left₀ (hd.nonneg _ _) h1 2
  have p2 := pow_le_pow_left₀ (hd.nonneg _ _) h2 2
  have p3 := pow_le_pow_left₀ (hd.nonneg _ _) h3 2
  have p4 := pow_le_pow_left₀ (hd.nonneg _ _) h4 2
  have p5 := pow_le_pow_left₀ (sub_nonneg.mpr hsmall) h5 2
  have p6 := pow_le_pow_left₀ (sub_nonneg.mpr hsmall) h6 2
  nlinarith only [hq,p1,p2,p3,p4,p5,p6]

end Dashi.CSLibWeld.Crossing


/-!
Johl Brown / DASHI, agent-assisted. Exact reverse receiver of the two-class
missing-phase distance table. Vincent Liew, CSLib Frontier
Foundations/Geometry/CAT0/ProdLp.lean and Quadrilateral.lean at 39bf4f39;
classical metric tree and CAT(0) product constructions. No claim that
Euclidean products of spectral price spaces are themselves price spaces.
-/
namespace Dashi.CSLibWeld.TwoClass

open Cslib.PartyTensor
open Dashi.CSLibWeld.Crossing

/-- Alternating the two classes around a quadrilateral gives the universal
CAT(0) necessary inequality. This is a price receiver, not sufficiency. -/
theorem price_twoClass_necessary {K V : Type} [Field K] {d : V → V → ℝ}
    (hd : IsPrice K d) (p₀ p₁ n₀ n₁ : V) (A B : ℝ)
    (h₀ : d p₀ n₀ = B) (h₁ : d n₀ p₁ = B)
    (h₂ : d p₁ n₁ = B) (h₃ : d n₁ p₀ = B)
    (hp : d p₀ p₁ = A) (hn : d n₀ n₁ = A) :
    A^2 ≤ 2*B^2 := by
  have h := price_quad_nonneg hd p₀ n₀ p₁ n₁
  rw [h₀,h₁,h₂,h₃,hp,hn] at h
  linarith

/-- Two independent tree coordinates and an extra real coordinate. -/
def plusPoint {X : Type} (o u : X) (z : ℝ) :
    WithLp 2 (X × WithLp 2 (X × ℝ)) :=
  WithLp.toLp 2 (u, WithLp.toLp 2 (o,z))

def minusPoint {X : Type} (o u : X) (z : ℝ) :
    WithLp 2 (X × WithLp 2 (X × ℝ)) :=
  WithLp.toLp 2 (o, WithLp.toLp 2 (u,-z))

theorem plusPoint_dist_sq {X : Type} [MetricSpace X] (o u v : X) (z : ℝ) :
    dist (plusPoint o u z) (plusPoint o v z)^2 = dist u v^2 := by
  simp [plusPoint, WithLp.prod_dist_sq_eq_add]

theorem minusPoint_dist_sq {X : Type} [MetricSpace X] (o u v : X) (z : ℝ) :
    dist (minusPoint o u z) (minusPoint o v z)^2 = dist u v^2 := by
  simp [minusPoint, WithLp.prod_dist_sq_eq_add]

theorem crossPoint_dist_sq {X : Type} [MetricSpace X] (o u v : X) (z : ℝ) :
    dist (plusPoint o u z) (minusPoint o v z)^2 =
      dist u o^2 + dist o v^2 + 4*z^2 := by
  simp only [plusPoint, minusPoint, WithLp.prod_dist_sq_eq_add,
    WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sq_abs]
  ring

/-- With spokes of length A/2 and between-class offset 2z the
cross squared distance is A²/2 + 4z². The missing-phase example is
A=4,z=1/2, so B=3. The full product is CAT(0) by the imported
CompleteCAT0Space.prodLp instance when all three factors are CAT(0). -/
theorem crossPoint_radial_sq {X : Type} [MetricSpace X] (o u v : X)
    (A z : ℝ) (hu : dist u o = A/2) (hv : dist o v = A/2) :
    dist (plusPoint o u z) (minusPoint o v z)^2 = A^2/2 + 4*z^2 := by
  rw [crossPoint_dist_sq, hu, hv]
  ring

/-- Zero-sum test on two equally sized classes. The scalar formula
is the ordered within-class sum minus the ordered cross-class sum.
This is not an assertion that all CAT(0) spaces have negative type. -/
theorem twoClass_signed_sum (m A B : ℝ) :
    2*m*(m-1)*A^2 - 2*m^2*B^2 =
      2*m*((m-1)*A^2-m*B^2) := by ring

theorem missingPhase_signed_sum :
    2*(4:ℝ)*(4-1)*4^2 - 2*4^2*3^2 = 96 := by norm_num


/-- All CAT(0)-feasible two-class parameters in the regime B ≤ A admit
a root-mean-square representation by two weighted star metrics.
This is geometry only; it does not assume RMS closure of IsPrice. -/
theorem twoStar_rms_radii (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hle : B ≤ A) (hcat : A^2 ≤ 2*B^2) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s=B ∧ 2*(r^2+s^2)=A^2 := by
  have hdiff : 0 ≤ A^2-B^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hA hB)]
  let t := Real.sqrt (A^2-B^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t^2 = A^2-B^2 := Real.sq_sqrt hdiff
  have htB : t ≤ B := by
    by_contra h
    have hlt : B < t := lt_of_not_ge h
    have hp : 0 < (t-B)*(t+B) :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    nlinarith only [hp,htsq,hcat]
  refine ⟨(B+t)/2,(B-t)/2,by positivity,by linarith,by ring,?_⟩
  nlinarith only [htsq]

/-- Three scalar cases in the bound on the sum of eight squared pendant
lengths r_i, constrained by r_i+r_j≤d_ij. If x is the largest length,
the three aggregate upper bounds are 8x², 4x²+4(3−x)², and
x²+3(4−x)²+4(3−x)² respectively. -/
theorem pendant_bound_small (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 3/2) :
    8*x^2 ≤ 20 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3/2+x by linarith)]

theorem pendant_bound_middle (x : ℝ) (hlo : 3/2 ≤ x) (hhi : x ≤ 2) :
    4*x^2+4*(3-x)^2 ≤ 20 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ x-1 by linarith)]

theorem pendant_bound_large (x : ℝ) (hlo : 2 ≤ x) (hhi : x ≤ 3) :
    x^2+3*(4-x)^2+4*(3-x)^2 ≤ 20 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 4-x by linarith)]

/-- For the 4+4 missing-phase metric the parity character lies in the
kernel of the unsquared distance matrix. Removing a singleton mixture
therefore leaves the signed squared-distance sum
96 + 2*(signed radial sum)^2 - 4*(sum radial squares).
This theorem pays the final numeric step, not the finite-sum expansion. -/
theorem pendant_residual_positive (R T : ℝ) (hR : R ≤ 20) :
    0 < 96+2*T^2-4*R := by
  nlinarith [sq_nonneg T]

end Dashi.CSLibWeld.TwoClass


/-!
Johl Brown / DASHI, agent-assisted, 2026-12-06.
Exact wire-polynomial receiver for the two-star RMS question.
Strassen 1988, spectral extension; CSLib Frontier 39bf4f39:
SemiringSpectrum.Extension (OpenAI), Party.AdditiveSpectrum
(OpenAI, Aviv Bar Natan, Christian Reitwiessner), Party.Semiring,
Party.Duality (Anthropic, Christian Reitwiessner).
Zhou arXiv:2611.38525v1 Problem 8.2 and Theorem 1.8.
The premise is the actual all-polynomial restriction compatibility,
not an assumption that the target metric already is a price.
No new axiom; source not elaborated.
-/
namespace Dashi.CSLibWeld.WirePolynomial

open Cslib.PartyTensor
open scoped NNReal

variable (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

abbrev TensorClass := Antisymmetrization (PartyTensor K I) (· ≤ ·)

noncomputable def wireHom :
    MvPolynomial (I × I) ℕ →+* TensorClass K I :=
  MvPolynomial.eval₂Hom (Nat.castRingHom (TensorClass K I))
    (fun e => toAntisymmetrization (· ≤ ·) (wire K 2 e.1 e.2))

noncomputable def priceHom (z : I × I → ℝ≥0) :
    MvPolynomial (I × I) ℕ →+* ℝ≥0 :=
  MvPolynomial.eval₂Hom (Nat.castRingHom ℝ≥0) z

/-- The exact spectral extension on the real tensor restriction semiring.
The polynomial variables are actual binary wires, including the
relations caused by equivalent tensors and arbitrary block direct sums. -/
theorem exists_additive_of_wireComparisons (z : I × I → ℝ≥0)
    (h : ∀ p q, wireHom K I p ≤ wireHom K I q →
      priceHom I z p ≤ priceHom I z q) :
    ∃ F : AdditiveSpectralPoint K I, ∀ e : I × I,
      F (wire K 2 e.1 e.2) = z e := by
  obtain ⟨g,hg,he⟩ := Cslib.SemiringSpectrum.exists_extension
    (T := TensorClass K I) zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization)
    exists_antisymmetrization_le_natCast (wireHom K I) (priceHom I z) h
  refine ⟨⟨g,hg⟩,?_⟩
  intro e
  have hX := he (MvPolynomial.X e)
  simpa [wireHom, priceHom, AdditiveSpectralPoint.apply_eq] using hX

/-- Every restriction of wire-polynomial tensors is mandatory at a common
additive point. State it on an actual semiring homomorphism, not just
separate evaluations of generators. -/
theorem comparison_necessary (F : AdditiveSpectralPoint K I)
    (p q : MvPolynomial (I × I) ℕ) (h : wireHom K I p ≤ wireHom K I q) :
    F.toRingHom (wireHom K I p) ≤ F.toRingHom (wireHom K I q) :=
  F.monotone' h

/-- Two-class exponent table: eight sites, within-class cost four,
cross-class cost three. All diagonal wires cost one multiplicatively. -/
def twoClassDegree (u v : Bool × Fin 4) : ℕ :=
  if u = v then 0 else if u.1 = v.1 then 4 else 3

def twoClassValues (x : ℝ≥0) (e : (Bool × Fin 4) × (Bool × Fin 4)) : ℝ≥0 :=
  x ^ twoClassDegree e.1 e.2

/-- Exact univariate substitution on the actual 8-party tensor semiring. -/
theorem twoClass_of_wireComparisons (x : ℝ≥0)
    (h : ∀ p q, wireHom K (Bool × Fin 4) p ≤ wireHom K (Bool × Fin 4) q →
      priceHom (Bool × Fin 4) (twoClassValues x) p ≤
      priceHom (Bool × Fin 4) (twoClassValues x) q) :
    ∃ F : AdditiveSpectralPoint K (Bool × Fin 4), ∀ u v,
      F (wire K 2 u v) = x ^ twoClassDegree u v := by
  obtain ⟨F,hF⟩ := exists_additive_of_wireComparisons K (Bool × Fin 4)
    (twoClassValues x) h
  exact ⟨F,fun u v => hF (u,v)⟩

/-- A direct RMS on full log evaluations cannot preserve multiplicativity.
The logs of the product of opposite-class wires are (6,6); the sum
of the two individual RMS values is 8. -/
theorem rms_full_log_fails : Real.sqrt (((6:ℝ)^2+6^2)/2) ≠ 4+4 := by
  intro he
  have h := Real.sq_sqrt (show 0 ≤ (((6:ℝ)^2+6^2)/2) by positivity)
  rw [he] at h
  norm_num at h


/-- Actual 2-dimensional bracket identity (classical Grassmann–Plücker).
The bracket tensor is an invertible local recharting of a dimension-two
wire, even in characteristic two. This entry identity is the finite
cover receiver; the local-map tensor assembly remains separate. -/
theorem bracket_crossing {R : Type} [CommRing R]
    (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : R) :
    (a₀*b₁-a₁*b₀)*(c₀*d₁-c₁*d₀) =
      (a₀*c₁-a₁*c₀)*(b₀*d₁-b₁*d₀) -
      (a₀*d₁-a₁*d₀)*(b₀*c₁-b₁*c₀) := by ring

/-- No additional geometric obstruction from the dimension-two
matching Plücker scalar inequality on the normalized target interval.
For four distinct sites the largest possible matching cost is 8 and
the other two costs are at least 6. x²≤2 suffices. -/
theorem bracket_scalar_bound (x : ℝ) (hx : 0 ≤ x) (h : x^2 ≤ 2) :
    x^8 ≤ x^6+x^6 := by
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hx 6)
  calc x^8 = x^6*x^2 := by ring
       _ ≤ x^6*2 := hh
       _ = x^6+x^6 := by ring



/-- Identify Bool × Fin 4 with the binary cube, choosing the third
bit to realize the prescribed total parity. -/
def parityCode (u : Bool × Fin 4) : ℕ :=
  u.2.val + 4 * ((u.2.val % 2 + u.2.val / 2 + if u.1 then 1 else 0) % 2)

def cutBit (k : Fin 6) (u : Bool × Fin 4) : ℕ :=
  let a := k.val+1
  let b := parityCode u
  ((a%2)*(b%2) + ((a/2)%2)*((b/2)%2) + ((a/4)%2)*((b/4)%2)) % 2

def cutDegree (k : Fin 6) (u v : Bool × Fin 4) : ℕ :=
  if cutBit k u = cutBit k v then 0 else 1

/-- Six retained characters, excluding the full parity character.
Finite kernel-reducible candidate; not executed in this runner. -/
theorem twoClassDegree_sixCuts :
    ∀ u v : Bool × Fin 4,
      twoClassDegree u v = ∑ k : Fin 6, cutDegree k u v := by decide

theorem twoClassDegree_orderedSum :
    (∑ u : Bool × Fin 4, ∑ v : Bool × Fin 4, twoClassDegree u v) = 192 := by decide

/-- Any single-monomial comparison preserving the retained six cut ranks
preserves the sum of their logarithmic exponents. It does not provide
a common evaluation for polynomial direct sums. -/
theorem cutSum_monotone (a b : Fin 6 → ℕ) (h : ∀ i, a i ≤ b i) :
    (∑ i, a i) ≤ ∑ i, b i :=
  Finset.sum_le_sum fun i _ => h i

end Dashi.CSLibWeld.WirePolynomial

/-!
Native sorting receiver: K. E. Batcher, Sorting Networks and Their
Applications, DOI 10.1145/1468075.1468121; CSLib Frontier 39bf4f39,
Samuel Schlesinger (Sorting, Equality), Vincent Liew (SortingCheck).
Zhou arXiv:2611.38525v1 Lemma 7.19 and Theorem 7.21.
The original hard tagged family has a sorting upper bound; no novel
sorting network claimed. Hardwire the ordered address bits of the
claimed output rows to obtain the original Tag input arity.
-/
namespace Dashi.CSLibWeld.TagSort

open Cslib.Circuits Cslib.Circuits.Boolean BitonicSort

/-- Sort full (address,payload) records and compare against claimed
ordered records; the expected addresses are wired constants externally. -/
def taggedSortCheck (h : ℕ) :
    Circuit signature (arity h * (h+h) + arity h * (h+h)) 1 :=
  sortCheck (id : Fin (h+h) → Fin (h+h)) h

theorem taggedSortCheck_eval (h : ℕ) (x y : BitString (arity h * (h+h))) :
    (taggedSortCheck h).eval interpretation (Fin.append x y) 0 = true ↔
      (bitonicSortCircuit (id : Fin (h+h) → Fin (h+h)) h true).eval
        interpretation x = y :=
  eval_sortCheck _ _ _ _

theorem taggedSortCheck_exact_size (h : ℕ) :
    4 * (taggedSortCheck h).size =
      h*(h+1)*2^h*(if h+h=0 then 0 else 24*h+2) +
      4*(6*(arity h*(h+h))+1) := by
  have hs := four_mul_size_bitonicSortCircuit
    (id : Fin (h+h) → Fin (h+h)) h true
  rw [taggedSortCheck,size_sortCheck]
  have hk : (if h+h=0 then 0 else 6*(h+h)+6*(h+h)+2) =
      (if h+h=0 then 0 else 24*h+2) := by
    split_ifs <;> omega
  rw [hk] at hs
  rw [Nat.mul_add, hs]
  ring

end Dashi.CSLibWeld.TagSort


/-!
Johl Brown / DASHI, agent-assisted, 2026-12-06.
Eight-party matching cover from classical Grassmann–Plücker, using
the actual CSLib PartyTensor.CoveredBy.withEntry, Spectrum.le_sum_entry
at 39bf4f39 (Anthropic, Christian Reitwiessner and upstream contributors).
Zhou arXiv:2611.38525v1 Lemma 2.28 supplies graph subrank, not this
specific signed matching cover. Native candidate, not kernel accepted.
-/
namespace Dashi.CSLibWeld.EightMatching
open Cslib.PartyTensor

def bracket {K : Type} [CommRing K] (a b : Bool) : K :=
  (if a then 0 else 1) * (if b then 1 else 0) -
    (if a then 1 else 0) * (if b then 0 else 1)

theorem bracket_relation {K : Type} [CommRing K] (a b c d : Bool) :
    (bracket a b : K) * bracket c d =
      bracket a c * bracket b d - bracket a d * bracket b c := by
  unfold bracket
  ring

def targetEntry {K : Type} [CommRing K] (z : Fin 8 → Bool) : K :=
  bracket (z 0) (z 1) * bracket (z 4) (z 5) *
    (bracket (z 2) (z 3) * bracket (z 6) (z 7))

def crossA {K : Type} [CommRing K] (z : Fin 8 → Bool) : K :=
  bracket (z 0) (z 4) * bracket (z 1) (z 5)

def crossB {K : Type} [CommRing K] (z : Fin 8 → Bool) : K :=
  bracket (z 0) (z 5) * bracket (z 1) (z 4)

def crossC {K : Type} [CommRing K] (z : Fin 8 → Bool) : K :=
  bracket (z 2) (z 6) * bracket (z 3) (z 7)

def crossD {K : Type} [CommRing K] (z : Fin 8 → Bool) : K :=
  bracket (z 2) (z 7) * bracket (z 3) (z 6)

def signedEntries {K : Type} [CommRing K] (j : Fin 4) (z : Fin 8 → Bool) : K :=
  ![crossA z * crossC z, -(crossA z * crossD z),
    -(crossB z * crossC z), crossB z * crossD z] j

theorem eightEntry_expansion {K : Type} [CommRing K] (z : Fin 8 → Bool) :
    (targetEntry z : K) = ∑ j : Fin 4, signedEntries j z := by
  unfold targetEntry
  rw [bracket_relation (z 0) (z 1) (z 4) (z 5),
      bracket_relation (z 2) (z 3) (z 6) (z 7)]
  simp [Fin.sum_univ_succ, signedEntries, crossA, crossB, crossC, crossD]
  <;> ring

def targetTensor (K : Type) [CommRing K] : PartyTensor K (Fin 8) where
  Index := fun _ => Bool
  entry := targetEntry

def signedTensor (K : Type) [CommRing K] (j : Fin 4) : PartyTensor K (Fin 8) :=
  (targetTensor K).withEntry (signedEntries j)

/-- An actual four-member cover on eight parties, not a scalar conjecture.
Each signed array is the product of four cross-class alternating
brackets; bracket-to-wire coordinate equivalence is a separate weld. -/
theorem eightMatchingCover (K : Type) [CommRing K] :
    (targetTensor K).CoveredBy (signedTensor K) := by
  exact CoveredBy.withEntry (targetTensor K) signedEntries eightEntry_expansion

theorem eightMatchingPrice {K : Type} [Field K] (P : UpperFunctional K (Fin 8)) :
    P (targetTensor K) ≤ ∑ j : Fin 4, P (signedTensor K j) :=
  P.le_sum _ _ (eightMatchingCover K)

/-- The finite scalar consequence of the graph-subrank donor:
K4,4 has sixteen cross wires and minimum cut four. -/
theorem k44_scale_bound (l : ℝ) (h : 4 ≤ 48*l) : 1/12 ≤ l := by
  linarith

def k44Cut (s : Fin 8 → Bool) : ℕ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    if s ⟨i.val, by omega⟩ = s ⟨j.val+4, by omega⟩ then 0 else 1

/-- Literal finite minimum-cut lower bound, independent of spectral subrank. -/
theorem k44Cut_min :
    ∀ s : Fin 8 → Bool, (∃ i, s i = true) → (∃ i, s i = false) →
      4 ≤ k44Cut s := by decide

theorem k44Cut_singleton : k44Cut (fun i => i == 0) = 4 := by decide

/-- The new eight-party cover is insufficient to rule out the
normalized ray: x^16 ≤ 4*x^12 for x≥0 with x^2≤2. -/
theorem eightMatching_scalar_bound (x : ℝ) (hx : 0 ≤ x) (h : x^2 ≤ 2) :
    x^16 ≤ 4*x^12 := by
  have h4 : x^4 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2+x^2 by positivity)]
  calc
    x^16 = x^12*x^4 := by ring
    _ ≤ x^12*4 := mul_le_mul_of_nonneg_left h4 (pow_nonneg hx 12)
    _ = 4*x^12 := by ring

end Dashi.CSLibWeld.EightMatching


/-!
Johl Brown / DASHI, agent-assisted, 2026-12-06.
Exact weighted monitor receiver: Hongmin Li, One-Tape Threshold Transfer
and Restricted Branching-Program Lower Bounds for Exponential-Threshold
MCSP, rstation.ai/problems/p_vs_np/papers/2, v4 Nov 25 2026,
Theorem 3.1 / Corollary 3.3. AI-assisted preprint, not independently
reviewed here. CHMY, DOI 10.4230/LIPIcs.STACS.2021.23, Lemma 20 and
Theorem 21, are original local-PRG and machine-decomposition owners.
This receiver extends finite error accounting to non-disjoint and
signed weighted monitors; it does not prove a new PRG or all-machine LB.
-/
namespace Dashi.CSLibWeld.MonitorBudget

open scoped BigOperators

/-- If an acceptance cover has expected mass at least one on easy
generator outputs and at most eta under uniform input, the common
monitor error times total nonnegative weight pays the gap.
The cover need not be disjoint. -/
theorem weightedMonitorGap {I : Type} [Fintype I]
    (w g u : I → ℝ) (eta delta : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hclose : ∀ i, g i - u i ≤ delta)
    (hG : 1 ≤ ∑ i, w i * g i)
    (hU : (∑ i, w i * u i) ≤ eta) :
    1 - eta ≤ delta * ∑ i, w i := by
  have hsum : (∑ i, w i * (g i - u i)) ≤ ∑ i, w i * delta :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hclose i) (hw i)
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ delta] at hsum
  linarith

/-- Exact signed decompositions (e.g. inclusion-exclusion) must pay
the absolute coefficient mass, not the number of distinct predicates.
This is a necessary arithmetic receiver for uniform fooling. -/
theorem signedMonitorGap {I : Type} [Fintype I]
    (w g u : I → ℝ) (eta delta : ℝ)
    (hclose : ∀ i, |g i - u i| ≤ delta)
    (hG : 1 ≤ ∑ i, w i * g i)
    (hU : (∑ i, w i * u i) ≤ eta) :
    1 - eta ≤ delta * ∑ i, |w i| := by
  have hterm (i : I) : w i * (g i-u i) ≤ |w i|*delta := by
    calc
      w i * (g i-u i) ≤ |w i * (g i-u i)| := le_abs_self _
      _ = |w i| * |g i-u i| := abs_mul _ _
      _ ≤ |w i|*delta := mul_le_mul_of_nonneg_left (hclose i) (abs_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ delta] at hsum
  linarith

/-- Exponent extraction from Li's additive bound for a literal
one-tape materializer: if output length exponent k is at most the
time exponent b, target mu≤1/2, and high threshold muH>1/2,
then b≥2*muH. The source bound is explicitly a premise. -/
theorem materializerExponent (b k muL muH : ℝ)
    (hk : k ≤ b) (hb : 0 ≤ b) (hk0 : 0 ≤ k)
    (hL : 0 ≤ muL) (hL' : muL ≤ 1/2) (hH : 1/2 < muH)
    (h : muH ≤ max ((max 1 b)/2) (k*muL)) :
    2*muH ≤ b := by
  have hkm : k*muL ≤ b/2 := by
    calc
      k*muL ≤ k*(1/2) := mul_le_mul_of_nonneg_left hL' hk0
      _ ≤ b/2 := by linarith
  rcases le_max_iff.mp h with hfirst | hsecond
  · by_cases hb1 : b ≤ 1
    · rw [max_eq_left hb1] at hfirst
      linarith
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hb1))] at hfirst
      linarith
  · linarith

/-- Exact reset traversal cost for a valid completed contiguous frame:
p is the offset of the terminal head from B, r the offset of the
first blank from B, L the raw source length. No archive prefix term. -/
theorem recurrentResetBound (p r L : ℕ) (hp : p ≤ r) :
    p + 2*r + L + 4 ≤ 3*r + L + 4 := by omega

end Dashi.CSLibWeld.MonitorBudget
