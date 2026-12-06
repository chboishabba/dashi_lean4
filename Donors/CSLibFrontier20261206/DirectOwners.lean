/-
Johl Brown / DASHI: source-aligned formalization candidate, agent-assisted.
Classical Fliess realization theorem; see Fijalkow, Lagarde and Ohlmann,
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
  rw [List.append_assoc]
  rfl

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

end Dashi.CSLibWeld.Price
