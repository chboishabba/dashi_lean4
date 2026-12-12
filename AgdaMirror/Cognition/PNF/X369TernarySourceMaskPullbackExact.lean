import Mathlib

/-!
Exact mirror of the source-specific DASHI Agda
X369TernarySourceMaskPullbackExact. Original Leech-LILA: Anatolii
Kornienko. Source coherent c2_c3_residual, not the mixed or raw arms.
No numerical or kernel acceptance is inferred from source text.
-/
namespace AgdaMirror.X369TernarySourceMaskPullbackExact

def support (x : ℤ) : ℤ := if x = 0 then 0 else 1
def positive (x : ℤ) : ℤ := if x = 1 then 1 else 0

def Trit (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

theorem supportSquare (x : ℤ) (hx : Trit x) : support x = x*x := by
  rcases hx with hx | hx | hx <;> norm_num [support, hx]

theorem signedFromMasks (x : ℤ) (hx : Trit x) :
    2*positive x-support x = x := by
  rcases hx with hx | hx | hx <;> norm_num [positive, support, hx]

theorem signedLane (x y : ℤ) (hx : Trit x) (hy : Trit y) :
    support x * support y -
      2*((positive x + positive y - 2*positive x*positive y) *
        (support x * support y)) = x*y := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    norm_num [support, positive, hx, hy]

theorem evenLane (x y : ℤ) (hx : Trit x) (hy : Trit y) :
    2*(support x*positive y)-support x*support y = support x*y := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    norm_num [support, positive, hx, hy]

-- The exact three-channel contraction from rotate3(x) in source.
theorem sourcePullback {R : Type*} [CommRing R]
    (a b c A B C u v w : R) :
    u*(b*A+c*B+a*C) + v*(b*B+c*C+a*A) + w*(b*C+c*A+a*B) =
    (u*b+v*a+w*c)*A + (u*c+v*b+w*a)*B + (u*a+v*c+w*b)*C := by ring

theorem commonScoreCancels {R : Type*} [CommRing R] (g x y : R) :
    (g+x)-(g+y) = x-y := by ring

-- Exact reduction across the finite word's admitted lanes.
theorem signedWord {ι : Type*} (sites : Finset ι) (x y : ι → ℤ)
    (hx : ∀ i ∈ sites, Trit (x i)) (hy : ∀ i ∈ sites, Trit (y i)) :
    (∑ i ∈ sites, (support (x i)*support (y i) -
      2*((positive (x i)+positive (y i)-2*positive (x i)*positive (y i)) *
        (support (x i)*support (y i))))) = ∑ i ∈ sites, x i*y i := by
  apply Finset.sum_congr rfl
  intro i hi
  exact signedLane (x i) (y i) (hx i hi) (hy i hi)

end AgdaMirror.X369TernarySourceMaskPullbackExact
