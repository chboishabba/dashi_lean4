import Integration.EisensteinJZeroCMEndomorphismExact

/-!
Actual point-group ramification, using the original Mathlib affine point owner.
Classical CM and 3-isogeny mathematics retain attribution; DASHI owns the
source-specific composition. This file does not assert geometric surjectivity,
degree, or cardinality from a rational point group.
-/

namespace Integration.EisensteinGeometricRamifiedTorsionExact

section Group

variable {G : Type*} [AddCommGroup G]

def ramifiedDifference (phi : G →+ G) : G →+ G where
  toFun p := p - phi p
  map_zero' := by simp
  map_add' p q := by rw [map_add]; abel

@[simp] theorem ramifiedDifference_apply (phi : G →+ G) (p : G) :
    ramifiedDifference phi p = p - phi p := rfl

theorem ramifiedSquare (phi : G →+ G)
    (h : ∀ p, phi (phi p) + phi p + p = 0) (p : G) :
    ramifiedDifference phi (ramifiedDifference phi p) =
      -(phi p + phi p + phi p) := by
  have h2 : phi (phi p) = -phi p - p := by
    calc
      phi (phi p) = (phi (phi p) + phi p + p) - phi p - p := by abel
      _ = -phi p - p := by rw [h p, zero_sub]
  simp only [ramifiedDifference_apply, map_sub, h2]
  abel

theorem ramifiedKernelIff (phi : G →+ G) (p : G) :
    ramifiedDifference phi p = 0 ↔ phi p = p := by
  rw [ramifiedDifference_apply, sub_eq_zero, eq_comm]

/-- A chosen lift of a target gives an exact bijection between the kernel
and its fibre. No surjectivity assumption is hidden in the construction. -/
def fibreEquiv (f : G →+ G) (q : G) (p : G) (hp : f p = q) :
    {k : G // f k = 0} ≃ {x : G // f x = q} where
  toFun k := ⟨p + k.val, by rw [map_add, hp, k.property, add_zero]⟩
  invFun x := ⟨x.val - p, by rw [map_sub, x.property, hp, sub_self]⟩
  left_inv k := by
    apply Subtype.ext
    dsimp
    abel
  right_inv x := by
    apply Subtype.ext
    dsimp
    abel

end Group

section Curve

open WeierstrassCurve

variable {K : Type*} [Field K] [DecidableEq K]
variable (W : WeierstrassCurve.Affine K) (omega : K)
variable (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (ha4 : W.a₄ = 0)
variable (h3 : omega ^ 3 = 1) (h1 : omega ≠ 1)

noncomputable def actualLambda : W.Point →+ W.Point :=
  ramifiedDifference (Integration.jZeroRotationEndomorphism W omega ha1 ha2 ha3 ha4 h3 h1)

theorem actualLambdaSquare (p : W.Point) :
    actualLambda W omega ha1 ha2 ha3 ha4 h3 h1
      (actualLambda W omega ha1 ha2 ha3 ha4 h3 h1 p) =
    -(Integration.jZeroRotationEndomorphism W omega ha1 ha2 ha3 ha4 h3 h1 p +
      Integration.jZeroRotationEndomorphism W omega ha1 ha2 ha3 ha4 h3 h1 p +
      Integration.jZeroRotationEndomorphism W omega ha1 ha2 ha3 ha4 h3 h1 p) :=
  ramifiedSquare _ (Integration.jZeroRotationEndomorphism_quadraticRelation
    W omega ha1 ha2 ha3 ha4 h3 h1) p

theorem actualLambdaKernelIff (p : W.Point) :
    actualLambda W omega ha1 ha2 ha3 ha4 h3 h1 p = 0 ↔
      Integration.jZeroRotationEndomorphism W omega ha1 ha2 ha3 ha4 h3 h1 p = p :=
  ramifiedKernelIff _ p

end Curve

section Polynomial

variable {K : Type*} [CommRing K]

theorem clearedCurveIdentity (x : K) :
    (x^3+1)*(x^3-8)^2 = (x^3+4)^3-27*x^6 := by ring

theorem lambdaSquareScalar (w : K) (h : w^2+w+1=0) :
    (1-w)^2 = -3*w := by linear_combination h

theorem lambdaSixScalar (w : K) (h : w^3=1) (hq : w^2+w+1=0) :
    (1-w)^6 = -27 := by
  calc
    (1-w)^6 = ((1-w)^2)^3 := by ring
    _ = (-3*w)^3 := by rw [lambdaSquareScalar w hq]
    _ = -27 * w^3 := by ring
    _ = -27 := by rw [h, mul_one]

end Polynomial

end Integration.EisensteinGeometricRamifiedTorsionExact
