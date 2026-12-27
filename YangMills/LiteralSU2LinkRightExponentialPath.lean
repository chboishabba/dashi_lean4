import Mathlib
import YangMills.LiteralSU2FourDimensionalLattice
import YangMills.LiteralSU2WilsonFirstVariation
import YangMills.LiteralSU2BoundaryGaugeProjectionCut
import YangMills.LiteralSU2MarkedWilsonResponse

/-!
# Literal SU(2) link right-exponential path: first coordinate

Source calibration: B. C. Hall, *Lie Groups, Lie Algebras, and
Representations*, 2nd ed., Springer (2015), DOI: 10.1007/978-3-319-13467-3;
K. G. Wilson, *Confinement of Quarks*, Phys. Rev. D 10 (1974),
2445--2459, DOI: 10.1103/PhysRevD.10.2445.

DASHI contribution: this file proves a concrete same-carrier path fact for
the repository's actual unit-quaternion SU(2) link carrier.  It is not the
transfer derivative, an integration/interchange theorem, or a P.408 promotion.
The generator is the first pure-imaginary quaternion coordinate; the other
coordinates and the inverse-link path remain separate obligations.
-/

namespace RequestProject.YangMills

open MeasureTheory
open scoped Topology

noncomputable def su2PureBPath (x t : ℝ) : SU2PlaquetteHolonomy :=
  ⟨Real.cos (t * x), Real.sin (t * x), 0, 0, by
    nlinarith [Real.sin_sq_add_cos_sq (t * x)]⟩

noncomputable def su2RightBPath (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    SU2PlaquetteHolonomy :=
  U * su2PureBPath x t

@[simp] theorem su2RightBPath_a (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    (su2RightBPath U x t).a =
      U.a * Real.cos (t * x) - U.b * Real.sin (t * x) := by
  change U.a * Real.cos (t * x) - U.b * Real.sin (t * x) - U.c * 0 - U.d * 0 = _
  ring

@[simp] theorem su2RightBPath_b (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    (su2RightBPath U x t).b =
      U.a * Real.sin (t * x) + U.b * Real.cos (t * x) := by
  change U.a * Real.sin (t * x) + U.b * Real.cos (t * x) + U.c * 0 - U.d * 0 = _
  ring

@[simp] theorem su2RightBPath_c (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    (su2RightBPath U x t).c =
      U.c * Real.cos (t * x) + U.d * Real.sin (t * x) := by
  change U.a * 0 - U.b * 0 + U.c * Real.cos (t * x) + U.d * Real.sin (t * x) = _
  ring

@[simp] theorem su2RightBPath_d (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    (su2RightBPath U x t).d =
      -U.c * Real.sin (t * x) + U.d * Real.cos (t * x) := by
  change U.a * 0 + U.b * 0 - U.c * Real.sin (t * x) + U.d * Real.cos (t * x) = _
  ring

theorem su2PureBPath_zero (x : ℝ) :
    su2PureBPath x 0 = (1 : SU2PlaquetteHolonomy) := by
  have ha : (1 : SU2PlaquetteHolonomy).a = 1 := rfl
  have hb : (1 : SU2PlaquetteHolonomy).b = 0 := rfl
  have hc : (1 : SU2PlaquetteHolonomy).c = 0 := rfl
  have hd : (1 : SU2PlaquetteHolonomy).d = 0 := rfl
  apply su2_holonomy_ext <;> simp [su2PureBPath, ha, hb, hc, hd]

theorem su2RightBPath_zero (U : SU2PlaquetteHolonomy) (x : ℝ) :
    su2RightBPath U x 0 = U := by
  simp [su2RightBPath, su2PureBPath_zero]

theorem su2RightBPath_add (U : SU2PlaquetteHolonomy) (x t s : ℝ) :
    su2RightBPath U x (t + s) =
      su2RightBPath (su2RightBPath U x t) x s := by
  apply su2_holonomy_ext <;>
    simp [su2RightBPath_a, su2RightBPath_b, su2RightBPath_c,
      su2RightBPath_d, Real.cos_add, Real.sin_add] <;> ring

theorem literalSU2LinkRightBPathDerivativeAtZero
    (U : SU2PlaquetteHolonomy) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (su2RightBPath U x t).a) (-U.b * x) 0 ∧
    HasDerivAt (fun t : ℝ => (su2RightBPath U x t).b) (U.a * x) 0 ∧
    HasDerivAt (fun t : ℝ => (su2RightBPath U x t).c) (U.d * x) 0 ∧
    HasDerivAt (fun t : ℝ => (su2RightBPath U x t).d) (-U.c * x) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => t * x) x 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).mul_const x
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * x)) 0 0 := by
    convert (Real.hasDerivAt_cos (0 * x)).comp 0 hlin using 1 <;> simp
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * x)) x 0 := by
    convert (Real.hasDerivAt_sin (0 * x)).comp 0 hlin using 1 <;> simp
  have ha : HasDerivAt
      (fun t : ℝ => U.a * Real.cos (t * x) - U.b * Real.sin (t * x))
      (-U.b * x) 0 := by
    convert (hcos.const_mul U.a).sub (hsin.const_mul U.b) using 1 <;> ring
  have hb : HasDerivAt
      (fun t : ℝ => U.a * Real.sin (t * x) + U.b * Real.cos (t * x))
      (U.a * x) 0 := by
    convert (hsin.const_mul U.a).add (hcos.const_mul U.b) using 1 <;> ring
  have hc : HasDerivAt
      (fun t : ℝ => U.c * Real.cos (t * x) + U.d * Real.sin (t * x))
      (U.d * x) 0 := by
    convert (hcos.const_mul U.c).add (hsin.const_mul U.d) using 1 <;> ring
  have hd : HasDerivAt
      (fun t : ℝ => -U.c * Real.sin (t * x) + U.d * Real.cos (t * x))
      (-U.c * x) 0 := by
    convert (hsin.const_mul (-U.c)).add (hcos.const_mul U.d) using 1 <;> ring
  exact ⟨by
      simpa only [su2RightBPath_a] using ha,
    by
      simpa only [su2RightBPath_b] using hb,
    by
      simpa only [su2RightBPath_c] using hc,
    by
      simpa only [su2RightBPath_d] using hd⟩

theorem literalSU2LinkRightBPathDerivativeAt
    (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    HasDerivAt (fun s : ℝ => (su2RightBPath U x s).a)
        (-U.a * Real.sin (t * x) * x - U.b * Real.cos (t * x) * x) t ∧
    HasDerivAt (fun s : ℝ => (su2RightBPath U x s).b)
        (U.a * Real.cos (t * x) * x - U.b * Real.sin (t * x) * x) t ∧
    HasDerivAt (fun s : ℝ => (su2RightBPath U x s).c)
        (-U.c * Real.sin (t * x) * x + U.d * Real.cos (t * x) * x) t ∧
    HasDerivAt (fun s : ℝ => (su2RightBPath U x s).d)
        (-U.c * Real.cos (t * x) * x - U.d * Real.sin (t * x) * x) t := by
  have hlin : HasDerivAt (fun s : ℝ => s * x) x t := by
    simpa using (hasDerivAt_id (x := t)).mul_const x
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (s * x))
      (-Real.sin (t * x) * x) t := by
    convert (Real.hasDerivAt_cos (t * x)).comp t hlin using 1 <;> simp
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * x))
      (Real.cos (t * x) * x) t := by
    convert (Real.hasDerivAt_sin (t * x)).comp t hlin using 1 <;> simp
  have ha : HasDerivAt
      (fun s => U.a * Real.cos (s * x) - U.b * Real.sin (s * x))
      (-U.a * Real.sin (t * x) * x - U.b * Real.cos (t * x) * x) t := by
    convert (hcos.const_mul U.a).sub (hsin.const_mul U.b) using 1 <;> ring
  have hb : HasDerivAt
      (fun s => U.a * Real.sin (s * x) + U.b * Real.cos (s * x))
      (U.a * Real.cos (t * x) * x - U.b * Real.sin (t * x) * x) t := by
    convert (hsin.const_mul U.a).add (hcos.const_mul U.b) using 1 <;> ring
  have hc : HasDerivAt
      (fun s => U.c * Real.cos (s * x) + U.d * Real.sin (s * x))
      (-U.c * Real.sin (t * x) * x + U.d * Real.cos (t * x) * x) t := by
    convert (hcos.const_mul U.c).add (hsin.const_mul U.d) using 1 <;> ring
  have hd : HasDerivAt
      (fun s => -U.c * Real.sin (s * x) + U.d * Real.cos (s * x))
      (-U.c * Real.cos (t * x) * x - U.d * Real.sin (t * x) * x) t := by
    convert (hsin.const_mul (-U.c)).add (hcos.const_mul U.d) using 1 <;> ring
  exact ⟨by simpa only [su2RightBPath_a] using ha,
    by simpa only [su2RightBPath_b] using hb,
    by simpa only [su2RightBPath_c] using hc,
    by simpa only [su2RightBPath_d] using hd⟩

/-- The tangent carried by the right-exponential path, in the jet carrier. -/
def su2RightBPathTangent (U : SU2PlaquetteHolonomy) (x : ℝ) : SU2Tangent :=
  { a := -U.b * x
    b := U.a * x
    c := U.d * x
    d := -U.c * x }

def su2ZeroTangent : SU2Tangent :=
  { a := 0, b := 0, c := 0, d := 0 }

def su2PureBPathTangent (x : ℝ) : SU2Tangent :=
  { a := 0, b := x, c := 0, d := 0 }

@[ext] theorem su2Tangent_ext (u v : SU2Tangent)
    (ha : u.a = v.a) (hb : u.b = v.b)
    (hc : u.c = v.c) (hd : u.d = v.d) : u = v := by
  cases u
  cases v
  simp_all

theorem su2RightBPathTangent_eq_jetMul
    (U : SU2PlaquetteHolonomy) (x : ℝ) :
    su2TangentMul U (1 : SU2PlaquetteHolonomy)
      su2ZeroTangent (su2PureBPathTangent x) =
      su2RightBPathTangent U x := by
  have ha : (1 : SU2PlaquetteHolonomy).a = 1 := rfl
  have hb : (1 : SU2PlaquetteHolonomy).b = 0 := rfl
  have hc : (1 : SU2PlaquetteHolonomy).c = 0 := rfl
  have hd : (1 : SU2PlaquetteHolonomy).d = 0 := rfl
  apply su2Tangent_ext <;>
    simp [su2TangentMul, su2ZeroTangent, su2PureBPathTangent,
      su2RightBPathTangent, ha, hb, hc, hd] <;> ring

theorem su2RightBPathTangentOnUnitSphere
    (U : SU2PlaquetteHolonomy) (x : ℝ) :
    U.a * (su2RightBPathTangent U x).a +
        U.b * (su2RightBPathTangent U x).b +
        U.c * (su2RightBPathTangent U x).c +
        U.d * (su2RightBPathTangent U x).d = 0 := by
  simp [su2RightBPathTangent]
  ring

theorem literalSU2LinkRightBPathDerivativeIsJetTangent
    (U : SU2PlaquetteHolonomy) (x : ℝ) :
    (HasDerivAt (fun t : ℝ => (su2RightBPath U x t).a)
        (su2RightBPathTangent U x).a 0 ∧
     HasDerivAt (fun t : ℝ => (su2RightBPath U x t).b)
        (su2RightBPathTangent U x).b 0 ∧
     HasDerivAt (fun t : ℝ => (su2RightBPath U x t).c)
        (su2RightBPathTangent U x).c 0 ∧
     HasDerivAt (fun t : ℝ => (su2RightBPath U x t).d)
        (su2RightBPathTangent U x).d 0) := by
  simpa [su2RightBPathTangent] using
    literalSU2LinkRightBPathDerivativeAtZero U x

noncomputable def su2InverseBPath (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    SU2PlaquetteHolonomy :=
  su2PureBPath (-x) t * U⁻¹

@[simp] theorem su2InverseBPath_a (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    (su2InverseBPath U x t).a =
      Real.cos (t * (-x)) * U.a - Real.sin (t * (-x)) * (-U.b) := by
  change Real.cos (t * (-x)) * U.a - Real.sin (t * (-x)) * (-U.b) -
      0 * (-U.c) - 0 * (-U.d) = _
  ring

@[simp] theorem su2InverseBPath_b (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    (su2InverseBPath U x t).b =
      Real.cos (t * (-x)) * (-U.b) + Real.sin (t * (-x)) * U.a := by
  change Real.cos (t * (-x)) * (-U.b) + Real.sin (t * (-x)) * U.a +
      0 * (-U.d) - 0 * (-U.c) = _
  ring

@[simp] theorem su2InverseBPath_c (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    (su2InverseBPath U x t).c =
      Real.cos (t * (-x)) * (-U.c) - Real.sin (t * (-x)) * (-U.d) := by
  change Real.cos (t * (-x)) * (-U.c) - Real.sin (t * (-x)) * (-U.d) +
      0 * U.a + 0 * (-U.b) = _
  ring

@[simp] theorem su2InverseBPath_d (U : SU2PlaquetteHolonomy) (x t : ℝ) :
    (su2InverseBPath U x t).d =
      Real.cos (t * (-x)) * (-U.d) + Real.sin (t * (-x)) * (-U.c) := by
  change Real.cos (t * (-x)) * (-U.d) + Real.sin (t * (-x)) * (-U.c) +
      - (0 * (-U.b)) + 0 * U.a = _
  ring

theorem su2InverseBPath_zero (U : SU2PlaquetteHolonomy) (x : ℝ) :
    su2InverseBPath U x 0 = U⁻¹ := by
  simp [su2InverseBPath, su2PureBPath_zero]

theorem literalSU2LinkInverseBPathDerivativeAtZero
    (U : SU2PlaquetteHolonomy) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (su2InverseBPath U x t).a) (-U.b * x) 0 ∧
    HasDerivAt (fun t : ℝ => (su2InverseBPath U x t).b) (-U.a * x) 0 ∧
    HasDerivAt (fun t : ℝ => (su2InverseBPath U x t).c) (-U.d * x) 0 ∧
    HasDerivAt (fun t : ℝ => (su2InverseBPath U x t).d) (U.c * x) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => t * (-x)) (-x) 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).mul_const (-x)
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * (-x))) 0 0 := by
    convert (Real.hasDerivAt_cos (0 * (-x))).comp 0 hlin using 1 <;> simp
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * (-x))) (-x) 0 := by
    convert (Real.hasDerivAt_sin (0 * (-x))).comp 0 hlin using 1 <;> simp
  have harg : ∀ y : ℝ, -(y * x) = -(x * y) := by
    intro y
    ring
  have ha : HasDerivAt
      (fun t : ℝ => Real.cos (t * (-x)) * U.a
        - Real.sin (t * (-x)) * (-U.b))
      (-U.b * x) 0 := by
    convert (hcos.const_mul U.a).sub (hsin.const_mul (-U.b)) using 1 <;> try ring
    funext y
    rw [harg y]
    simp only [Pi.sub_apply]
    ring
  have hb : HasDerivAt
      (fun t : ℝ => Real.cos (t * (-x)) * (-U.b)
        + Real.sin (t * (-x)) * U.a)
      (-U.a * x) 0 := by
    convert (hcos.const_mul (-U.b)).add (hsin.const_mul U.a) using 1 <;> try ring
    funext y
    rw [harg y]
    simp only [Pi.add_apply]
    ring
  have hc : HasDerivAt
      (fun t : ℝ => Real.cos (t * (-x)) * (-U.c)
        - Real.sin (t * (-x)) * (-U.d))
      (-U.d * x) 0 := by
    convert (hcos.const_mul (-U.c)).sub (hsin.const_mul (-U.d)) using 1 <;> try ring
    funext y
    rw [harg y]
    simp only [Pi.sub_apply]
    ring
  have hd : HasDerivAt
      (fun t : ℝ => Real.cos (t * (-x)) * (-U.d)
        + Real.sin (t * (-x)) * (-U.c))
      (U.c * x) 0 := by
    convert (hcos.const_mul (-U.d)).add (hsin.const_mul (-U.c)) using 1 <;> try ring
    funext y
    rw [harg y]
    simp only [Pi.add_apply]
    ring
  exact ⟨by
      simp only [su2InverseBPath_a]
      convert ha using 1 <;> try ring,
    by
      simp only [su2InverseBPath_b]
      convert hb using 1 <;> try ring,
    by
      simp only [su2InverseBPath_c]
      convert hc using 1 <;> try ring,
    by
      simp only [su2InverseBPath_d]
      convert hd using 1 <;> try ring⟩

/-- The inverse-link path tangent, in the same jet carrier. -/
def su2InverseBPathTangent (U : SU2PlaquetteHolonomy) (x : ℝ) : SU2Tangent :=
  { a := -U.b * x
    b := -U.a * x
    c := -U.d * x
    d := U.c * x }

theorem su2InverseBPathTangent_eq_jetMul
    (U : SU2PlaquetteHolonomy) (x : ℝ) :
    su2TangentMul (1 : SU2PlaquetteHolonomy) U⁻¹
      (su2PureBPathTangent (-x)) su2ZeroTangent =
      su2InverseBPathTangent U x := by
  have ha : (1 : SU2PlaquetteHolonomy).a = 1 := rfl
  have hb : (1 : SU2PlaquetteHolonomy).b = 0 := rfl
  have hc : (1 : SU2PlaquetteHolonomy).c = 0 := rfl
  have hd : (1 : SU2PlaquetteHolonomy).d = 0 := rfl
  have hia : (U⁻¹).a = U.a := rfl
  have hib : (U⁻¹).b = -U.b := rfl
  have hic : (U⁻¹).c = -U.c := rfl
  have hid : (U⁻¹).d = -U.d := rfl
  apply su2Tangent_ext <;>
    simp [su2TangentMul, su2ZeroTangent, su2PureBPathTangent,
      su2InverseBPathTangent, ha, hb, hc, hd, hia, hib, hic, hid] <;> ring

theorem su2InverseBPathTangentOnUnitSphere
    (U : SU2PlaquetteHolonomy) (x : ℝ) :
    (U⁻¹).a * (su2InverseBPathTangent U x).a +
        (U⁻¹).b * (su2InverseBPathTangent U x).b +
        (U⁻¹).c * (su2InverseBPathTangent U x).c +
        (U⁻¹).d * (su2InverseBPathTangent U x).d = 0 := by
  have ha : (U⁻¹).a = U.a := rfl
  have hb : (U⁻¹).b = -U.b := rfl
  have hc : (U⁻¹).c = -U.c := rfl
  have hd : (U⁻¹).d = -U.d := rfl
  simp [su2InverseBPathTangent, ha, hb, hc, hd]
  ring

theorem literalSU2LinkInverseBPathDerivativeIsJetTangent
    (U : SU2PlaquetteHolonomy) (x : ℝ) :
    (HasDerivAt (fun t : ℝ => (su2InverseBPath U x t).a)
        (su2InverseBPathTangent U x).a 0 ∧
     HasDerivAt (fun t : ℝ => (su2InverseBPath U x t).b)
        (su2InverseBPathTangent U x).b 0 ∧
     HasDerivAt (fun t : ℝ => (su2InverseBPath U x t).c)
        (su2InverseBPathTangent U x).c 0 ∧
     HasDerivAt (fun t : ℝ => (su2InverseBPath U x t).d)
        (su2InverseBPathTangent U x).d 0) := by
  simpa [su2InverseBPathTangent] using
    literalSU2LinkInverseBPathDerivativeAtZero U x

/- The coordinatewise product rule in the same tangent carrier used by
   `jetMul`. -/
theorem hasDerivAt_su2Mul_coords
    (f g : ℝ → SU2PlaquetteHolonomy)
    (dx dy : SU2Tangent)
    (hfa : HasDerivAt (fun t => (f t).a) dx.a 0)
    (hfb : HasDerivAt (fun t => (f t).b) dx.b 0)
    (hfc : HasDerivAt (fun t => (f t).c) dx.c 0)
    (hfd : HasDerivAt (fun t => (f t).d) dx.d 0)
    (hga : HasDerivAt (fun t => (g t).a) dy.a 0)
    (hgb : HasDerivAt (fun t => (g t).b) dy.b 0)
    (hgc : HasDerivAt (fun t => (g t).c) dy.c 0)
    (hgd : HasDerivAt (fun t => (g t).d) dy.d 0) :
    (HasDerivAt (fun t => (f t * g t).a)
        (su2TangentMul (f 0) (g 0) dx dy).a 0 ∧
     HasDerivAt (fun t => (f t * g t).b)
        (su2TangentMul (f 0) (g 0) dx dy).b 0 ∧
     HasDerivAt (fun t => (f t * g t).c)
        (su2TangentMul (f 0) (g 0) dx dy).c 0 ∧
     HasDerivAt (fun t => (f t * g t).d)
        (su2TangentMul (f 0) (g 0) dx dy).d 0) := by
  have ha : HasDerivAt
      (fun t => (f t).a * (g t).a - (f t).b * (g t).b -
        (f t).c * (g t).c - (f t).d * (g t).d)
      (dx.a * (g 0).a + (f 0).a * dy.a - dx.b * (g 0).b -
        (f 0).b * dy.b - dx.c * (g 0).c - (f 0).c * dy.c -
        dx.d * (g 0).d - (f 0).d * dy.d) 0 := by
    convert (((hfa.mul hga).sub (hfb.mul hgb)).sub (hfc.mul hgc)).sub
      (hfd.mul hgd) using 1 <;> ring
  have hb : HasDerivAt
      (fun t => (f t).a * (g t).b + (f t).b * (g t).a +
        (f t).c * (g t).d - (f t).d * (g t).c)
      (dx.a * (g 0).b + (f 0).a * dy.b + dx.b * (g 0).a +
        (f 0).b * dy.a + dx.c * (g 0).d + (f 0).c * dy.d -
        dx.d * (g 0).c - (f 0).d * dy.c) 0 := by
    convert ((hfa.mul hgb).add (hfb.mul hga)).add
      (hfc.mul hgd) |>.sub (hfd.mul hgc) using 1 <;> ring
  have hc : HasDerivAt
      (fun t => (f t).a * (g t).c - (f t).b * (g t).d +
        (f t).c * (g t).a + (f t).d * (g t).b)
      (dx.a * (g 0).c + (f 0).a * dy.c - dx.b * (g 0).d -
        (f 0).b * dy.d + dx.c * (g 0).a + (f 0).c * dy.a +
        dx.d * (g 0).b + (f 0).d * dy.b) 0 := by
    convert ((hfa.mul hgc).sub (hfb.mul hgd)).add
      ((hfc.mul hga).add (hfd.mul hgb)) using 1
    · funext t
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      ring
    · ring
  have hd : HasDerivAt
      (fun t => (f t).a * (g t).d + (f t).b * (g t).c -
        (f t).c * (g t).b + (f t).d * (g t).a)
      (dx.a * (g 0).d + (f 0).a * dy.d + dx.b * (g 0).c +
        (f 0).b * dy.c - dx.c * (g 0).b - (f 0).c * dy.b +
        dx.d * (g 0).a + (f 0).d * dy.a) 0 := by
    convert (((hfa.mul hgd).add (hfb.mul hgc)).sub
      (hfc.mul hgb)).add (hfd.mul hga) using 1 <;>
      (try { funext t; ring }) <;> ring
  exact ⟨by simpa [su2TangentMul] using ha,
    by simpa [su2TangentMul] using hb,
    by simpa [su2TangentMul] using hc,
    by simpa [su2TangentMul] using hd⟩

def su2FourFactorProductPath
    (f₁ f₂ f₃ f₄ : ℝ → SU2PlaquetteHolonomy) (t : ℝ) :
    SU2PlaquetteHolonomy :=
  (f₁ t * f₂ t) * f₃ t * f₄ t

def su2FourFactorTangent
    (U₁ U₂ U₃ U₄ : SU2PlaquetteHolonomy)
    (T₁ T₂ T₃ T₄ : SU2Tangent) : SU2Tangent :=
  su2TangentMul
    ((U₁ * U₂) * U₃)
    U₄
    (su2TangentMul (U₁ * U₂) U₃
      (su2TangentMul U₁ U₂ T₁ T₂) T₃) T₄

theorem hasDerivAt_su2FourFactorProduct_coords
    (f₁ f₂ f₃ f₄ : ℝ → SU2PlaquetteHolonomy)
    (T₁ T₂ T₃ T₄ : SU2Tangent)
    (h₁a : HasDerivAt (fun t => (f₁ t).a) T₁.a 0)
    (h₁b : HasDerivAt (fun t => (f₁ t).b) T₁.b 0)
    (h₁c : HasDerivAt (fun t => (f₁ t).c) T₁.c 0)
    (h₁d : HasDerivAt (fun t => (f₁ t).d) T₁.d 0)
    (h₂a : HasDerivAt (fun t => (f₂ t).a) T₂.a 0)
    (h₂b : HasDerivAt (fun t => (f₂ t).b) T₂.b 0)
    (h₂c : HasDerivAt (fun t => (f₂ t).c) T₂.c 0)
    (h₂d : HasDerivAt (fun t => (f₂ t).d) T₂.d 0)
    (h₃a : HasDerivAt (fun t => (f₃ t).a) T₃.a 0)
    (h₃b : HasDerivAt (fun t => (f₃ t).b) T₃.b 0)
    (h₃c : HasDerivAt (fun t => (f₃ t).c) T₃.c 0)
    (h₃d : HasDerivAt (fun t => (f₃ t).d) T₃.d 0)
    (h₄a : HasDerivAt (fun t => (f₄ t).a) T₄.a 0)
    (h₄b : HasDerivAt (fun t => (f₄ t).b) T₄.b 0)
    (h₄c : HasDerivAt (fun t => (f₄ t).c) T₄.c 0)
    (h₄d : HasDerivAt (fun t => (f₄ t).d) T₄.d 0) :
    (HasDerivAt (fun t => (su2FourFactorProductPath f₁ f₂ f₃ f₄ t).a)
        (su2FourFactorTangent (f₁ 0) (f₂ 0) (f₃ 0) (f₄ 0)
          T₁ T₂ T₃ T₄).a 0 ∧
     HasDerivAt (fun t => (su2FourFactorProductPath f₁ f₂ f₃ f₄ t).b)
        (su2FourFactorTangent (f₁ 0) (f₂ 0) (f₃ 0) (f₄ 0)
          T₁ T₂ T₃ T₄).b 0 ∧
     HasDerivAt (fun t => (su2FourFactorProductPath f₁ f₂ f₃ f₄ t).c)
        (su2FourFactorTangent (f₁ 0) (f₂ 0) (f₃ 0) (f₄ 0)
          T₁ T₂ T₃ T₄).c 0 ∧
     HasDerivAt (fun t => (su2FourFactorProductPath f₁ f₂ f₃ f₄ t).d)
        (su2FourFactorTangent (f₁ 0) (f₂ 0) (f₃ 0) (f₄ 0)
          T₁ T₂ T₃ T₄).d 0) := by
  let f₁₂ : ℝ → SU2PlaquetteHolonomy := fun t => f₁ t * f₂ t
  let T₁₂ : SU2Tangent := su2TangentMul (f₁ 0) (f₂ 0) T₁ T₂
  have h₁₂ := hasDerivAt_su2Mul_coords f₁ f₂ T₁ T₂
    h₁a h₁b h₁c h₁d h₂a h₂b h₂c h₂d
  let f₁₂₃ : ℝ → SU2PlaquetteHolonomy := fun t => f₁₂ t * f₃ t
  let T₁₂₃ : SU2Tangent := su2TangentMul (f₁₂ 0) (f₃ 0) T₁₂ T₃
  have h₁₂₃ := hasDerivAt_su2Mul_coords f₁₂ f₃ T₁₂ T₃
    h₁₂.1 h₁₂.2.1 h₁₂.2.2.1 h₁₂.2.2.2 h₃a h₃b h₃c h₃d
  have h₁₂₃₄ := hasDerivAt_su2Mul_coords f₁₂₃ f₄ T₁₂₃ T₄
    h₁₂₃.1 h₁₂₃.2.1 h₁₂₃.2.2.1 h₁₂₃.2.2.2 h₄a h₄b h₄c h₄d
  simpa [su2FourFactorProductPath, su2FourFactorTangent,
    f₁₂, f₁₂₃, T₁₂, T₁₂₃] using h₁₂₃₄

theorem hasDerivAt_su2FourFactorWilsonCost
    (f₁ f₂ f₃ f₄ : ℝ → SU2PlaquetteHolonomy)
    (T₁ T₂ T₃ T₄ : SU2Tangent)
    (hfour :
      HasDerivAt (fun t => (su2FourFactorProductPath f₁ f₂ f₃ f₄ t).a)
          (su2FourFactorTangent (f₁ 0) (f₂ 0) (f₃ 0) (f₄ 0)
            T₁ T₂ T₃ T₄).a 0) :
    HasDerivAt
      (fun t => su2PositivePlaquetteCost
        (su2FourFactorProductPath f₁ f₂ f₃ f₄ t))
      (-(su2FourFactorTangent (f₁ 0) (f₂ 0) (f₃ 0) (f₄ 0)
        T₁ T₂ T₃ T₄).a) 0 := by
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))
  have hsub := hconst.sub hfour
  simpa [su2PositivePlaquetteCost, su2FundamentalRealTrace] using hsub

noncomputable def su2SelectedLinkRightBPath {L : ℕ}
    (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r t : ℝ) : SU2TorusLinks L :=
  Function.update links x₀
    (Function.update (links x₀) μ₀ (su2RightBPath (links x₀ μ₀) r t))

theorem su2SelectedLinkRightBPath_add {L : ℕ}
    (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r t s : ℝ) :
    su2SelectedLinkRightBPath links x₀ μ₀ r (t + s) =
      su2SelectedLinkRightBPath
        (su2SelectedLinkRightBPath links x₀ μ₀ r t) x₀ μ₀ r s := by
  funext x μ
  by_cases hx : x = x₀
  · subst x
    by_cases hμ : μ = μ₀
    · subst μ
      simp [su2SelectedLinkRightBPath, su2RightBPath_add]
    · simp [su2SelectedLinkRightBPath, hμ]
  · simp [su2SelectedLinkRightBPath, hx]

def su2SelectedLinkTangent {L : ℕ}
    (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (x : SU2TorusSite L) (μ : Fin 4) : SU2Tangent :=
  if x = x₀ ∧ μ = μ₀ then
    su2RightBPathTangent (links x₀ μ₀) r
  else
    su2ZeroTangent

theorem measurable_su2SelectedLinkTangent_a {L : ℕ}
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (x : SU2TorusSite L) (μ : Fin 4) :
    Measurable (fun links : SU2TorusLinks L =>
      (su2SelectedLinkTangent links x₀ μ₀ r x μ).a) := by
  by_cases h : x = x₀ ∧ μ = μ₀
  · simp [su2SelectedLinkTangent, h, su2RightBPathTangent]
    fun_prop
  · simp [su2SelectedLinkTangent, h, su2ZeroTangent]

theorem measurable_su2SelectedLinkTangent_b {L : ℕ}
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (x : SU2TorusSite L) (μ : Fin 4) :
    Measurable (fun links : SU2TorusLinks L =>
      (su2SelectedLinkTangent links x₀ μ₀ r x μ).b) := by
  by_cases h : x = x₀ ∧ μ = μ₀
  · simp [su2SelectedLinkTangent, h, su2RightBPathTangent]
    fun_prop
  · simp [su2SelectedLinkTangent, h, su2ZeroTangent]

theorem measurable_su2SelectedLinkTangent_c {L : ℕ}
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (x : SU2TorusSite L) (μ : Fin 4) :
    Measurable (fun links : SU2TorusLinks L =>
      (su2SelectedLinkTangent links x₀ μ₀ r x μ).c) := by
  by_cases h : x = x₀ ∧ μ = μ₀
  · simp [su2SelectedLinkTangent, h, su2RightBPathTangent]
    fun_prop
  · simp [su2SelectedLinkTangent, h, su2ZeroTangent]

theorem measurable_su2SelectedLinkTangent_d {L : ℕ}
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (x : SU2TorusSite L) (μ : Fin 4) :
    Measurable (fun links : SU2TorusLinks L =>
      (su2SelectedLinkTangent links x₀ μ₀ r x μ).d) := by
  by_cases h : x = x₀ ∧ μ = μ₀
  · simp [su2SelectedLinkTangent, h, su2RightBPathTangent]
    fun_prop
  · simp [su2SelectedLinkTangent, h, su2ZeroTangent]

theorem hasDerivAt_su2SelectedLinkRightBPath_coords
    {L : ℕ} (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (x : SU2TorusSite L) (μ : Fin 4) :
    (HasDerivAt
        (fun t => (su2SelectedLinkRightBPath links x₀ μ₀ r t x μ).a)
        (su2SelectedLinkTangent links x₀ μ₀ r x μ).a 0 ∧
     HasDerivAt
        (fun t => (su2SelectedLinkRightBPath links x₀ μ₀ r t x μ).b)
        (su2SelectedLinkTangent links x₀ μ₀ r x μ).b 0 ∧
     HasDerivAt
        (fun t => (su2SelectedLinkRightBPath links x₀ μ₀ r t x μ).c)
        (su2SelectedLinkTangent links x₀ μ₀ r x μ).c 0 ∧
     HasDerivAt
        (fun t => (su2SelectedLinkRightBPath links x₀ μ₀ r t x μ).d)
        (su2SelectedLinkTangent links x₀ μ₀ r x μ).d 0) := by
  by_cases hx : x = x₀
  · subst x
    by_cases hμ : μ = μ₀
    · subst μ
      simpa [su2SelectedLinkRightBPath, su2SelectedLinkTangent] using
        literalSU2LinkRightBPathDerivativeIsJetTangent (links x₀ μ₀) r
    · have hca : HasDerivAt (fun _ : ℝ => (links x₀ μ).a) 0 0 :=
        hasDerivAt_const (x := (0 : ℝ)) (c := (links x₀ μ).a)
      have hcb : HasDerivAt (fun _ : ℝ => (links x₀ μ).b) 0 0 :=
        hasDerivAt_const (x := (0 : ℝ)) (c := (links x₀ μ).b)
      have hcc : HasDerivAt (fun _ : ℝ => (links x₀ μ).c) 0 0 :=
        hasDerivAt_const (x := (0 : ℝ)) (c := (links x₀ μ).c)
      have hcd : HasDerivAt (fun _ : ℝ => (links x₀ μ).d) 0 0 :=
        hasDerivAt_const (x := (0 : ℝ)) (c := (links x₀ μ).d)
      simpa [su2SelectedLinkRightBPath, su2SelectedLinkTangent, hμ,
        su2ZeroTangent] using ⟨hca, hcb, hcc, hcd⟩
  · have hca : HasDerivAt (fun _ : ℝ => (links x μ).a) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) (c := (links x μ).a)
    have hcb : HasDerivAt (fun _ : ℝ => (links x μ).b) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) (c := (links x μ).b)
    have hcc : HasDerivAt (fun _ : ℝ => (links x μ).c) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) (c := (links x μ).c)
    have hcd : HasDerivAt (fun _ : ℝ => (links x μ).d) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) (c := (links x μ).d)
    simpa [su2SelectedLinkRightBPath, su2SelectedLinkTangent, hx,
      su2ZeroTangent] using ⟨hca, hcb, hcc, hcd⟩

theorem hasDerivAt_su2InversePath_coords
    (f : ℝ → SU2PlaquetteHolonomy) (T : SU2Tangent)
    (hfa : HasDerivAt (fun t => (f t).a) T.a 0)
    (hfb : HasDerivAt (fun t => (f t).b) T.b 0)
    (hfc : HasDerivAt (fun t => (f t).c) T.c 0)
    (hfd : HasDerivAt (fun t => (f t).d) T.d 0) :
    (HasDerivAt (fun t => (f t)⁻¹.a) T.a 0 ∧
     HasDerivAt (fun t => (f t)⁻¹.b) (-T.b) 0 ∧
     HasDerivAt (fun t => (f t)⁻¹.c) (-T.c) 0 ∧
     HasDerivAt (fun t => (f t)⁻¹.d) (-T.d) 0) := by
  constructor
  · change HasDerivAt (fun t => (f t).a) T.a 0
    exact hfa
  constructor
  · change HasDerivAt (fun t => -(f t).b) (-T.b) 0
    exact hfb.neg
  constructor
  · change HasDerivAt (fun t => -(f t).c) (-T.c) 0
    exact hfc.neg
  · change HasDerivAt (fun t => -(f t).d) (-T.d) 0
    exact hfd.neg

theorem su2SelectedLinkRightBPath_zero {L : ℕ}
    (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ) :
    su2SelectedLinkRightBPath links x₀ μ₀ r 0 = links := by
  funext x μ
  by_cases hx : x = x₀
  · subst x
    by_cases hμ : μ = μ₀
    · subst μ
      simp [su2SelectedLinkRightBPath, su2RightBPath_zero]
    · simp [su2SelectedLinkRightBPath, hμ]
  · simp [su2SelectedLinkRightBPath, hx]

noncomputable def su2SelectedPlaquettePath {L : ℕ}
    (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (p : SU2TorusSite L × Fin 4 × Fin 4) (t : ℝ) :
    SU2PlaquetteHolonomy :=
  su2Plaquette (su2SelectedLinkRightBPath links x₀ μ₀ r t)
    p.1 p.2.1 p.2.2

def su2SelectedPlaquetteTangent {L : ℕ}
    (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (p : SU2TorusSite L × Fin 4 × Fin 4) : SU2Tangent :=
  su2FourFactorTangent
    (links p.1 p.2.1)
    (links (su2Shift p.1 p.2.1) p.2.2)
    ((links (su2Shift p.1 p.2.2) p.2.1)⁻¹)
    ((links p.1 p.2.2)⁻¹)
    (su2SelectedLinkTangent links x₀ μ₀ r p.1 p.2.1)
    (su2SelectedLinkTangent links x₀ μ₀ r
      (su2Shift p.1 p.2.1) p.2.2)
    (su2TangentInv (su2SelectedLinkTangent links x₀ μ₀ r
      (su2Shift p.1 p.2.2) p.2.1))
    (su2TangentInv (su2SelectedLinkTangent links x₀ μ₀ r p.1 p.2.2))

theorem hasDerivAt_su2SelectedPlaquetteWilsonCost
    {L : ℕ} (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r : ℝ)
    (p : SU2TorusSite L × Fin 4 × Fin 4) :
    HasDerivAt
      (fun t => su2PositivePlaquetteCost
        (su2SelectedPlaquettePath links x₀ μ₀ r p t))
      (-(su2SelectedPlaquetteTangent links x₀ μ₀ r p).a) 0 := by
  let f₁ : ℝ → SU2PlaquetteHolonomy := fun t =>
    su2SelectedLinkRightBPath links x₀ μ₀ r t p.1 p.2.1
  let f₂ : ℝ → SU2PlaquetteHolonomy := fun t =>
    su2SelectedLinkRightBPath links x₀ μ₀ r t
      (su2Shift p.1 p.2.1) p.2.2
  let f₃ : ℝ → SU2PlaquetteHolonomy := fun t =>
    (su2SelectedLinkRightBPath links x₀ μ₀ r t
      (su2Shift p.1 p.2.2) p.2.1)⁻¹
  let f₄ : ℝ → SU2PlaquetteHolonomy := fun t =>
    (su2SelectedLinkRightBPath links x₀ μ₀ r t p.1 p.2.2)⁻¹
  let T₁ := su2SelectedLinkTangent links x₀ μ₀ r p.1 p.2.1
  let T₂ := su2SelectedLinkTangent links x₀ μ₀ r
    (su2Shift p.1 p.2.1) p.2.2
  let T₃base := su2SelectedLinkTangent links x₀ μ₀ r
    (su2Shift p.1 p.2.2) p.2.1
  let T₃ := su2TangentInv T₃base
  let T₄base := su2SelectedLinkTangent links x₀ μ₀ r p.1 p.2.2
  let T₄ := su2TangentInv T₄base
  have h₁ := hasDerivAt_su2SelectedLinkRightBPath_coords links
    x₀ μ₀ r p.1 p.2.1
  have h₂ := hasDerivAt_su2SelectedLinkRightBPath_coords links
    x₀ μ₀ r (su2Shift p.1 p.2.1) p.2.2
  have h₃base := hasDerivAt_su2SelectedLinkRightBPath_coords links
    x₀ μ₀ r (su2Shift p.1 p.2.2) p.2.1
  have h₄base := hasDerivAt_su2SelectedLinkRightBPath_coords links
    x₀ μ₀ r p.1 p.2.2
  have h₃ := hasDerivAt_su2InversePath_coords _ (T := T₃base)
    h₃base.1 h₃base.2.1 h₃base.2.2.1 h₃base.2.2.2
  have h₄ := hasDerivAt_su2InversePath_coords _ (T := T₄base)
    h₄base.1 h₄base.2.1 h₄base.2.2.1 h₄base.2.2.2
  have hfour := hasDerivAt_su2FourFactorProduct_coords f₁ f₂ f₃ f₄
    T₁ T₂ T₃ T₄
    h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
    h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
    h₃.1 h₃.2.1 h₃.2.2.1 h₃.2.2.2
    h₄.1 h₄.2.1 h₄.2.2.1 h₄.2.2.2
  have hcost := hasDerivAt_su2FourFactorWilsonCost f₁ f₂ f₃ f₄
    T₁ T₂ T₃ T₄ hfour.1
  simpa [su2SelectedPlaquettePath, su2SelectedPlaquetteTangent,
    su2FourFactorProductPath, f₁, f₂, f₃, f₄, T₁, T₂, T₃, T₃base,
    T₄, T₄base,
    su2SelectedLinkRightBPath_zero] using hcost

/-
Finite-action bridge for the literal Wilson owner.  This theorem deliberately
keeps the per-plaquette derivative as its explicit premise: the remaining
physical work is to derive that premise from the selected-link path, rather
than hide it in a new postulate.
-/
theorem hasDerivAt_literalSU2WilsonAction_of_plaquetteDerivatives
    {L : ℕ} [NeZero L]
    (S : Finset (SU2TorusSite L × Fin 4 × Fin 4))
    (holonomy : SU2TorusLinks L →
      (SU2TorusSite L × Fin 4 × Fin 4) → SU2PlaquetteHolonomy)
    (β : ℝ) (path : ℝ → SU2TorusLinks L)
    (d : (SU2TorusSite L × Fin 4 × Fin 4) → ℝ)
    (hd : ∀ p ∈ S,
      HasDerivAt
        (fun t => su2PositivePlaquetteCost (holonomy (path t) p))
        (d p) 0) :
    HasDerivAt
      (fun t => finiteSU2WilsonAction S holonomy β (path t))
      (β * ∑ p ∈ S, d p) 0 := by
  unfold finiteSU2WilsonAction
  have hsum :
      HasDerivAt
        (fun t => ∑ p ∈ S,
          su2PositivePlaquetteCost (holonomy (path t) p))
        (∑ p ∈ S, d p) 0 := by
    exact HasDerivAt.fun_sum (fun p hp => hd p hp)
  convert hsum.const_mul β using 1 <;> simp

theorem literalSU2WilsonActionSelectedLinkRightBPathDerivativeAtZero
    {L : ℕ} [NeZero L]
    (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r β : ℝ) :
    HasDerivAt
      (fun t => su2FourDimensionalWilsonAction L
        (su2SelectedLinkRightBPath links x₀ μ₀ r t) β)
      (β * ∑ p ∈ su2FourDimensionalPlaquettes L,
        -(su2SelectedPlaquetteTangent links x₀ μ₀ r p).a) 0 := by
  unfold su2FourDimensionalWilsonAction
  apply hasDerivAt_literalSU2WilsonAction_of_plaquetteDerivatives
  intro p hp
  simpa [su2SelectedPlaquettePath] using
    hasDerivAt_su2SelectedPlaquetteWilsonCost links x₀ μ₀ r p

theorem literalSU2WilsonActionSelectedLinkRightBPathDerivativeAtTime
    {L : ℕ} [NeZero L]
    (links : SU2TorusLinks L)
    (x₀ : SU2TorusSite L) (μ₀ : Fin 4) (r β t : ℝ) :
    HasDerivAt
      (fun s => su2FourDimensionalWilsonAction L
        (su2SelectedLinkRightBPath links x₀ μ₀ r s) β)
      (β * ∑ p ∈ su2FourDimensionalPlaquettes L,
        -(su2SelectedPlaquetteTangent
          (su2SelectedLinkRightBPath links x₀ μ₀ r t)
          x₀ μ₀ r p).a) t := by
  let linksT := su2SelectedLinkRightBPath links x₀ μ₀ r t
  have hzero := literalSU2WilsonActionSelectedLinkRightBPathDerivativeAtZero
    linksT x₀ μ₀ r β
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hzero' : HasDerivAt
      (fun s => su2FourDimensionalWilsonAction L
        (su2SelectedLinkRightBPath linksT x₀ μ₀ r s) β)
      (β * ∑ p ∈ su2FourDimensionalPlaquettes L,
        -(su2SelectedPlaquetteTangent linksT x₀ μ₀ r p).a) (t - t) := by
    simpa using hzero
  have hcomp := hzero'.comp_sub_const t t
  have hfun :
      (fun s => su2FourDimensionalWilsonAction L
        (su2SelectedLinkRightBPath links x₀ μ₀ r s) β) =
      (fun s => su2FourDimensionalWilsonAction L
        (linksT |> su2SelectedLinkRightBPath x₀ μ₀ r (s - t)) β) := by
    funext s
    have hadd := su2SelectedLinkRightBPath_add links x₀ μ₀ r t (s - t)
    have harg : t + (s - t) = s := by ring
    have hact := congrArg
      (fun field => su2FourDimensionalWilsonAction L field β) hadd
    simpa [linksT, harg] using hact
  rw [hfun]
  simpa [linksT] using hcomp

/-!
The next bridge keeps the actual reflected-pair density and the actual
boundary Haar law.  It does not discharge the pointwise derivative or its
uniform bound: those are exposed as premises, so this theorem cannot be used
as a disguised postulate for the physical localization estimate.
-/

theorem literalSU2ReflectedPairWilsonDensity_eq_exp_neg_action
    {n : ℕ} [NeZero n] (β : ℝ)
    (left : SU2PositiveInteriorLinks n)
    (boundary : SU2BoundaryTemporalLinks n)
    (right : SU2PositiveInteriorLinks n) :
    literalSU2ReflectedPairWilsonDensity n β left boundary right =
      Real.exp (-su2FourDimensionalWilsonAction (2 * n)
        (su2AssembleReflectedPair n left boundary right) β) := by
  unfold literalSU2ReflectedPairWilsonDensity su2LiteralWilsonProduct
    su2FourDimensionalWilsonAction finiteSU2WilsonAction
  rw [← Real.exp_sum]
  congr 1
  simp [Finset.sum_neg_distrib, Finset.mul_sum]

theorem literalSU2ReflectedPairWilsonDensity_nonneg_le_one
    {n : ℕ} [NeZero n]
    (β : ℝ) (hβ : 0 ≤ β)
    (left : SU2PositiveInteriorLinks n)
    (boundary : SU2BoundaryTemporalLinks n)
    (right : SU2PositiveInteriorLinks n) :
    0 ≤ literalSU2ReflectedPairWilsonDensity n β left boundary right ∧
      literalSU2ReflectedPairWilsonDensity n β left boundary right ≤ 1 := by
  rw [literalSU2ReflectedPairWilsonDensity_eq_exp_neg_action]
  constructor
  · exact Real.exp_nonneg _
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr
      (su2_four_dimensional_wilson_action_bounds
        (2 * n) (su2AssembleReflectedPair n left boundary right) β hβ).1)

theorem literalSU2ReflectedPairWilsonDensity_integrable
    {n : ℕ} [NeZero n]
    (β : ℝ) (hβ : 0 ≤ β)
    (left right : SU2PositiveInteriorLinks n) :
    Integrable
      (fun boundary : SU2BoundaryTemporalLinks n =>
        literalSU2ReflectedPairWilsonDensity n β left boundary right)
      (literalSU2BoundaryTemporalHaar n) := by
  letI : Fintype (SU2BoundaryTemporalLinkIndex n) := Fintype.ofFinite _
  let μ : Measure SU2PlaquetteHolonomy :=
    ((literalSU2OneLinkHaar : ProbabilityMeasure SU2PlaquetteHolonomy) :
      Measure SU2PlaquetteHolonomy)
  letI : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hBoundary : literalSU2BoundaryTemporalHaar n =
      Measure.pi (fun _ : SU2BoundaryTemporalLinkIndex n => μ) := by
    rfl
  rw [hBoundary]
  have hassemble : Measurable (fun boundary : SU2BoundaryTemporalLinks n =>
      su2AssembleReflectedPair n left boundary right) := by
    have hfields : Measurable (fun boundary : SU2BoundaryTemporalLinks n =>
        (left, boundary, su2PositiveFieldReflectedToNegative n right)) := by
      exact measurable_const.prodMk
        (measurable_id.prodMk measurable_const)
    have hsector := (su2_literal_sector_assemble_measurable n).comp hfields
    have hunflatten : Measurable
        (@fourDimensionalUnflattenLinks SU2PlaquetteHolonomy _ (2 * n)) := by
      unfold fourDimensionalUnflattenLinks
      fun_prop
    exact hunflatten.comp hsector
  have hmeas : Measurable (fun boundary : SU2BoundaryTemporalLinks n =>
      literalSU2ReflectedPairWilsonDensity n β left boundary right) := by
    rw [show (fun boundary : SU2BoundaryTemporalLinks n =>
        literalSU2ReflectedPairWilsonDensity n β left boundary right) =
        (fun boundary => literalWilsonWeight (2 * n) β
          (su2AssembleReflectedPair n left boundary right)) by
      funext boundary
      simpa [literalWilsonWeight] using
        literalSU2ReflectedPairWilsonDensity_eq_exp_neg_action
          β left boundary right]
    exact (literal_wilson_weight_measurable (2 * n) β).comp hassemble
  apply Integrable.of_bound
    hmeas.aestronglyMeasurable
    1
  filter_upwards with boundary
  rw [Real.norm_eq_abs, abs_of_nonneg
    (literalSU2ReflectedPairWilsonDensity_nonneg_le_one β hβ
      left boundary right).1]
  exact (literalSU2ReflectedPairWilsonDensity_nonneg_le_one β hβ
    left boundary right).2

theorem hasDerivAt_literalSU2ReflectedPairWilsonDensity_of_action
    {n : ℕ} [NeZero n]
    (β : ℝ) (left : SU2PositiveInteriorLinks n)
    (right : SU2PositiveInteriorLinks n)
    (path : ℝ → SU2BoundaryTemporalLinks n)
    (dAction : ℝ → ℝ)
    (hAction : HasDerivAt
      (fun t => su2FourDimensionalWilsonAction (2 * n)
        (su2AssembleReflectedPair n left (path t) right) β)
      (dAction 0) 0) :
    HasDerivAt
      (fun t => literalSU2ReflectedPairWilsonDensity n β left (path t) right)
      (-(dAction 0) * Real.exp
        (-su2FourDimensionalWilsonAction (2 * n)
          (su2AssembleReflectedPair n left (path 0) right) β)) 0 := by
  rw [show (fun t => literalSU2ReflectedPairWilsonDensity n β left (path t) right) =
      (fun t => Real.exp (-su2FourDimensionalWilsonAction (2 * n)
        (su2AssembleReflectedPair n left (path t) right) β)) by
        funext t
        exact literalSU2ReflectedPairWilsonDensity_eq_exp_neg_action β left (path t) right]
  convert (Real.hasDerivAt_exp
    (-su2FourDimensionalWilsonAction (2 * n)
      (su2AssembleReflectedPair n left (path 0) right) β)).comp 0
    (hAction.neg) using 1 <;> simp <;> ring

theorem hasDerivAt_literalSU2ReflectedPairWilsonDensity_of_action_at
    {n : ℕ} [NeZero n]
    (β : ℝ) (left : SU2PositiveInteriorLinks n)
    (right : SU2PositiveInteriorLinks n)
    (path : ℝ → SU2BoundaryTemporalLinks n)
    (dAction : ℝ → ℝ) (t : ℝ)
    (hAction : HasDerivAt
      (fun s => su2FourDimensionalWilsonAction (2 * n)
        (su2AssembleReflectedPair n left (path s) right) β)
      (dAction t) t) :
    HasDerivAt
      (fun s => literalSU2ReflectedPairWilsonDensity n β left (path s) right)
      (-(dAction t) * Real.exp
        (-su2FourDimensionalWilsonAction (2 * n)
          (su2AssembleReflectedPair n left (path t) right) β)) t := by
  rw [show (fun s => literalSU2ReflectedPairWilsonDensity n β left (path s) right) =
      (fun s => Real.exp (-su2FourDimensionalWilsonAction (2 * n)
        (su2AssembleReflectedPair n left (path s) right) β)) by
        funext s
        exact literalSU2ReflectedPairWilsonDensity_eq_exp_neg_action β left (path s) right]
  convert (Real.hasDerivAt_exp
    (-su2FourDimensionalWilsonAction (2 * n)
      (su2AssembleReflectedPair n left (path t) right) β)).comp t
    (hAction.neg) using 1 <;> simp <;> ring

theorem hasDerivAt_literalSU2BoundaryGaugeProjectedWilsonKernel_of_dominated_derivative
    {n : ℕ} [NeZero n]
    (β : ℝ) (left : SU2PositiveInteriorLinks n)
    (right : SU2PositiveInteriorLinks n)
    (path : ℝ → SU2BoundaryTemporalLinks n)
    (D : ℝ → SU2BoundaryTemporalLinks n → ℝ)
    (hMeas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable
        (fun boundary => literalSU2ReflectedPairWilsonDensity n β left
          (path t) right) (literalSU2BoundaryTemporalHaar n))
    (hInt : Integrable
      (fun boundary => literalSU2ReflectedPairWilsonDensity n β left
        (path 0) right) (literalSU2BoundaryTemporalHaar n))
    (hDMeas : AEStronglyMeasurable (D 0)
      (literalSU2BoundaryTemporalHaar n))
    (bound : SU2BoundaryTemporalLinks n → ℝ)
    (hBound : ∀ᵐ boundary ∂(literalSU2BoundaryTemporalHaar n),
      ∀ t ∈ Metric.ball (0 : ℝ) 1,
        ‖D t boundary‖ ≤ bound boundary)
    (hBoundInt : Integrable bound (literalSU2BoundaryTemporalHaar n))
    (hDiff : ∀ᵐ boundary ∂(literalSU2BoundaryTemporalHaar n),
      ∀ t ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt
          (fun s => literalSU2ReflectedPairWilsonDensity n β left
            (path s) right)
          (D t boundary) t) :
    HasDerivAt
      (fun t => ∫ boundary : SU2BoundaryTemporalLinks n,
        literalSU2ReflectedPairWilsonDensity n β left (path t) right
        ∂(literalSU2BoundaryTemporalHaar n))
      (∫ boundary : SU2BoundaryTemporalLinks n, D 0 boundary
        ∂(literalSU2BoundaryTemporalHaar n)) 0 := by
  let μ : MeasureTheory.Measure (SU2BoundaryTemporalLinks n) :=
    literalSU2BoundaryTemporalHaar n
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t boundary =>
      literalSU2ReflectedPairWilsonDensity n β left (path t) right)
    (F' := D) (bound := bound)
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
    hMeas hInt hDMeas hBound hBoundInt hDiff
  simpa [μ] using h.2

/-! Exact finite reindexing needed for a physical boundary-coordinate path. -/

theorem su2LiteralSectorAssemble_boundary_update_of_physical_ne
    {n : ℕ} [NeZero n]
    (left : SU2PositiveInteriorLinks n)
    (boundary : SU2BoundaryTemporalLinks n)
    (negative : SU2NegativeInteriorLinks n)
    (p : SU2BoundaryTemporalLinkIndex n)
    (v : SU2PlaquetteHolonomy)
    (q : FourDimensionalLinkIndex (2 * n))
    (hq : q ≠ p.1) :
    su2LiteralSectorAssemble n (left, Function.update boundary p v, negative) q =
      su2LiteralSectorAssemble n (left, boundary, negative) q := by
  unfold su2LiteralSectorAssemble
  let e := su2LinkSectorSumEquiv n
  let s := e.symm q
  generalize hs : e.symm q = s
  rcases s with a | a
  · simp [e, hs]
  · rcases a with b | c
    · have hb : b ≠ p := by
        intro hbp
        apply hq
        have heq : q = e (Sum.inr (Sum.inl b)) := by
          calc
            q = e (e.symm q) := (e.apply_symm_apply q).symm
            _ = e (Sum.inr (Sum.inl b)) := by rw [hs]
        have hqb : q = b.1 := by
          simpa [e, su2LinkSectorSumEquiv] using heq
        exact hqb.trans (congrArg Subtype.val hbp)
      simp [e, hs, hb]
    · simp [e, hs]

noncomputable def su2SelectedBoundaryTemporalRightBPath
    {n : ℕ} [NeZero n]
    (boundary : SU2BoundaryTemporalLinks n)
    (p : SU2BoundaryTemporalLinkIndex n) (r t : ℝ) :
    SU2BoundaryTemporalLinks n :=
  Function.update boundary p (su2RightBPath (boundary p) r t)

theorem su2SelectedBoundaryTemporalRightBPath_add
    {n : ℕ} [NeZero n]
    (boundary : SU2BoundaryTemporalLinks n)
    (p : SU2BoundaryTemporalLinkIndex n) (r t s : ℝ) :
    su2SelectedBoundaryTemporalRightBPath boundary p r (t + s) =
      su2SelectedBoundaryTemporalRightBPath
        (su2SelectedBoundaryTemporalRightBPath boundary p r t) p r s := by
  funext q
  by_cases hq : q = p
  · subst q
    simp [su2SelectedBoundaryTemporalRightBPath, Function.update,
      su2RightBPath_add]
  · simp [su2SelectedBoundaryTemporalRightBPath, Function.update, hq]

theorem su2LiteralSectorAssemble_boundary_readback_local
    {n : ℕ} [NeZero n]
    (fields : SU2LinkSectorFields n)
    (p : SU2BoundaryTemporalLinkIndex n) :
    su2LiteralSectorAssemble n fields p.1 = fields.2.1 p := by
  unfold su2LiteralSectorAssemble
  have hs : (su2LinkSectorSumEquiv n).symm p.1 = Sum.inr (Sum.inl p) := by
    apply (su2LinkSectorSumEquiv n).injective
    rw [(su2LinkSectorSumEquiv n).apply_symm_apply]
    rfl
  rw [hs]

theorem su2AssembleReflectedPair_selectedBoundaryTemporalRightBPath
    {n : ℕ} [NeZero n]
    (left : SU2PositiveInteriorLinks n)
    (boundary : SU2BoundaryTemporalLinks n)
    (right : SU2PositiveInteriorLinks n)
    (p : SU2BoundaryTemporalLinkIndex n) (r t : ℝ) :
    su2AssembleReflectedPair n left
        (su2SelectedBoundaryTemporalRightBPath boundary p r t) right =
      su2SelectedLinkRightBPath
        (su2AssembleReflectedPair n left boundary right)
        p.1.1 p.1.2 r t := by
  funext x direction
  by_cases hq : (x, direction) = p.1
  · have hx : x = p.1.1 := congrArg Prod.fst hq
    have hd : direction = p.1.2 := congrArg Prod.snd hq
    subst x
    subst direction
    unfold su2AssembleReflectedPair su2SelectedLinkRightBPath
      fourDimensionalUnflattenLinks
    have hread := su2LiteralSectorAssemble_boundary_readback_local
      (left, su2SelectedBoundaryTemporalRightBPath boundary p r t,
        su2PositiveFieldReflectedToNegative n right) p
    have hread₀ := su2LiteralSectorAssemble_boundary_readback_local
      (left, boundary, su2PositiveFieldReflectedToNegative n right) p
    rw [hread, hread₀]
    simp [su2SelectedBoundaryTemporalRightBPath, Function.update]
  · have hne := su2LiteralSectorAssemble_boundary_update_of_physical_ne
      left boundary (su2PositiveFieldReflectedToNegative n right) p
      (su2RightBPath (boundary p) r t) (x, direction) hq
    unfold su2AssembleReflectedPair su2SelectedBoundaryTemporalRightBPath
      su2SelectedLinkRightBPath fourDimensionalUnflattenLinks
    rw [hne]
    by_cases hx : x = p.1.1
    · subst x
      have hd : direction ≠ p.1.2 := by
        intro hdir
        apply hq
        simp [hdir]
      simp [Function.update, hd]
    · simp [Function.update, hx]

theorem hasDerivAt_literalSU2ReflectedPairWilsonDensity_selectedBoundaryTemporalRightBPath
    {n : ℕ} [NeZero n]
    (β : ℝ) (left : SU2PositiveInteriorLinks n)
    (boundary : SU2BoundaryTemporalLinks n)
    (right : SU2PositiveInteriorLinks n)
    (p : SU2BoundaryTemporalLinkIndex n) (r : ℝ) :
    HasDerivAt
      (fun t => literalSU2ReflectedPairWilsonDensity n β left
        (su2SelectedBoundaryTemporalRightBPath boundary p r t) right)
      (-(β * ∑ q ∈ su2FourDimensionalPlaquettes (2 * n),
        -(su2SelectedPlaquetteTangent
          (su2AssembleReflectedPair n left boundary right)
          p.1.1 p.1.2 r q).a) * Real.exp
        (-su2FourDimensionalWilsonAction (2 * n)
          (su2AssembleReflectedPair n left boundary right) β)) 0 := by
  let assembled := su2AssembleReflectedPair n left boundary right
  let dAction : ℝ → ℝ := fun _ => β * ∑ q ∈ su2FourDimensionalPlaquettes (2 * n),
    -(su2SelectedPlaquetteTangent assembled p.1.1 p.1.2 r q).a
  have hpath :
      (fun t => su2AssembleReflectedPair n left
        (su2SelectedBoundaryTemporalRightBPath boundary p r t) right) =
      (fun t => su2SelectedLinkRightBPath assembled
        p.1.1 p.1.2 r t) := by
    funext t
    simpa [assembled] using
      su2AssembleReflectedPair_selectedBoundaryTemporalRightBPath
        left boundary right p r t
  have hAction₀ := literalSU2WilsonActionSelectedLinkRightBPathDerivativeAtZero
    assembled p.1.1 p.1.2 r β
  have hAction : HasDerivAt
      (fun t => su2FourDimensionalWilsonAction (2 * n)
        (su2AssembleReflectedPair n left
          (su2SelectedBoundaryTemporalRightBPath boundary p r t) right) β)
      (dAction 0) 0 := by
    have hActionFun :
        (fun t => su2FourDimensionalWilsonAction (2 * n)
          (su2AssembleReflectedPair n left
            (su2SelectedBoundaryTemporalRightBPath boundary p r t) right) β) =
        (fun t => su2FourDimensionalWilsonAction (2 * n)
          (su2SelectedLinkRightBPath assembled p.1.1 p.1.2 r t) β) := by
      funext t
      exact congrArg (fun links => su2FourDimensionalWilsonAction (2 * n) links β)
        (congrFun hpath t)
    rw [hActionFun]
    simpa [dAction] using hAction₀
  have hDensity := hasDerivAt_literalSU2ReflectedPairWilsonDensity_of_action
    β left right (su2SelectedBoundaryTemporalRightBPath boundary p r) dAction hAction
  have hzero : su2SelectedBoundaryTemporalRightBPath boundary p r 0 = boundary := by
    funext q
    by_cases hq : q = p
    · simp [su2SelectedBoundaryTemporalRightBPath, Function.update, hq,
        su2RightBPath_zero]
    · simp [su2SelectedBoundaryTemporalRightBPath, Function.update, hq]
  rw [hzero] at hDensity
  convert hDensity using 1 <;> simp only [assembled, dAction]

theorem hasDerivAt_literalSU2ReflectedPairWilsonDensity_selectedBoundaryTemporalRightBPath_at
    {n : ℕ} [NeZero n]
    (β : ℝ) (left : SU2PositiveInteriorLinks n)
    (boundary : SU2BoundaryTemporalLinks n)
    (right : SU2PositiveInteriorLinks n)
    (p : SU2BoundaryTemporalLinkIndex n) (r t : ℝ) :
    HasDerivAt
      (fun s => literalSU2ReflectedPairWilsonDensity n β left
        (su2SelectedBoundaryTemporalRightBPath boundary p r s) right)
      (-(β * ∑ q ∈ su2FourDimensionalPlaquettes (2 * n),
        -(su2SelectedPlaquetteTangent
          (su2AssembleReflectedPair n left
            (su2SelectedBoundaryTemporalRightBPath boundary p r t) right)
          p.1.1 p.1.2 r q).a) * Real.exp
        (-su2FourDimensionalWilsonAction (2 * n)
          (su2AssembleReflectedPair n left
            (su2SelectedBoundaryTemporalRightBPath boundary p r t) right) β)) t := by
  let assembled := su2AssembleReflectedPair n left boundary right
  let path := su2SelectedBoundaryTemporalRightBPath boundary p r
  let dAction : ℝ → ℝ := fun s => β * ∑ q ∈ su2FourDimensionalPlaquettes (2 * n),
    -(su2SelectedPlaquetteTangent
      (su2AssembleReflectedPair n left (path s) right)
      p.1.1 p.1.2 r q).a
  have hpath :
      (fun s => su2AssembleReflectedPair n left (path s) right) =
      (fun s => su2SelectedLinkRightBPath assembled
        p.1.1 p.1.2 r s) := by
    funext s
    simpa [assembled, path] using
      su2AssembleReflectedPair_selectedBoundaryTemporalRightBPath
        left boundary right p r s
  have hAction₀ := literalSU2WilsonActionSelectedLinkRightBPathDerivativeAtTime
    assembled p.1.1 p.1.2 r β t
  have hAction : HasDerivAt
      (fun s => su2FourDimensionalWilsonAction (2 * n)
        (su2AssembleReflectedPair n left (path s) right) β)
      (dAction t) t := by
    have hActionFun :
        (fun s => su2FourDimensionalWilsonAction (2 * n)
          (su2AssembleReflectedPair n left (path s) right) β) =
        (fun s => su2FourDimensionalWilsonAction (2 * n)
          (su2SelectedLinkRightBPath assembled p.1.1 p.1.2 r s) β) := by
      funext s
      exact congrArg (fun links => su2FourDimensionalWilsonAction (2 * n) links β)
        (congrFun hpath s)
    rw [hActionFun]
    simpa [dAction, path, assembled] using hAction₀
  have hDensity := hasDerivAt_literalSU2ReflectedPairWilsonDensity_of_action_at
    β left right path dAction t hAction
  simpa [path, dAction] using hDensity

noncomputable def literalSU2SelectedBoundaryWilsonDensityDerivativeAt
    {n : ℕ} [NeZero n]
    (β : ℝ) (left : SU2PositiveInteriorLinks n)
    (right : SU2PositiveInteriorLinks n)
    (p : SU2BoundaryTemporalLinkIndex n) (r t : ℝ)
    (boundary : SU2BoundaryTemporalLinks n) : ℝ :=
  -(β * ∑ q ∈ su2FourDimensionalPlaquettes (2 * n),
    -(su2SelectedPlaquetteTangent
      (su2AssembleReflectedPair n left
        (su2SelectedBoundaryTemporalRightBPath boundary p r t) right)
      p.1.1 p.1.2 r q).a) * Real.exp
    (-su2FourDimensionalWilsonAction (2 * n)
      (su2AssembleReflectedPair n left
        (su2SelectedBoundaryTemporalRightBPath boundary p r t) right) β)

theorem measurable_literalSU2SelectedBoundaryWilsonDensityDerivativeAt
    {n : ℕ} [NeZero n]
    (β : ℝ) (left : SU2PositiveInteriorLinks n)
    (right : SU2PositiveInteriorLinks n)
    (p : SU2BoundaryTemporalLinkIndex n) (r t : ℝ) :
    Measurable (fun boundary : SU2BoundaryTemporalLinks n =>
      literalSU2SelectedBoundaryWilsonDensityDerivativeAt β left right p r t boundary) := by
  unfold literalSU2SelectedBoundaryWilsonDensityDerivativeAt
  fun_prop

end RequestProject.YangMills
