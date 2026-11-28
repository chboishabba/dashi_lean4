import Welds.PNPNormalMassExact
import Welds.PNPLiveMassPartitionExact

/-!
Counted marked normal-space joins. Reuse PNPNormalMass.glue,
glue_unique, parent_boundary_le and the existing clipped occupancy.
No polynomial bound on arbitrary source width is supplied.
Source-written; kernel acceptance pending.
-/
namespace PNPNormalMarkedMass
open PNPNormalMass
open PNPEndpointClippedOccupancy
open scoped BigOperators

section Glue
variable {M : Type*} [AddCommGroup M] [Module F M]
variable (U V : Submodule F M)

def restrictLeft (g : (U ⊔ V) →ₗ[F] F) : U →ₗ[F] F where
  toFun x := g (leftIn U V x)
  map_add' x y := by
    change g (leftIn U V (x+y)) = g (leftIn U V x)+g (leftIn U V y)
    rw [show leftIn U V (x+y)=leftIn U V x+leftIn U V y by rfl, map_add]
  map_smul' a x := by
    change g (leftIn U V (a • x)) = a • g (leftIn U V x)
    rw [show leftIn U V (a • x)=a • leftIn U V x by rfl, map_smul]

def restrictRight (g : (U ⊔ V) →ₗ[F] F) : V →ₗ[F] F where
  toFun x := g (rightIn U V x)
  map_add' x y := by
    change g (rightIn U V (x+y)) = g (rightIn U V x)+g (rightIn U V y)
    rw [show rightIn U V (x+y)=rightIn U V x+rightIn U V y by rfl, map_add]
  map_smul' a x := by
    change g (rightIn U V (a • x)) = a • g (rightIn U V x)
    rw [show rightIn U V (a • x)=a • rightIn U V x by rfl, map_smul]

theorem restrictionsAgree (g : (U ⊔ V) →ₗ[F] F) :
    Agree U V (restrictLeft U V g) (restrictRight U V g) := by
  intro x hu hv
  rfl

def Compatible :=
  {p : (U →ₗ[F] F) × (V →ₗ[F] F) // Agree U V p.1 p.2}

-- This is an actual equivalence using the existing concrete gluing
-- theorem, not an assumed bijection or a representative count.
noncomputable def restrictionEquiv : ((U ⊔ V) →ₗ[F] F) ≃ Compatible U V where
  toFun g := ⟨(restrictLeft U V g,restrictRight U V g),restrictionsAgree U V g⟩
  invFun p := glue U V p.val.1 p.val.2 p.property
  left_inv g := (glue_unique U V _ _ (restrictionsAgree U V g) g
    (fun _ => rfl) (fun _ => rfl)).symm
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · ext x
      exact glue_left U V p.val.1 p.val.2 p.property x
    · ext x
      exact glue_right U V p.val.1 p.val.2 p.property x

theorem markedRestriction (g : (U ⊔ V) →ₗ[F] F) (u : U) (v : V) :
    g (leftIn U V u + rightIn U V v) =
      (restrictionEquiv U V g).val.1 u + (restrictionEquiv U V g).val.2 v := by
  change g (leftIn U V u + rightIn U V v) = g (leftIn U V u)+g (rightIn U V v)
  exact map_add g _ _

-- Mark-preserving restriction through any source predicate on the
-- compatible pair; e.g. exact leaf satisfiability and parent label.
def Parent (P : Compatible U V → Prop) (u : U) (v : V) (b : F) :=
  {g : (U ⊔ V) →ₗ[F] F // P (restrictionEquiv U V g) ∧
    g (leftIn U V u + rightIn U V v)=b}

def Children (P : Compatible U V → Prop) (u : U) (v : V) (b : F) :=
  {p : Compatible U V // P p ∧ p.val.1 u+p.val.2 v=b}

noncomputable def markedEquiv (P : Compatible U V → Prop) (u : U) (v : V) (b : F) :
    Parent U V P u v b ≃ Children U V P u v b where
  toFun g := ⟨restrictionEquiv U V g.val, g.property.1,
    (markedRestriction U V g.val u v).symm.trans g.property.2⟩
  invFun p := by
    let g := (restrictionEquiv U V).symm p.val
    have h : restrictionEquiv U V g=p.val := (restrictionEquiv U V).apply_symm_apply p.val
    refine ⟨g, ?_, ?_⟩
    · rw [h]; exact p.property.1
    · rw [markedRestriction U V g u v,h]; exact p.property.2
  left_inv g := by apply Subtype.ext; exact (restrictionEquiv U V).symm_apply_apply g.val
  right_inv p := by apply Subtype.ext; exact (restrictionEquiv U V).apply_symm_apply p.val

theorem markedCard (P : Compatible U V → Prop) (u : U) (v : V) (b : F)
    [Fintype (Parent U V P u v b)] [Fintype (Children U V P u v b)] :
    Fintype.card (Parent U V P u v b)=Fintype.card (Children U V P u v b) :=
  Fintype.card_congr (markedEquiv U V P u v b)

end Glue

-- Independent child mark channels, once the actual compatible boundary
-- keys have fixed all overlap and parent-label information.  The label
-- on a joined functional is XOR, so no division or cancellation is used
-- when using the clipped semiring.
def MarkPair {X Y : Type*} (l : X → F) (r : Y → F) (b : F) :=
  {p : X × Y // l p.1+r p.2=b}

def MarkLeft {X : Type*} (l : X → F) (a : F) := {x : X // l x=a}

def pairPartition {X Y : Type*} (l : X → F) (r : Y → F) (b : F) :
    MarkPair l r b ≃ (Σ a : F, MarkLeft l a × MarkLeft r (b-a)) where
  toFun p := ⟨l p.val.1, ⟨p.val.1,rfl⟩, ⟨p.val.2,by
    calc
      r p.val.2 = (l p.val.1+r p.val.2)-l p.val.1 := by abel
      _ = b-l p.val.1 := by rw [p.property]⟩⟩
  invFun p := ⟨(p.2.1.val,p.2.2.val),by
    change l p.2.1.val+r p.2.2.val=b
    rw [p.2.1.property,p.2.2.property]; abel⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by
    rcases p with ⟨a,⟨⟨x,hx⟩,⟨y,hy⟩⟩⟩
    subst a
    rfl

theorem convolutionCard {X Y : Type*} (l : X → F) (r : Y → F) (b : F)
    [Fintype (MarkPair l r b)] [∀ a : F, Fintype (MarkLeft l a)]
    [∀ a : F, Fintype (MarkLeft r a)] :
    Fintype.card (MarkPair l r b) =
      ∑ a : F, Fintype.card (MarkLeft l a)*Fintype.card (MarkLeft r (b-a)) := by
  classical
  rw [Fintype.card_congr (pairPartition l r b),Fintype.card_sigma]
  simp only [Fintype.card_prod]

theorem clippedConvolutionCard {X Y : Type*} (l : X → F) (r : Y → F) (b : F)
    [Fintype (MarkPair l r b)] [∀ a : F, Fintype (MarkLeft l a)]
    [∀ a : F, Fintype (MarkLeft r a)] :
    clip (Fintype.card (MarkPair l r b)) =
      clip (∑ a : F, clip (clip (Fintype.card (MarkLeft l a)) *
        clip (Fintype.card (MarkLeft r (b-a))))) := by
  rw [convolutionCard]
  rw [PNPLiveMassPartition.clip_sum Finset.univ]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact clip_mul _ _

end PNPNormalMarkedMass
