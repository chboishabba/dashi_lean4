import Mathlib

namespace PNPSemanticFibreSplice

def Tagged {X I : Type} (P : X → Prop) (i : I) (z : X × I) : Prop :=
  P z.1 ∧ z.2 = i

theorem tagWitness {X I : Type} (P : X → Prop) (i : I) (x : X)
    (h : P x) : Tagged P i (x, i) := ⟨h, rfl⟩

theorem disjointTags {X I : Type} {P : X → Prop} {i j : I}
    {z : X × I} (a : Tagged P i z) (b : Tagged P j z) : i = j :=
  a.2.symm.trans b.2

/-- Any nonempty tagged refinement has a distinct Boolean function
from refinements of other tags on the common named coordinate space. -/
theorem semanticInjective {X I : Type} (P : X → Prop)
    (R : I → X × I → Prop)
    (retained : ∀ i z, R i z → Tagged P i z)
    (inhabited : ∀ i, ∃ z, R i z) :
    Function.Injective R := by
  intro i j e
  obtain ⟨z, hz⟩ := inhabited i
  have hj : R j z := by rw [← e]; exact hz
  exact disjointTags (retained i z hz) (retained j z hj)

def run {Q A : Type} (step : Q → A → Q) (q : Q) (as : List A) : Q :=
  as.foldl step q

theorem spliceSuffix {Q A : Type} (step : Q → A → Q)
    (q r : Q) (as : List A) (e : q = r) :
    run step q as = run step r as := by rw [e]

inductive Chain {Q A : Type} (step : Q → A → Q) :
    Q → List A → Q → Prop where
  | done (q : Q) : Chain step q [] q
  | edge {q r t : Q} {a : A} {as : List A} :
      step q a = r → Chain step r as t → Chain step q (a :: as) t

theorem chainSound {Q A : Type} {step : Q → A → Q}
    {q t : Q} {as : List A} (h : Chain step q as t) :
    run step q as = t := by
  induction h with
  | done q => rfl
  | edge e rest ih => simpa [run, List.foldl_cons, e] using ih

/-- Exact cardinal receiver for an injective array of accepted words.
The explicit permutation/assembly producer must establish injection. -/
theorem spliceCard {D W : Type} [Fintype D] [Fintype W]
    (accepted : Finset W) (assemble : D → W)
    (inj : Function.Injective assemble)
    (sound : ∀ d, assemble d ∈ accepted) :
    Fintype.card D ≤ accepted.card := by
  classical
  have sub : Finset.univ.image assemble ⊆ accepted := by
    intro w hw
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hw
    exact sound d
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at h
  simpa using h

end PNPSemanticFibreSplice
