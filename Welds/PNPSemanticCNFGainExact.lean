import Welds.PNPFixedSourceGainExact
import Welds.PNPSemanticFibreSpliceExact

namespace PNPSemanticCNFGain
open PNPFixedSourceGain

-- Keep original named coordinates. A solver may internally normalize,
-- but the candidate input and the verified witness use this carrier.
def liftCNF {n m : Nat} (embed : Fin n → Fin m) (F : CNF n) : CNF m :=
  F.map (fun c => c.map (fun p => (embed p.1, p.2)))

def tagPins {r m : Nat} (tag : Fin r → Fin m) (a : Assignment r) : CNF m :=
  (List.finRange r).map (fun i => [(tag i, a i)])

def taggedCNF {n r m : Nat} (embed : Fin n → Fin m)
    (tag : Fin r → Fin m) (F : CNF n) (a : Assignment r) : CNF m :=
  liftCNF embed F ++ tagPins tag a

theorem liftSat {n m : Nat} (embed : Fin n → Fin m)
    (F : CNF n) (x : Assignment m) :
    Sat (liftCNF embed F) x ↔ Sat F (x ∘ embed) := by
  constructor
  · intro h c hc
    have hm : c.map (fun p : Literal n => (embed p.1,p.2)) ∈ liftCNF embed F :=
      List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨p,hp,hv⟩ := h _ hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact ⟨l,hl,hv⟩
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨p,hp,hv⟩ := h d hd
    exact ⟨(embed p.1,p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,hv⟩

theorem pinSat {r m : Nat} (tag : Fin r → Fin m)
    (a : Assignment r) (x : Assignment m) :
    Sat (tagPins tag a) x ↔ (∀ i, x (tag i) = a i) := by
  constructor
  · intro h i
    have hm : [(tag i,a i)] ∈ tagPins tag a := by
      apply List.mem_map.mpr
      exact ⟨i,by simp,rfl⟩
    obtain ⟨p,hp,hv⟩ := h _ hm
    have he : p = (tag i,a i) := by simpa using hp
    subst p
    exact hv
  · intro h c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨(tag i,a i),by simp,h i⟩

theorem tagExact {n r m : Nat} (embed : Fin n → Fin m)
    (tag : Fin r → Fin m) (F : CNF n) (a : Assignment r) (x : Assignment m) :
    Sat (taggedCNF embed tag F a) x ↔
      Sat F (x ∘ embed) ∧ (∀ i, x (tag i) = a i) := by
  constructor
  · intro h
    exact ⟨(liftSat embed F x).1 (fun c hc => h c (List.mem_append.mpr (Or.inl hc))),
      (pinSat tag a x).1 (fun c hc => h c (List.mem_append.mpr (Or.inr hc)))⟩
  · rintro ⟨hF,ha⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (liftSat embed F x).2 hF c hc
    · exact (pinSat tag a x).2 ha c hc

theorem taggedInhabited {n r m : Nat} (embed : Fin n → Fin m)
    (tag : Fin r → Fin m) (F : CNF n) (a : Assignment r)
    (extend : ∀ x : Assignment n, ∃ y : Assignment m,
      y ∘ embed = x ∧ (∀ i, y (tag i) = a i))
    (x : Assignment n) (hx : Sat F x) :
    ∃ y, Sat (taggedCNF embed tag F a) y := by
  obtain ⟨y,hy,ht⟩ := extend x
  exact ⟨y,(tagExact embed tag F a y).2 ⟨by rw [hy]; exact hx,ht⟩⟩

/-- The old gain bisection with the original parent prefix retained.
No inexpensive gain finder is inferred. -/
theorem retainedGain {m : Nat} (raw : CNF m → Option (Assignment m))
    (F : CNF m) (x : Assignment m) (hx : Sat F x)
    (hn : 0 < m) (fuel : Nat) (hf : m ≤ 2^fuel)
    (miss : score raw F = false) :
    ∃ G l, (∀ c ∈ F, c ∈ G) ∧
      score raw G = false ∧ score raw (G ++ [[l]]) = true := by
  have hlo : score raw (prefix F x 0) = false := by simpa [prefix] using miss
  obtain ⟨i,_,_,hi,h0,h1⟩ := PNPGainBisection.search_exact
    (fun j => score raw (prefix F x j)) fuel 0 m hn (by simpa using hf)
    hlo (fullPrefixScore raw F x hx)
  obtain ⟨l,hl⟩ := nextPrefix F x i (by omega)
  refine ⟨prefix F x i,l,?_,h0,by rw [← hl]; exact h1⟩
  intro c hc
  exact List.mem_append.mpr (Or.inl hc)

/-- Every witness of a localized parent retains the original semantic tag. -/
theorem retainedTag {n r m : Nat} (embed : Fin n → Fin m)
    (tag : Fin r → Fin m) (F : CNF n) (a : Assignment r)
    (G : CNF m) (x : Assignment m)
    (retains : ∀ c ∈ taggedCNF embed tag F a, c ∈ G)
    (hx : Sat G x) :
    Sat F (x ∘ embed) ∧ (∀ i, x (tag i) = a i) :=
  (tagExact embed tag F a x).1 (fun c hc => hx c (retains c hc))

end PNPSemanticCNFGain
