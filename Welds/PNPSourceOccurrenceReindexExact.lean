import Welds.PNPFixedSourceGainExact

/-! Occurrence-preserving finite reindexing, for binary-name SAT ingress.
The PEqualNP Search encoding uses binary natural names, whereas the
original Cook carrier uses unary names. Do not expand sparse binary IDs.
This lemma consumes the original ordered CNF semantics; the executable
first-occurrence dictionary and its cost are separate obligations.
Source context: open-goat/pequalnp-proofs a4d76e17, Defs/Search.lean;
TSavo/eth-bridge 34f9ca20, Bridge/FrontEnd.lean. -/
namespace PNPFixedSourceGain

def reindex {n m : Nat} (f : Fin n → Fin m) (F : CNF n) : CNF m :=
  F.map (fun c => c.map (fun l => (f l.1,l.2)))

theorem reindex_sat {n m : Nat} (f : Fin n → Fin m) (F : CNF n)
    (y : Assignment m) :
    Sat (reindex f F) y ↔ Sat F (fun i => y (f i)) := by
  constructor
  · intro h c hc
    have hm : c.map (fun l => (f l.1,l.2)) ∈ reindex f F :=
      List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨l,hl,he⟩ := h _ hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact ⟨p,hp,he⟩
  · intro h c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨p,hp,he⟩ := h a ha
    exact ⟨(f p.1,p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,he⟩

-- No global injectivity required: only the original occurrences need
-- a left inverse. This preserves satisfaction even if unused names
-- cannot be mapped injectively into the smaller carrier.
theorem reindex_inhabited {n m : Nat} (f : Fin n → Fin m)
    (back : Fin m → Fin n) (F : CNF n)
    (hback : ∀ c ∈ F, ∀ l ∈ c, back (f l.1) = l.1) :
    (∃ x : Assignment n, Sat F x) ↔ ∃ y : Assignment m, Sat (reindex f F) y := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun j => x (back j), (reindex_sat f F _).mpr ?_⟩
    intro c hc
    obtain ⟨l,hl,he⟩ := hx c hc
    exact ⟨l,hl,by simpa only [hback c hc l hl] using he⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,(reindex_sat f F y).mp hy⟩

theorem reindex_clause_lengths {n m : Nat} (f : Fin n → Fin m) (F : CNF n) :
    (reindex f F).map List.length = F.map List.length := by
  induction F with
  | nil => rfl
  | cons c cs ih => simp [reindex, ← ih]

#print axioms reindex_sat
#print axioms reindex_inhabited
#print axioms reindex_clause_lengths
end PNPFixedSourceGain
