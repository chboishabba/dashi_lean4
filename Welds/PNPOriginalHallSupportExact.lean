import Welds.PNPOriginalPartitionCapacityExact

namespace PNPOriginalHallSupport

-- The old global pigeonhole theorem is instantiated on an actual
-- subset of rows and its actual finite neighbour columns.
theorem hall_defect {V R C : Type*} [Fintype R] [Fintype C]
    (row : V → R) (col : V → C) (selected : V → Prop)
    (X : Finset R) (Y : Finset C)
    (hrow : ∀ r∈X, ∃ v, selected v ∧ row v=r)
    (neighbour : ∀ v, selected v → row v∈X → col v∈Y)
    (hcol : ∀ u v, selected u → selected v → col u=col v → u=v)
    (excess : Y.card<X.card) : False := by
  classical
  let T := {v : V // selected v ∧ row v∈X}
  let row' : T → {r // r∈X} := fun v => ⟨row v.val,v.property.2⟩
  let col' : T → {c // c∈Y} := fun v =>
    ⟨col v.val,neighbour v.val v.property.1 v.property.2⟩
  have cover : ∀ r : {r // r∈X}, ∃ v : T, True ∧ row' v=r := by
    intro r
    obtain ⟨v,hv,hr⟩ := hrow r.val r.property
    exact ⟨⟨v,hv,by rw [hr]; exact r.property⟩,trivial,Subtype.ext hr⟩
  have capacity : ∀ u v : T, True → True → col' u=col' v → u=v := by
    intro u v _ _ e
    apply Subtype.ext
    exact hcol u.val v.val u.property.1 v.property.1 (congrArg Subtype.val e)
  have h := PNPOriginalPartitionCapacity.partition_capacity row' col'
    (fun _ => True) cover capacity
  simpa using (Nat.not_lt_of_ge (by simpa using h : X.card≤Y.card) excess)

-- Force an original selected variable a. Every other required row
-- is disjoint from its row; every other selected variable must avoid
-- a's column. A Hall defect in that conditional source rules out a,
-- even when the unconditioned projected matching is feasible.
theorem forced_edge_absent {V R C : Type*} [Fintype R] [Fintype C]
    (row : V → R) (col : V → C) (selected : V → Prop)
    (a : V) (X : Finset R) (Y : Finset C)
    (hrow : ∀ r∈X, ∃ v, selected v ∧ row v=r)
    (noRow : row a∉X) (noCol : col a∉Y)
    (neighbour : ∀ v, selected v → row v∈X →
      col v∈Y ∨ col v=col a)
    (hcol : ∀ u v, selected u → selected v → col u=col v → u=v)
    (excess : Y.card<X.card) : ¬ selected a := by
  intro ha
  apply hall_defect row col selected X Y hrow _ hcol excess
  intro v hv hr
  rcases neighbour v hv hr with h|h
  · exact h
  · have e := hcol v a hv ha h
    subst v
    exact False.elim (noRow hr)

-- Adding the negative unit for each independently justified absent
-- edge preserves the original satisfying set in BOTH directions.
theorem retire_sound {V : Type*} (F : (V → Prop) → Prop)
    (removed : V → Prop)
    (justified : ∀ x, F x → ∀ v, removed v → ¬ x v) :
    ∀ x, F x ↔ F x ∧ (∀ v, removed v → ¬ x v) := by
  intro x
  exact ⟨fun hx => ⟨hx,justified x hx⟩,And.left⟩

-- In actual tripartite exact cover, each pair of partitions satisfies
-- these row and column hypotheses; missing pair support is therefore
-- a sound negative pin, not a claim that pair support is sufficient.
end PNPOriginalHallSupport


namespace PNPOriginalHallSupport

-- The failed colour-transfer BFS supplies this scoped certificate:
-- all original alternatives at the retained pairs of X lie in Y.
-- A third-owner permutation extending those SAME pairs is impossible.
-- Changing a retained pair is not excluded.
theorem fixedPairColourBarrier {k : Nat} {E : Type*}
    (left right third : E → Fin k) (allowed : E → Prop)
    (pair : Fin k → Fin k) (X Y : Finset (Fin k))
    (closed : ∀ e, allowed e → left e ∈ X →
      right e = pair (left e) → third e ∈ Y)
    (excess : Y.card < X.card)
    (next : Fin k → E) (admitted : ∀ i, allowed (next i))
    (hl : ∀ i, left (next i) = i)
    (hr : ∀ i, right (next i) = pair i)
    (hi : Function.Injective (fun i => third (next i))) : False := by
  apply hall_defect (fun i : Fin k => i) (fun i => third (next i))
    (fun _ => True) X Y
  · intro i h
    exact ⟨i,trivial,rfl⟩
  · intro i _ hx
    apply closed (next i) (admitted i)
    · simpa only [hl] using hx
    · rw [hr,hl]
  · intro i j _ _ e
    exact hi e
  · exact excess

-- The directed transfer chain aggregates original colour incidence
-- changes. Interior colours cancel exactly, independently of length.
def colourIndicator {C : Type*} [DecidableEq C] (a c : C) : ℤ :=
  if a = c then 1 else 0

def transferDelta {C : Type*} [DecidableEq C] (a : C) (rest : List C)
    (c : C) : ℤ :=
  match rest with
  | [] => 0
  | b :: tail => colourIndicator b c - colourIndicator a c +
      transferDelta b tail c

def transferEnd {C : Type*} (a : C) (rest : List C) : C :=
  match rest with
  | [] => a
  | b :: tail => transferEnd b tail

theorem transferDeltaTelescopes {C : Type*} [DecidableEq C]
    (a : C) (rest : List C) (c : C) :
    transferDelta a rest c =
      colourIndicator (transferEnd a rest) c - colourIndicator a c := by
  induction rest generalizing a with
  | nil => simp [transferDelta,transferEnd]
  | cons b rest ih =>
    simp only [transferDelta,transferEnd,ih]
    ring

end PNPOriginalHallSupport


namespace PNPOriginalHallSupport
open scoped BigOperators

-- The original selected slots that lie inside X × Y consume distinct
-- colours of Y. This bound holds after changing the retained pair;
-- it is stronger than a refusal scoped to the old matching.
def insideSlots {k : Nat} (colour : Fin k → Fin k)
    (X Y : Finset (Fin k)) : Finset (Fin k) :=
  X.filter (fun i => colour i ∈ Y)

theorem insideSlotsCapacity {k : Nat} (colour : Fin k → Fin k)
    (X Y : Finset (Fin k)) (hi : Function.Injective colour) :
    (insideSlots colour X Y).card ≤ Y.card := by
  classical
  by_contra h
  apply hall_defect (fun i : Fin k => i) colour (fun _ => True)
    (insideSlots colour X Y) Y
  · intro i _
    exact ⟨i,trivial,rfl⟩
  · intro i _ hm
    exact (Finset.mem_filter.mp hm).2
  · intro i j _ _ he
    exact hi he
  · exact Nat.lt_of_not_ge h

-- Any complete original cover must cross a deficient rectangle.
theorem crossingRequired {k : Nat} (colour : Fin k → Fin k)
    (X Y : Finset (Fin k)) (hi : Function.Injective colour)
    (excess : Y.card < X.card) :
    ∃ i ∈ X, colour i ∉ Y := by
  classical
  by_contra h
  apply hall_defect (fun i : Fin k => i) colour (fun _ => True) X Y
  · intro i _
    exact ⟨i,trivial,rfl⟩
  · intro i _ hm
    by_contra hn
    exact h ⟨i,hm,hn⟩
  · intro i j _ _ he
    exact hi he
  · exact excess

-- A bank of valid rectangle capacities may be summed. The bank
-- weight of a complete original cover is bounded even though the
-- individual rectangles overlap. No pairwise independence assumed.
theorem aggregateRectangleCapacity {k m : Nat}
    (colour : Fin k → Fin k)
    (X Y : Fin m → Finset (Fin k))
    (hi : Function.Injective colour) :
    (∑ h, (insideSlots colour (X h) (Y h)).card) ≤
      ∑ h, (Y h).card := by
  exact Finset.sum_le_sum (fun h _ =>
    insideSlotsCapacity colour (X h) (Y h) hi)

-- Checked assignment dual: if every original edge pays at least its
-- two endpoint prices, any complete cover pays at least their sum.
-- The right owner is a permutation. The upper bound is the actual
-- rectangle bank capacity above, with the source-level finite sum
-- expansion supplied by the attachment.
theorem rectangleDualNoGo {k m : Nat}
    (right : Equiv.Perm (Fin k)) (colour : Fin k → Fin k)
    (X Y : Fin m → Finset (Fin k)) (hi : Function.Injective colour)
    (u v : Fin k → ℤ) (cost : Fin k → ℤ)
    (edge : ∀ i, u i + v (right i) ≤ cost i)
    (expand : (∑ i, cost i) =
      ∑ h, ((insideSlots colour (X h) (Y h)).card : ℤ))
    (strict : (∑ i, u i) + (∑ i, v i) >
      ∑ h, ((Y h).card : ℤ)) : False := by
  classical
  have hsum : (∑ i, u i + v (right i)) ≤ ∑ i, cost i :=
    Finset.sum_le_sum (fun i _ => edge i)
  have hr : (∑ i, v (right i)) = ∑ i, v i := by
    exact Fintype.sum_equiv right (fun i => v (right i)) v (fun _ => rfl)
  rw [Finset.sum_add_distrib, hr, expand] at hsum
  have hcap : (∑ h, ((insideSlots colour (X h) (Y h)).card : ℤ)) ≤
      ∑ h, ((Y h).card : ℤ) :=
    Finset.sum_le_sum (fun h _ => by
      exact_mod_cast insideSlotsCapacity colour (X h) (Y h) hi)
  omega

end PNPOriginalHallSupport


namespace PNPOriginalHallSupport
open scoped BigOperators

-- Every support is the COMPLETE original colour set of a pair.
-- In contrast to a rectangle on currently chosen colours, the
-- condition below depends only on the retained pair, not its lift.
def trappedSlots {k : Nat}
    (support : Fin k → Fin k → Finset (Fin k))
    (pair : Fin k → Fin k) (Y : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => support i (pair i) ⊆ Y)

theorem wholePairCapacity {k : Nat}
    (support : Fin k → Fin k → Finset (Fin k))
    (pair colour : Fin k → Fin k) (Y : Finset (Fin k))
    (admitted : ∀ i, colour i ∈ support i (pair i))
    (injective : Function.Injective colour) :
    (trappedSlots support pair Y).card ≤ Y.card := by
  classical
  apply le_trans (Finset.card_le_card
    (show trappedSlots support pair Y ⊆ insideSlots colour Finset.univ Y from by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (admitted i)⟩))
  exact insideSlotsCapacity colour Finset.univ Y injective

theorem wholePairSeparates {k : Nat}
    (support : Fin k → Fin k → Finset (Fin k))
    (pair : Fin k → Fin k) (X Y : Finset (Fin k))
    (closed : ∀ i ∈ X, support i (pair i) ⊆ Y)
    (excess : Y.card < X.card) :
    Y.card < (trappedSlots support pair Y).card := by
  classical
  exact lt_of_lt_of_le excess (Finset.card_le_card (by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, closed i hi⟩))

theorem weightedWholePairCapacity {k m : Nat}
    (support : Fin k → Fin k → Finset (Fin k))
    (pair colour : Fin k → Fin k)
    (Y : Fin m → Finset (Fin k)) (weight : Fin m → Nat)
    (admitted : ∀ i, colour i ∈ support i (pair i))
    (injective : Function.Injective colour) :
    (∑ h, weight h * (trappedSlots support pair (Y h)).card) ≤
      ∑ h, weight h * (Y h).card := by
  exact Finset.sum_le_sum (fun h _ =>
    Nat.mul_le_mul_left (weight h)
      (wholePairCapacity support pair colour (Y h) admitted injective))

-- The four even-parity triples have a fractional perfect cover
-- (weight 1/2 each), but an integral cover on two owners would
-- need two complementary triples, and the complement has odd parity.
theorem evenParityComplementNoGo (a b c : Bool)
    (h : (a != b) = c)
    (hc : ((!a) != (!b)) = !c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

end PNPOriginalHallSupport
