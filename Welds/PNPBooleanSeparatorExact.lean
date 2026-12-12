import Welds.PNPBooleanFibreExact

namespace PNPBooleanSeparator
open scoped BigOperators
open PNPLiveMassPartition PNPEndpointClippedOccupancy

-- General fibre product using the actual boundary maps, not a product
-- of unrelated feasible projections.
def Compatible {X Y D : Type*} (l : X → D) (r : Y → D) :=
  {p : X × Y // l p.1 = r p.2}

def joinEquiv {X Y D : Type*} (l : X → D) (r : Y → D) :
    Compatible l r ≃ (Σ s : D, Fibre l s × Fibre r s) where
  toFun p := ⟨l p.val.1,⟨⟨p.val.1,rfl⟩,⟨p.val.2,p.property.symm⟩⟩⟩
  invFun p := ⟨(p.2.1.val,p.2.2.val),p.2.1.property.trans p.2.2.property.symm⟩
  left_inv p := by cases p; rfl
  right_inv p := by
    rcases p with ⟨s,⟨⟨x,hx⟩,⟨y,hy⟩⟩⟩
    subst s
    rfl

theorem joinCard {X Y D : Type*} (l : X → D) (r : Y → D)
    [Fintype D] [Fintype (Compatible l r)]
    [∀ s : D, Fintype (Fibre l s)] [∀ s : D, Fintype (Fibre r s)] :
    Fintype.card (Compatible l r) =
      ∑ s : D, Fintype.card (Fibre l s)*Fintype.card (Fibre r s) := by
  classical
  rw [Fintype.card_congr (joinEquiv l r),Fintype.card_sigma]
  simp only [Fintype.card_prod]

theorem clippedJoinCard {X Y D : Type*} (l : X → D) (r : Y → D)
    [Fintype D] [Fintype (Compatible l r)]
    [∀ s : D, Fintype (Fibre l s)] [∀ s : D, Fintype (Fibre r s)] :
    clip (Fintype.card (Compatible l r)) =
      clip (∑ s : D, clip (Fintype.card (Fibre l s))*clip (Fintype.card (Fibre r s))) := by
  rw [joinCard]
  calc
    clip (∑ s : D, Fintype.card (Fibre l s)*Fintype.card (Fibre r s)) =
      clip (∑ s : D, clip (Fintype.card (Fibre l s)*Fintype.card (Fibre r s))) :=
        clip_sum Finset.univ _
    _ = clip (∑ s : D, clip (clip (Fintype.card (Fibre l s))*clip (Fintype.card (Fibre r s)))) := by
      apply congrArg clip
      apply Finset.sum_congr rfl
      intro s _
      exact clip_mul _ _
    _ = _ := (clip_sum Finset.univ _).symm

-- Shared assignments appear exactly once in the original carrier.
-- Private coordinates are disjoint by construction (product of
-- independent carriers); predicates may use the same boundary.
def Joint {D X Y : Type*} (P : D → X → Prop) (Q : D → Y → Prop) :=
  {p : D × (X × Y) // P p.1 p.2.1 ∧ Q p.1 p.2.2}

def conditionedEquiv {D X Y : Type*} (P : D → X → Prop) (Q : D → Y → Prop) :
    Joint P Q ≃ (Σ s : D, {x : X // P s x} × {y : Y // Q s y}) where
  toFun p := ⟨p.val.1,⟨⟨p.val.2.1,p.property.1⟩,⟨p.val.2.2,p.property.2⟩⟩⟩
  invFun p := ⟨(p.1,(p.2.1.val,p.2.2.val)),⟨p.2.1.property,p.2.2.property⟩⟩
  left_inv p := by rcases p with ⟨⟨s,x,y⟩,h⟩; rfl
  right_inv p := by rcases p with ⟨s,⟨⟨x,hx⟩,⟨y,hy⟩⟩⟩; rfl

theorem conditionedCard {D X Y : Type*} (P : D → X → Prop) (Q : D → Y → Prop)
    [Fintype D] [Fintype (Joint P Q)]
    [∀ s : D, Fintype {x : X // P s x}]
    [∀ s : D, Fintype {y : Y // Q s y}] :
    Fintype.card (Joint P Q) =
      ∑ s : D, Fintype.card {x : X // P s x} * Fintype.card {y : Y // Q s y} := by
  classical
  rw [Fintype.card_congr (conditionedEquiv P Q),Fintype.card_sigma]
  simp only [Fintype.card_prod]

-- Scope transport: no factor is allowed to inspect omitted private
-- coordinates. Actual affine support checks instantiate this premise.
def DependsOn {X K : Type*} (key : X → K) (p : X → Prop) : Prop :=
  ∀ x y, key x=key y → (p x ↔ p y)

theorem factor_merge {X K : Type*} (key : X → K) (p q : X → Prop)
    (hp : DependsOn key p) (hq : DependsOn key q) :
    DependsOn key (fun x => p x ∧ q x) := by
  intro x y h
  exact and_congr (hp x y h) (hq x y h)

-- The weighted bucket retirement law. All factors not reading the
-- retired coordinate are pulled outside the exact finite sum.
theorem retire_weight {D B : Type*} [Fintype B]
    (owned : D → B → Nat) (rest : D → Nat) (s : D) :
    (∑ b : B, owned s b*rest s) = (∑ b : B, owned s b)*rest s := by
  rw [Finset.sum_mul]

theorem clipped_retire (a b c d : Nat) :
    clip (a*b+c*d) = clip (clip a*clip b+clip c*clip d) := by
  calc
    clip (a*b+c*d) = clip (clip (a*b)+clip (c*d)) := clip_add _ _
    _ = clip (clip (clip a*clip b)+clip (clip c*clip d)) := by
      rw [← clip_mul a b,← clip_mul c d]
    _ = _ := (clip_add _ _).symm

-- Actual affine chart receiver, with a supplied and verified split of
-- its original free coordinates and pulled-back factors.
theorem originalConditionedCard {n d : Nat} (F : PNPBooleanFibre.Bits n → Prop)
    (free : Fin d → Fin n) (a : Fin n → ℚ) (B : Fin n → Fin d → ℚ)
    (derived : ∀ x, F x → ∀ j,
      PNPOriginalModularIncidence.emb ℚ (x j)=
        PNPBooleanFibre.value a B (fun k => x (free k)) j)
    (freeExact : ∀ u k, PNPBooleanFibre.value a B u (free k)=
      PNPOriginalModularIncidence.emb ℚ (u k))
    {D X Y : Type*} (P : D → X → Prop) (Q : D → Y → Prop)
    (split : {u : PNPBooleanFibre.Bits d // PNPBooleanFibre.Valid F a B u} ≃ Joint P Q)
    [Fintype {x : PNPBooleanFibre.Bits n // F x}]
    [Fintype (Joint P Q)] [Fintype D]
    [∀ s : D, Fintype {x : X // P s x}]
    [∀ s : D, Fintype {y : Y // Q s y}] :
    Fintype.card {x : PNPBooleanFibre.Bits n // F x} =
      ∑ s : D, Fintype.card {x : X // P s x} * Fintype.card {y : Y // Q s y} := by
  rw [Fintype.card_congr ((PNPBooleanFibre.originalEquiv F free a B derived freeExact).trans split)]
  exact conditionedCard P Q

-- The supplied split and private-factor ownership must be extracted
-- from actual source scopes. These exact receivers do not establish a
-- uniformly logarithmic separator width or native machine clock.

end PNPBooleanSeparator


/-! §151: original incidence retirement. No assumption that distinct
prefix histories agree outside their live support. -/
namespace PNPBooleanSeparator

def FrontierEligible {Row Var : Type*}
    (Inc : Row → Var → Prop) (future : Var → Prop)
    (covered : Row → Prop) (v : Var) : Prop :=
  future v ∧ ∀ j, Inc j v → ¬ covered j

theorem frontierEligible_iff {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (scope : ∀ j v, future v → Inc j v → live j)
    (a b : Row → Prop) (same : ∀ j, live j → (a j ↔ b j)) (v : Var) :
    FrontierEligible Inc future a v ↔ FrontierEligible Inc future b v := by
  constructor
  · rintro ⟨hv, ha⟩
    refine ⟨hv, ?_⟩
    intro j hj hb
    exact ha j hj ((same j (scope j v hv hj)).2 hb)
  · rintro ⟨hv, hb⟩
    refine ⟨hv, ?_⟩
    intro j hj ha
    exact hb j hj ((same j (scope j v hv hj)).1 ha)

theorem frontierDemand_iff {Row : Type*} (live a b : Row → Prop)
    (same : ∀ j, live j → (a j ↔ b j)) (j : Row) :
    (live j ∧ ¬ a j) ↔ (live j ∧ ¬ b j) := by
  constructor
  · rintro ⟨hl, ha⟩
    exact ⟨hl, fun hb => ha ((same j hl).2 hb)⟩
  · rintro ⟨hl, hb⟩
    exact ⟨hl, fun ha => hb ((same j hl).1 ha)⟩

def FrontierAccept {Row Var : Type*} (Inc : Row → Var → Prop)
    (live : Row → Prop) (future : Var → Prop) (covered : Row → Prop)
    (x : Var → Prop) : Prop :=
  (∀ v, x v → FrontierEligible Inc future covered v) ∧
  (∀ j, live j ∧ ¬ covered j → ∃! v, Inc j v ∧ x v)

theorem frontierContinuation_iff {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (scope : ∀ j v, future v → Inc j v → live j)
    (a b : Row → Prop) (same : ∀ j, live j → (a j ↔ b j))
    (x : Var → Prop) :
    FrontierAccept Inc live future a x ↔ FrontierAccept Inc live future b x := by
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨fun v hv => (frontierEligible_iff Inc live future scope a b same v).1 (ha v hv),
      fun j hj => hc j ((frontierDemand_iff live a b same j).2 hj)⟩
  · rintro ⟨hb, hc⟩
    exact ⟨fun v hv => (frontierEligible_iff Inc live future scope a b same v).2 (hb v hv),
      fun j hj => hc j ((frontierDemand_iff live a b same j).1 hj)⟩

/-- Same-key multiplicities are added, not identified as original
assignments. This is the exact finite fold used by a frontier merge. -/
theorem frontierMergeWeight (a b suffix : Nat) :
    a * suffix + b * suffix = (a + b) * suffix := by
  exact (Nat.add_mul a b suffix).symm

end PNPBooleanSeparator


namespace PNPBooleanSeparator

/-- The literal two-channel update used in the §151 original source.
The second channel observes the updated first charge. -/
def coupledStep151 (x : Fin 3) (z : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  let u : Fin 3 := ⟨(z.1.val + x.val) % 3, Nat.mod_lt _ (by decide)⟩
  let v : Fin 3 := ⟨(z.2.val + x.val * u.val +
    (if z.2 = x then 1 else 0)) % 3, Nat.mod_lt _ (by decide)⟩
  (u, v)

theorem coupledHistoryOrder151 :
    coupledStep151 1 (coupledStep151 0 (0, 0)) = (1, 0) ∧
    coupledStep151 0 (coupledStep151 1 (0, 0)) = (1, 1) := by
  decide

-- Separate channel observations of these two populations have the same
-- multiplicities. Their second-coordinate outputs differ after x=1.
theorem coupledMarginalCounter151 :
    coupledStep151 1 (0, 0) = (1, 1) ∧
    coupledStep151 1 (1, 1) = (2, 1) ∧
    coupledStep151 1 (0, 1) = (1, 0) ∧
    coupledStep151 1 (1, 0) = (2, 2) := by
  decide

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §151: finite continuation refinement is exactly distinguishability
-- by suffix words of bounded length. A stable partition is sound at
-- every future horizon, not just the tested depth.
def readWord151 {A S : Type*} (step : A → S → S) : List A → S → S
  | [], s => s
  | a :: as, s => readWord151 step as (step a s)

def depthAgree151 {A S : Type*} (step : A → S → S) (accept : S → Bool) :
    Nat → S → S → Prop
  | 0, s, t => accept s = accept t
  | n+1, s, t => accept s = accept t ∧
      ∀ a, depthAgree151 step accept n (step a s) (step a t)

theorem depthAgree151_iff {A S : Type*} (step : A → S → S)
    (accept : S → Bool) (n : Nat) (s t : S) :
    depthAgree151 step accept n s t ↔
      ∀ xs : List A, xs.length ≤ n →
        accept (readWord151 step xs s) = accept (readWord151 step xs t) := by
  induction n generalizing s t with
  | zero =>
    constructor
    · intro h xs len
      cases xs with
      | nil => exact h
      | cons a xs => simp at len
    · intro h
      exact h [] (by simp)
  | succ n ih =>
    constructor
    · intro h xs len
      cases xs with
      | nil => exact h.1
      | cons a xs =>
        have hlen : xs.length ≤ n := by simpa using len
        exact (ih (step a s) (step a t)).1 (h.2 a) xs hlen
    · intro h
      refine ⟨h [] (by simp), ?_⟩
      intro a
      apply (ih (step a s) (step a t)).2
      intro xs len
      exact h (a :: xs) (by simpa using Nat.succ_le_succ len)

theorem stableDepthAgree151 {A S : Type*} (step : A → S → S)
    (accept : S → Bool) (n : Nat)
    (stable : ∀ s t, depthAgree151 step accept n s t →
      depthAgree151 step accept (n+1) s t)
    (xs : List A) (s t : S) (h : depthAgree151 step accept n s t) :
    accept (readWord151 step xs s) = accept (readWord151 step xs t) := by
  induction xs generalizing s t with
  | nil => exact (depthAgree151_iff step accept n s t).1 h [] (by simp)
  | cons a xs ih => exact ih (step a s) (step a t) ((stable s t h).2 a)

end PNPBooleanSeparator


namespace PNPBooleanSeparator

/-! §152: the §151 terminal quotient is not equality of histories.
The concrete path language is retained; a shared endpoint may serve
many original histories without identifying them. -/

def pathMark152 (xs : List (Fin 3)) : Nat × Nat :=
  (xs.count 0, xs.count 2 % 2)

def pathA152 : List (Fin 3) := [0, 0]
def pathB152 : List (Fin 3) := [1, 2]

theorem sameEndpoint152 :
    readWord151 coupledStep151 pathA152 (0, 0) = (0, 1) ∧
    readWord151 coupledStep151 pathB152 (0, 0) = (0, 1) := by
  decide

theorem differentMarks152 :
    pathMark152 pathA152 = (2, 0) ∧
    pathMark152 pathB152 = (0, 1) := by
  decide

theorem pathMarkNonDescent152 :
    ¬ ∃ f : Fin 3 × Fin 3 → Nat × Nat,
      ∀ xs, f (readWord151 coupledStep151 xs (0, 0)) = pathMark152 xs := by
  rintro ⟨f, h⟩
  have a := h pathA152
  have b := h pathB152
  rw [sameEndpoint152.1, differentMarks152.1] at a
  rw [sameEndpoint152.2, differentMarks152.2] at b
  have bad := a.symm.trans b
  exact (by decide : ((2, 0) : Nat × Nat) ≠ (0, 1)) bad

-- For two distinct retained prefixes a shared continuation remains a
-- product, not a quotient of the prefix coordinate. Reuse the original
-- compatible fibre product owner; both paths remain accessible.
theorem historySuffixCard152 {P S : Type*} [Fintype P] [Fintype S] :
    Fintype.card (P × S) = Fintype.card P * Fintype.card S :=
  Fintype.card_prod P S

theorem equalEndpointFuture152 {A S Y : Type*} (step : A → S → S)
    (observe : S → Y) (s t : S) (same : s = t) (xs : List A) :
    observe (readWord151 step xs s) = observe (readWord151 step xs t) := by
  rw [same]

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- A path rank selects one child interval. Empty suffix blocks contain
-- no rank. Rebase to the child without identifying incoming paths.
theorem rankBlockSplit153 (base a b rank : Nat)
    (lo : base ≤ rank) (hi : rank < base + (a + b)) :
    (base ≤ rank ∧ rank < base + a) ∨
    (base + a ≤ rank ∧ rank < base + a + b) := by
  omega

theorem rankBlockRebase153 (base size rank : Nat)
    (lo : base ≤ rank) (hi : rank < base + size) :
    rank - base < size ∧ base + (rank - base) = rank := by
  omega

theorem rankBlockDisjoint153 (base a b rank : Nat) :
    ¬ ((base ≤ rank ∧ rank < base + a) ∧
       (base + a ≤ rank ∧ rank < base + a + b)) := by
  omega

theorem readWordAppend153 {A S : Type*} (step : A → S → S)
    (xs ys : List A) (s : S) :
    readWord151 step (xs ++ ys) s =
      readWord151 step ys (readWord151 step xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (step a s)

-- Skip contributes a model event, not a selected column. This mirrors
-- the Blaze source-boundary distinction, not its literal clock.
def skipPoint153 {V A : Type*} (p : V × List (Option A)) :
    V × List (Option A) := (p.1, none :: p.2)

theorem skipPointDistinct153 {V A : Type*} (p : V × List (Option A)) :
    p.1 = (skipPoint153 p).1 ∧ p ≠ skipPoint153 p := by
  refine ⟨rfl, ?_⟩
  intro h
  have e := congrArg (fun q : V × List (Option A) => q.2.length) h
  simp [skipPoint153] at e

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §154: exact row observation equals at-least-one plus all pair
-- exclusions. This is the local semantic premise of compact ingress;
-- source-clause ownership in both directions is independently checked.
theorem exactOnePair154 {V : Type*} (row : V → Prop) (chosen : V → Prop) :
    (∃! v, row v ∧ chosen v) ↔
      (∃ v, row v ∧ chosen v) ∧
      (∀ u v, row u → row v → chosen u → chosen v → u = v) := by
  constructor
  · rintro ⟨x, hx, unique⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    intro u v hu hv cu cv
    exact (unique u ⟨hu, cu⟩).trans (unique v ⟨hv, cv⟩).symm
  · rintro ⟨⟨x, hx⟩, pairs⟩
    exact ⟨x, hx, fun y hy => pairs y x hy.1 hx.1 hy.2 hx.2⟩

-- Source-specialized event guard: no overlap, all retired demands paid.
-- Retained coverage is computed by union then restriction, not by a
-- quotient of original selected IDs.
theorem eventCommit154 {Row : Type*}
    (covered added retired keep : Row → Prop)
    (disjoint : ∀ j, covered j → added j → False)
    (paid : ∀ j, retired j → covered j ∨ added j) :
    (∀ j, keep j → ((covered j ∨ added j) ∧ keep j ↔ covered j ∨ added j)) ∧
    (∀ j, retired j → covered j ∨ added j) ∧
    (∀ j, ¬ (covered j ∧ added j)) := by
  refine ⟨?_, paid, ?_⟩
  · intro j hk
    exact ⟨fun h => h.1, fun h => ⟨h, hk⟩⟩
  · intro j h
    exact disjoint j h.1 h.2

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- Actual §155 tape cell: a trit digit is reject, write zero, write one.
def encodeCell155 : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def decodeCell155 : Nat → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

def packCell155 (zero one : Option Bool) : Nat :=
  encodeCell155 zero + 3 * encodeCell155 one

def readCell155 (flag : Nat) (old : Bool) : Option Bool :=
  decodeCell155 ((if old then flag / 3 else flag) % 3)

theorem packedCellExact155 (zero one : Option Bool) (old : Bool) :
    readCell155 (packCell155 zero one) old = if old then one else zero := by
  cases zero with
  | none =>
    cases one with
    | none => cases old <;> decide
    | some b => cases b <;> cases old <;> decide
  | some a =>
    cases one with
    | none => cases a <;> cases old <;> decide
    | some b => cases a <;> cases b <;> cases old <;> decide

-- A cached empty suffix is reusable only for the same original stage
-- and future incidence, with agreement on every live row.
theorem deadSuffixReuse155 {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (scope : ∀ j v, future v → Inc j v → live j)
    (a b : Row → Prop) (same : ∀ j, live j → (a j ↔ b j))
    (dead : ¬ ∃ x, FrontierAccept Inc live future a x) :
    ¬ ∃ x, FrontierAccept Inc live future b x := by
  rintro ⟨x, hx⟩
  exact dead ⟨x, (frontierContinuation_iff Inc live future scope a b same x).2 hx⟩

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §156: original row identities are never quotiented by physical storage.
-- Slots may be reused only on disjoint closed owner-stage lifetimes.
def slotObservation156 {Row Slot : Type*} (live : Row → Prop)
    (slot : Row → Slot) (covered : Row → Prop) (k : Slot) : Prop :=
  ∃ r, live r ∧ slot r = k ∧ covered r

theorem slotDecode156 {Row Slot : Type*} (live : Row → Prop)
    (slot : Row → Slot) (covered : Row → Prop)
    (inj : ∀ r s, live r → live s → slot r = slot s → r = s)
    (r : Row) (hr : live r) :
    slotObservation156 live slot covered (slot r) ↔ covered r := by
  constructor
  · rintro ⟨s, hs, eq, hc⟩
    have h := inj s r hs hr eq
    exact h ▸ hc
  · intro hc
    exact ⟨r, hr, rfl, hc⟩

-- Copying the physical bank needs no slot permutation: continuing rows
-- retain their slot; retired and not-yet-born rows have zero coverage.
theorem slotCopy156 {Row Slot : Type*} (old next : Row → Prop)
    (slot : Row → Slot) (covered : Row → Prop)
    (scope : ∀ r, covered r → old r ∧ next r) (k : Slot) :
    slotObservation156 old slot covered k ↔
      slotObservation156 next slot covered k := by
  constructor
  · rintro ⟨r, _, hk, hc⟩
    exact ⟨r, (scope r hc).2, hk, hc⟩
  · rintro ⟨r, _, hk, hc⟩
    exact ⟨r, (scope r hc).1, hk, hc⟩

-- Slot equality is sufficient for the same-stage witness consumer only;
-- it is not equality of incoming original source histories.
theorem slotDeadReuse156 {Row Var Slot : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (slot : Row → Slot) (a b : Row → Prop)
    (inj : ∀ r s, live r → live s → slot r = slot s → r = s)
    (scope : ∀ j v, future v → Inc j v → live j)
    (same : ∀ k, slotObservation156 live slot a k ↔
      slotObservation156 live slot b k)
    (dead : ¬ ∃ x, FrontierAccept Inc live future a x) :
    ¬ ∃ x, FrontierAccept Inc live future b x := by
  apply deadSuffixReuse155 Inc live future scope a b
  · intro r hr
    exact (slotDecode156 live slot a inj r hr).symm.trans
      ((same (slot r)).trans (slotDecode156 live slot b inj r hr))
  · exact dead

-- The inactive default trit is literally reject on old one, zero on old zero.
theorem inactiveCell156 :
    readCell155 1 false = some false ∧ readCell155 1 true = none := by
  decide

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- The original future support may contain not-yet-born rows. The
-- physical active fibre need not contain them; both entry valuations
-- are zero off that fibre. Extend equality before using §155.
theorem slotDeadReuseFuture156 {Row Var Slot : Type*}
    (Inc : Row → Var → Prop) (active relevant : Row → Prop)
    (future : Var → Prop) (slot : Row → Slot) (a b : Row → Prop)
    (inj : ∀ r s, active r → active s → slot r = slot s → r = s)
    (scope : ∀ j v, future v → Inc j v → relevant j)
    (off : ∀ r, ¬ active r → ¬ a r ∧ ¬ b r)
    (same : ∀ k, slotObservation156 active slot a k ↔
      slotObservation156 active slot b k)
    (dead : ¬ ∃ x, FrontierAccept Inc relevant future a x) :
    ¬ ∃ x, FrontierAccept Inc relevant future b x := by
  classical
  apply deadSuffixReuse155 Inc relevant future scope a b
  · intro r _
    by_cases hr : active r
    · exact (slotDecode156 active slot a inj r hr).symm.trans
        ((same (slot r)).trans (slotDecode156 active slot b inj r hr))
    · exact ⟨fun ha => False.elim ((off r hr).1 ha),
        fun hb => False.elim ((off r hr).2 hb)⟩
  · exact dead

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §157: the actual original suffix determines the entire live coverage.
-- This is a language obstruction, NOT a lower bound on finding one witness.
theorem frontierSuffixDetermines157 {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (covered : Row → Prop) (x : Var → Prop)
    (h : FrontierAccept Inc live future covered x)
    (r : Row) (hr : live r) :
    covered r ↔ ¬ ∃ v, Inc r v ∧ x v := by
  classical
  constructor
  · intro hc
    rintro ⟨v, hi, hv⟩
    exact (h.1 v hv).2 r hi hc
  · intro hn
    by_contra hc
    obtain ⟨v, hv, _⟩ := h.2 r ⟨hr, hc⟩
    exact hn ⟨v, hv⟩

theorem commonSuffixCoverage157 {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (a b : Row → Prop) (x : Var → Prop)
    (ha : FrontierAccept Inc live future a x)
    (hb : FrontierAccept Inc live future b x) :
    ∀ r, live r → (a r ↔ b r) := by
  intro r hr
  exact (frontierSuffixDetermines157 Inc live future a x ha r hr).trans
    (frontierSuffixDetermines157 Inc live future b x hb r hr).symm

theorem inhabitedLanguageRigid157 {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (a b : Row → Prop)
    (same : ∀ x, FrontierAccept Inc live future a x ↔
      FrontierAccept Inc live future b x)
    (inhabited : ∃ x, FrontierAccept Inc live future a x) :
    ∀ r, live r → (a r ↔ b r) := by
  obtain ⟨x, hx⟩ := inhabited
  exact commonSuffixCoverage157 Inc live future a b x hx ((same x).1 hx)

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §158: complementary integer rows, not modular equality of mass.
def edgePaid158 (p c : Bool) : Prop :=
  ((if !p then 0 else 1 : Nat) + (if c then 0 else 1) = 1) ∧
  ((if !p then 1 else 0 : Nat) + (if c then 1 else 0) = 1)

theorem edgePaid_iff158 (p c : Bool) : edgePaid158 p c ↔ p = c := by
  cases p <;> cases c <;> decide

-- A completed independent component cannot make an empty independent
-- suffix inhabited. No assertion about a shared-boundary residual.
theorem independentRetirement158 {A B : Type*} (P : A → Prop) (Q : B → Prop)
    (empty : ¬ ∃ b, Q b) : ¬ ∃ a b, P a ∧ Q b := by
  rintro ⟨a, b, ha, hb⟩
  exact empty ⟨b, hb⟩

theorem independentJoin158 {A B : Type*} (P : A → Prop) (Q : B → Prop) :
    (∃ a b, P a ∧ Q b) ↔ (∃ a, P a) ∧ (∃ b, Q b) := by
  constructor
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a, b, ha, hb⟩

-- Query of original one-based rank r is first zero at its own sweep.
-- Binary decrement implementation still requires the literal refinement.
theorem firstZero158 (r i : Nat) (pos : 0 < i) :
    (r - i = 0 ∧ r - (i-1) ≠ 0) ↔ i = r := by
  omega

theorem publicationCubic158 (n A m F T : Nat) (hn : 0 < n)
    (ha : A ≤ 10*n) (hm : m ≤ n) (hf : F ≤ 128*n^2)
    (ht : T ≤ (5*A+2*m+8)*F) : T ≤ 7680*n^3 := by
  have h : 5*A+2*m+8 ≤ 60*n := by omega
  calc
    T ≤ (5*A+2*m+8)*F := ht
    _ ≤ (60*n)*(128*n^2) := Nat.mul_le_mul h hf
    _ = 7680*n^3 := by ring

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §159: the sparse active set is the same original residual before and
-- after a committed cover choice, not a projected approximation.
theorem eligibleAfter159 {Row Var : Type*} (Inc : Row → Var → Prop)
    (future : Var → Prop) (covered : Row → Prop) (v u : Var) :
    FrontierEligible Inc future (fun r => covered r ∨ Inc r v) u ↔
      FrontierEligible Inc future covered u ∧
      (∀ r, Inc r u → ¬ Inc r v) := by
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨⟨hf, fun r hr hc => h r hr (Or.inl hc)⟩,
      fun r hr hv => h r hr (Or.inr hv)⟩
  · rintro ⟨⟨hf, hc⟩, hv⟩
    refine ⟨hf, ?_⟩
    intro r hr h
    exact h.elim (hc r hr) (hv r hr)

-- Partition the old incidence posting into retained and retired IDs.
-- The exact inverse uses the same retired IDs once, not an estimate.
theorem degreePartition159 {V : Type*} [DecidableEq V]
    (A : Finset V) (p : V → Prop) [DecidablePred p] :
    (A.filter p).card + (A.filter (fun v => ¬ p v)).card = A.card := by
  have hd : Disjoint (A.filter p) (A.filter (fun v => ¬ p v)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hv).2
  have hu : A.filter p ∪ A.filter (fun v => ¬ p v) = A := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : p v <;> simp [h]
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem degreeUndo159 (old remaining retired : Nat)
    (partition : remaining + retired = old) :
    old - retired = remaining ∧ remaining + retired = old := by
  omega

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §160: original-column conflict receipts, using the existing full
-- FrontierAccept carrier (all rows live, all columns future, no prefix).
def CoreDead160 {Row Var : Type*} (Inc : Row → Var → Prop)
    (core : Var → Prop) : Prop :=
  ¬ ∃ x, FrontierAccept Inc (fun _ => True) (fun _ => True)
      (fun _ => False) x ∧ (∀ v, core v → x v)

theorem coreMonotone160 {Row Var : Type*} (Inc : Row → Var → Prop)
    (a b : Var → Prop) (h : CoreDead160 Inc a)
    (sub : ∀ v, a v → b v) : CoreDead160 Inc b := by
  rintro ⟨x, hx, hb⟩
  exact h ⟨x, hx, fun v hv => hb v (sub v hv)⟩

-- A blocked alternative and its selected blocker cannot coexist in
-- any original complete cover (uniqueness at the shared original row).
theorem incompatibleColumns160 {Row Var : Type*} (Inc : Row → Var → Prop)
    (v b : Var) (different : v ≠ b) (s : Row)
    (iv : Inc s v) (ib : Inc s b) :
    CoreDead160 Inc (fun u => u = v ∨ u = b) := by
  rintro ⟨x, hx, hc⟩
  obtain ⟨w, _, unique⟩ := hx.2 s ⟨trivial, fun h => h⟩
  have hv : v = w := unique v ⟨iv, hc v (Or.inl rfl)⟩
  have hb : b = w := unique b ⟨ib, hc b (Or.inr rfl)⟩
  exact different (hv.trans hb.symm)

-- Resolve the complete original row, not merely the eligible subset.
-- Inactive alternatives use incompatibleColumns160; active alternatives
-- use child cores lifted by coreMonotone160 after removing the branch ID.
theorem coreRowResolve160 {Row Var : Type*} (Inc : Row → Var → Prop)
    (r : Row) (core : Var → Prop)
    (dead : ∀ v, Inc r v → CoreDead160 Inc (fun u => core u ∨ u = v)) :
    CoreDead160 Inc core := by
  rintro ⟨x, hx, hc⟩
  obtain ⟨v, hv, _⟩ := hx.2 r ⟨trivial, fun h => h⟩
  apply dead v hv.1
  refine ⟨x, hx, ?_⟩
  intro u hu
  rcases hu with h | h
  · exact hc u h
  · subst u
    exact hv.2

theorem zeroDegreeBlockers160 {Row Var : Type*} (Inc : Row → Var → Prop)
    (r : Row) (core : Var → Prop)
    (blocked : ∀ v, Inc r v → ∃ b s, core b ∧ v ≠ b ∧ Inc s v ∧ Inc s b) :
    CoreDead160 Inc core := by
  apply coreRowResolve160 Inc r core
  intro v hv
  obtain ⟨b, s, hb, ne, iv, ib⟩ := blocked v hv
  apply coreMonotone160 Inc (fun u => u = v ∨ u = b)
    (fun u => core u ∨ u = v) (incompatibleColumns160 Inc v b ne s iv ib)
  intro u hu
  rcases hu with h | h
  · exact Or.inr h
  · subst u
    exact Or.inl hb

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §161. Actual residual row with exactly two eligible alternatives.
theorem residualPairOpposite161 {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (covered : Row → Prop) (x : Var → Prop)
    (h : FrontierAccept Inc live future covered x)
    (r : Row) (u v : Var) (hr : live r ∧ ¬ covered r)
    (ne : u ≠ v) (iu : Inc r u) (iv : Inc r v)
    (pair : ∀ w, Inc r w → FrontierEligible Inc future covered w →
      w = u ∨ w = v) :
    x u ↔ ¬ x v := by
  obtain ⟨w, hw, unique⟩ := h.2 r hr
  constructor
  · intro hu hv
    exact ne ((unique u ⟨iu, hu⟩).trans (unique v ⟨iv, hv⟩).symm)
  · intro hv
    rcases pair w hw.1 (h.1 w hw.2) with hwu | hwv
    · exact hwu ▸ hw.2
    · exact False.elim (hv (hwv ▸ hw.2))

-- Path parity is an original residual relation. No assumed independent
-- Boolean freedom across other rows, and no field-to-Boolean promotion.
inductive PhasePath161 {V : Type*} (edge : V → V → Prop) :
    V → V → Bool → Prop where
  nil (u : V) : PhasePath161 edge u u false
  step {u v w : V} {p : Bool} :
    PhasePath161 edge u v p → edge v w → PhasePath161 edge u w (!p)

theorem phasePathSound161 {V : Type*} (edge : V → V → Prop)
    (x : V → Prop) (opp : ∀ u v, edge u v → (x v ↔ ¬ x u))
    {u v : V} {p : Bool} (path : PhasePath161 edge u v p) :
    x v ↔ (if p then ¬ x u else x u) := by
  classical
  induction path with
  | nil u => simp
  | @step u v w p path hEdge ih =>
    have he := opp v w hEdge
    cases p <;> simp at ih ⊢ <;> tauto

theorem oddPhaseImpossible161 {V : Type*} (edge : V → V → Prop)
    (x : V → Prop) (opp : ∀ u v, edge u v → (x v ↔ ¬ x u))
    (u : V) (cycle : PhasePath161 edge u u true) : False := by
  have h : x u ↔ ¬ x u := by
    simpa using phasePathSound161 edge x opp cycle
  by_cases hx : x u
  · exact (h.mp hx) hx
  · exact hx (h.mpr hx)

theorem phaseOverlapImpossible161 {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (covered : Row → Prop) (x : Var → Prop)
    (h : FrontierAccept Inc live future covered x)
    (r : Row) (hr : live r ∧ ¬ covered r)
    (u v : Var) (ne : u ≠ v) (iu : Inc r u) (iv : Inc r v)
    (hu : x u) (hv : x v) : False := by
  obtain ⟨w, _, unique⟩ := h.2 r hr
  exact ne ((unique u ⟨iu, hu⟩).trans (unique v ⟨iv, hv⟩).symm)

end PNPBooleanSeparator


namespace PNPBooleanSeparator
open scoped BigOperators

-- §162: original integer crossing contributions, not field marginals.
-- Each group contributes the cardinality of its entire selected phase.
theorem phaseRowContribution162 {V : Type*} [DecidableEq V]
    (a b row : Finset V) (h : Disjoint a b) :
    ((a ∪ b) ∩ row).card = (a ∩ row).card + (b ∩ row).card := by
  have eq : (a ∪ b) ∩ row = (a ∩ row) ∪ (b ∩ row) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [eq]
  exact Finset.card_union_of_disjoint (h.mono Finset.inter_subset_left Finset.inter_subset_left)


theorem rowCandidateBounds162 (a rest lo hi : Nat)
    (exactRow : a + rest = 1) (lower : lo ≤ rest) (upper : rest ≤ hi) :
    lo + a ≤ 1 ∧ 1 ≤ hi + a := by omega

theorem rowContributionOver162 (a rest : Nat)
    (over : 1 < a) : a + rest ≠ 1 := by omega

theorem rowFilterPreserves162 {G : Type*} (domain : G → Bool → Prop)
    (z : G → Bool) (holds : ∀ g, domain g (z g))
    (contribution rest lo hi : G → Nat)
    (row : ∀ g, contribution g + rest g = 1)
    (lower : ∀ g, lo g ≤ rest g) (upper : ∀ g, rest g ≤ hi g) :
    ∀ g, domain g (z g) ∧ contribution g ≤ 1 ∧
      lo g + contribution g ≤ 1 ∧ 1 ≤ hi g + contribution g := by
  intro g
  have h := rowCandidateBounds162 (contribution g) (rest g) (lo g) (hi g)
    (row g) (lower g) (upper g)
  exact ⟨holds g, by have hrow := row g; omega, h.1, h.2⟩

theorem rowOneAttainable162 (forced optional : Nat)
    (lo : forced ≤ 1) (hi : 1 ≤ forced + optional) :
    forced = 1 ∨ (forced = 0 ∧ 0 < optional) := by omega

end PNPBooleanSeparator

namespace PNPBooleanSeparator

-- §163: a newly unit original row forces its sole eligible column in
-- every complete residual witness. This is not a productive-search oracle.
theorem dirtyUnitForced163 {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (covered : Row → Prop) (x : Var → Prop)
    (h : FrontierAccept Inc live future covered x)
    (r : Row) (v : Var) (hr : live r ∧ ¬ covered r)
    (sole : ∀ u, Inc r u → FrontierEligible Inc future covered u → u = v) :
    x v := by
  obtain ⟨u, hu, _⟩ := h.2 r hr
  exact sole u hu.1 (h.1 u hu.2) ▸ hu.2

theorem dirtyZeroImpossible163 {Row Var : Type*}
    (Inc : Row → Var → Prop) (live : Row → Prop) (future : Var → Prop)
    (covered : Row → Prop) (x : Var → Prop)
    (h : FrontierAccept Inc live future covered x)
    (r : Row) (hr : live r ∧ ¬ covered r)
    (zero : ∀ u, Inc r u → ¬ FrontierEligible Inc future covered u) : False := by
  obtain ⟨u, hu, _⟩ := h.2 r hr
  exact zero u hu.1 (h.1 u hu.2)

-- If an old incidence posting has not lost an eligible original ID,
-- its degree cannot change. Retired postings remain source-owned.
theorem unchangedPosting163 {V : Type*} [DecidableEq V]
    (posting before after : Finset V)
    (same : ∀ v, v ∈ posting → (v ∈ before ↔ v ∈ after)) :
    posting ∩ before = posting ∩ after := by
  ext v
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hp,hb⟩
    exact ⟨hp,(same v hp).mp hb⟩
  · rintro ⟨hp,ha⟩
    exact ⟨hp,(same v hp).mpr ha⟩

theorem dirtyDegreeCannotRise163 (old new removed : Nat)
    (partition : new + removed = old) : new ≤ old := by omega

theorem newlyUnitOrZero163 (old new removed : Nat)
    (partition : new + removed = old) (previous : 1 < old) (now : new ≤ 1) :
    0 < removed := by omega

-- Numerical endpoint pair: parent writes complement of required bit,
-- child writes actual supplied bit. Nonincident owner contributes zero.
def parentPair163 (p : Bool) : Bool × Bool := (p, !p)
def childPair163 (c : Bool) : Bool × Bool := (!c, c)

theorem complementaryPairs163 (p c : Bool) :
    ((parentPair163 p).1 ≠ (childPair163 c).1 ∧
      (parentPair163 p).2 ≠ (childPair163 c).2) ↔ p = c := by
  cases p <;> cases c <;> decide

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §164. Every retained constraint is relative to the ORIGINAL complete
-- witness and the selected source prefix, not to an arbitrary chart.
def ScopedFact164 {V : Type*} (witness : (V → Prop) → Prop)
    (scope : V → Prop) (fact : (V → Prop) → Prop) : Prop :=
  ∀ x, witness x → (∀ v, scope v → x v) → fact x

theorem scopeExtend164 {V : Type*} (witness : (V → Prop) → Prop)
    (a b : V → Prop) (fact : (V → Prop) → Prop)
    (h : ScopedFact164 witness a fact) (sub : ∀ v, a v → b v) :
    ScopedFact164 witness b fact := by
  intro x hx hb
  exact h x hx (fun v hv => hb v (sub v hv))

-- On rollback, the retained owner prefix must still contain the
-- original support of the deduction. A descendant-only fact cannot
-- simply be asserted at its ancestor.
theorem supportedRollback164 {V : Type*} (witness : (V → Prop) → Prop)
    (support restored : V → Prop) (fact : (V → Prop) → Prop)
    (h : ScopedFact164 witness support fact)
    (retained : ∀ v, support v → restored v) :
    ScopedFact164 witness restored fact :=
  scopeExtend164 witness support restored fact h retained

theorem exclusiveOwner164 {Row Var : Type*}
    (Inc : Row → Var → Prop) (x : Var → Prop)
    (h : FrontierAccept Inc (fun _ => True) (fun _ => True) (fun _ => False) x)
    (r : Row) (owner : Var → Prop) (ownerExact : ∀ v, Inc r v ↔ owner v) :
    ∃! v, owner v ∧ x v := by
  obtain ⟨v,hv,uniq⟩ := h.2 r ⟨trivial, fun h => h⟩
  refine ⟨v, ⟨(ownerExact v).mp hv.1, hv.2⟩, ?_⟩
  intro u hu
  exact uniq u ⟨(ownerExact u).mpr hu.1,hu.2⟩

-- Dense bank: forbid overlap and keep the union. At the final owner,
-- additionally require every original row paid; the live bank empties.
def denseStep164 (last old bit : Bool) : Option Bool :=
  if old && bit then none
  else if last then (if old || bit then some false else none)
  else some (old || bit)

theorem denseStepRetained164 (old bit : Bool) :
    denseStep164 false old bit = some (old || bit) ↔ ¬ (old = true ∧ bit = true) := by
  cases old <;> cases bit <;> decide

theorem denseStepFinal164 (old bit : Bool) :
    denseStep164 true old bit = some false ↔ old ≠ bit := by
  cases old <;> cases bit <;> decide

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §164 indexed minimum: once the complete set of degree-at-most-two
-- rows is represented, the minimum on that index is a global minimum.
-- The concrete dirty queue and signed trail establish index coverage.
theorem indexedSmallMinimum164 {R : Type*}
    (live indexed : R → Prop) (degree priority : R → Nat)
    (r : R) (small : degree r ≤ 2)
    (complete : ∀ j, live j → degree j ≤ 2 → indexed j)
    (minimum : ∀ j, live j → indexed j →
      degree r < degree j ∨
        (degree r = degree j ∧ priority r ≤ priority j)) :
    ∀ j, live j → degree r < degree j ∨
      (degree r = degree j ∧ priority r ≤ priority j) := by
  intro j hj
  by_cases h : degree j ≤ 2
  · exact minimum j hj (complete j hj h)
  · exact Or.inl (by omega)

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- §164 actual dense global bank: the row at address 1+r travels to
-- its column datum at a+1+r and back. Each sweep advances one bank cell.
def denseTrialClock164 (R a : Nat) : Nat :=
  (a + 1) + R * (2*a + 1) + (a + R + 1)

def denseRollbackClock164 (R a : Nat) : Nat :=
  a + R * (2*a + 1) + (a + R + 1)

theorem denseTrialClockFormula164 (R a : Nat) :
    denseTrialClock164 R a = 2*(R+1)*(a+1) := by
  unfold denseTrialClock164
  ring

theorem denseRollbackClockFormula164 (R a : Nat) :
    denseRollbackClock164 R a + 1 = denseTrialClock164 R a := by
  unfold denseTrialClock164 denseRollbackClock164
  omega

theorem denseTrialClockBound164 (R a B : Nat) (h : a ≤ B) :
    denseTrialClock164 R a ≤ 2*(R+1)*(B+1) := by
  rw [denseTrialClockFormula164]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)

-- Conditional aggregate: once the actual trial/rollback addresses have
-- been derived from a full tape run, their cost is bounded by event
-- count times maximum tape span. Navigation has its own physical bill.
theorem denseTrialLedger164 (R B : Nat) (addresses : List Nat)
    (h : ∀ a ∈ addresses, a ≤ B) :
    (addresses.map (denseTrialClock164 R)).sum ≤
      addresses.length * (2*(R+1)*(B+1)) := by
  induction addresses with
  | nil => simp
  | cons a as ih =>
    have ha := denseTrialClockBound164 R a B (h a (by simp))
    have hs := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- Actual early root guard: keep the same original incidence and
-- alternative ordinal. Only the false root phase gets flag zero.
def denseRootGuard164 (rootValue last old bit : Bool) : Option Bool :=
  if rootValue then denseStep164 last old bit else none

theorem denseRootGuardPreserves164 (b last old bit : Bool)
    (pin : ((parentPair163 true).1 ≠ (childPair163 b).1 ∧
      (parentPair163 true).2 ≠ (childPair163 b).2)) :
    denseRootGuard164 b last old bit = denseStep164 last old bit := by
  have h := (complementaryPairs163 true b).mp pin
  subst b
  rfl

theorem denseRootGuardRejects164 (last old bit : Bool) :
    denseRootGuard164 false last old bit = none := rfl

-- For the right-associated conjunction family, the original root
-- guard propagates true down the preorder syntax. On the successful
-- no-backtracking route all preceding local alternatives are tried:
-- four per AND, two per occurrence, two per shared variable, one pin.
-- This arithmetic is NOT an arbitrary-source acquisition bound.
theorem guardedConjunctionTrials164 (n : Nat) (h : 1 ≤ n) :
    4*(n-1) + 2*n + 2*n + 1 = 8*n-3 := by omega

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- Same four local truth-table cases as the actual original pair guard.
theorem oppositePairGuard164 (a b : Bool) (h : b = !a) :
    a ≠ b ∧ (a && b) = false ∧ (a || b) = true := by
  cases a <;> cases b <;> simp_all

-- The signed order is on original Boolean output, not a witness count.
def signedLe164 (s a b : Bool) : Prop :=
  if s then a = true → b = true else b = true → a = true

theorem signedNot164 (s a b : Bool)
    (h : signedLe164 (!s) a b) : signedLe164 s (!a) (!b) := by
  cases s <;> cases a <;> cases b <;> simp_all [signedLe164]

theorem signedAnd164 (s a b c d : Bool)
    (h : signedLe164 s a b) (k : signedLe164 s c d) :
    signedLe164 s (a && c) (b && d) := by
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [signedLe164]

theorem signedOr164 (s a b c d : Bool)
    (h : signedLe164 s a b) (k : signedLe164 s c d) :
    signedLe164 s (a || c) (b || d) := by
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [signedLe164]

-- Exact signed tree induction lives in Agda's original Cook owner.
-- Here the remaining physical acquisition envelope uses the actual
-- mixed-variable search tree, not the number of original occurrences.
theorem binaryNodeBudget164 (m : Nat) :
    2^m + (2^m-1) = 2^(m+1)-1 := by
  have hp : 0 < (2:Nat)^m := by positivity
  rw [pow_succ]
  omega

theorem polaritySweepEnvelope164 (N O U J B : Nat) :
    (2*N + 2*U + 4*O + 2*J + 12)*(B+1) ≤
      12*(N+U+O+J+1)*(B+1) := by
  apply Nat.mul_le_mul_right
  omega

end PNPBooleanSeparator


namespace PNPBooleanSeparator

-- The raw mask pass recognizes either neutral-right wrapper without
-- changing original gate/occurrence identities.
def neutralRight164 (kind x : Bool) : Bool :=
  if kind then x || false else x && true

theorem neutralRightExact164 (kind x : Bool) :
    neutralRight164 kind x = x := by
  cases kind <;> cases x <;> rfl

theorem maskedPairGuard164 (kind a : Bool) :
    a ≠ neutralRight164 kind (!a) ∧
    (a && neutralRight164 kind (!a)) = false ∧
    (a || neutralRight164 kind (!a)) = true := by
  rw [neutralRightExact164]
  exact oppositePairGuard164 a (!a) rfl

-- The mathematical partial-probe transaction commits the meet only
-- for a wholly compatible candidate. Any incompatible original row
-- justifies stopping without inspecting later rows.
def probeRow164 (r : Bool × Bool × Bool) : Bool :=
  r.1 && !(r.2.1 && r.2.2)

def probeMeet164 (old candidate : List Bool) (ok : Bool) : List Bool :=
  if ok then List.zipWith (fun a b => a && b) old candidate else old

theorem probeRejectPrefix164 (pre post : List (Bool × Bool × Bool))
    (r : Bool × Bool × Bool) (h : probeRow164 r = false) :
    (pre ++ r :: post).all probeRow164 = false := by
  simp [List.all_append,h]

theorem probeRejectedMeetUnchanged164 (old candidate : List Bool) :
    probeMeet164 old candidate false = old := rfl

-- Exact literal probe lengths: j rows precede the first incompatible
-- row, k follow it, and the alternative header is at address a.
-- Row trips omitted by early abort cost 2*(a+1) each. The two turns
-- around the bank-end sentinel are omitted even when k=0.
def partialFullClock164 (R a : Nat) : Nat := 2*(R+1)*(a+2)
def partialAbortClock164 (j k a : Nat) : Nat :=
  2*(j+1)*(a+2) + 2*(a+1) + 2*k

theorem partialAbortSaving164 (j k a : Nat) :
    partialAbortClock164 j k a + 2*k*(a+1)+2 =
      partialFullClock164 (j+1+k) a := by
  unfold partialAbortClock164 partialFullClock164
  ring

theorem partialAbortStrict164 (j k a : Nat) :
    partialAbortClock164 j k a <
      partialFullClock164 (j+1+k) a := by
  have h := partialAbortSaving164 j k a
  omega

end PNPBooleanSeparator
