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

def balanced (x : ℤ) : ℤ := (x+1)%3-1
def negative (x : ℤ) : ℤ := support x - positive x
def vacancy (x : ℤ) : ℤ := 1 - support x

theorem packedAdd (x y : ℤ) (hx : Trit x) (hy : Trit y) :
    (positive x*vacancy y + vacancy x*positive y + negative x*negative y) -
    (negative x*vacancy y + vacancy x*negative y + positive x*positive y) =
    balanced (x+y) := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    norm_num [positive, support, negative, vacancy, balanced, hx, hy]

theorem packedMul (x y : ℤ) (hx : Trit x) (hy : Trit y) :
    (positive x*positive y + negative x*negative y) -
    (positive x*negative y + negative x*positive y) = balanced (x*y) := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    norm_num [positive, support, negative, balanced, hx, hy]

-- Proof-only residue materialization; the device tracks its nonzero bit.
def bitValue : List ℤ → ℤ
  | [] => 0
  | t::ts => t + 2*bitValue ts

def carryScan (c : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,c)
  | t::ts =>
    let p := carryScan ((c+t)/2) ts
    ((c+t)%2 + 2*p.1, p.2)

theorem carryScanInvariant (xs : List ℤ) (c : ℤ) :
    c + bitValue xs = (carryScan c xs).1 + (2:ℤ)^xs.length*(carryScan c xs).2 := by
  induction xs generalizing c with
  | nil => simp [bitValue, carryScan]
  | cons t ts ih =>
    simp only [bitValue, carryScan, List.length_cons, pow_succ]
    calc
      c + (t + 2*bitValue ts) = (c+t)%2 + 2*((c+t)/2 + bitValue ts) := by omega
      _ = _ := by rw [ih ((c+t)/2)]; ring

theorem carryRemainderBounds (xs : List ℤ) (c : ℤ) :
    0 ≤ (carryScan c xs).1 ∧ (carryScan c xs).1 < (2:ℤ)^xs.length := by
  induction xs generalizing c with
  | nil => simp [carryScan]
  | cons t ts ih =>
    have h := ih ((c+t)/2)
    simp only [carryScan, List.length_cons, pow_succ]
    omega

theorem carryNegative (P R c : ℤ) (hP : 0 < P) (hR : 0 ≤ R) (hRP : R < P) :
    R + P*c < 0 ↔ c < 0 := by
  constructor
  · intro h
    by_contra hn
    have hn' : 0 ≤ c := by omega
    have hm := mul_nonneg (le_of_lt hP) hn'
    omega
  · intro h
    have hc : c ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hc (le_of_lt hP)
    linarith

theorem carryZero (P R c : ℤ) (hP : 0 < P) (hR : 0 ≤ R) (hRP : R < P) :
    R + P*c = 0 ↔ c = 0 ∧ R = 0 := by
  constructor
  · intro h
    have hn : ¬ c < 0 := by
      intro hc
      have hh := (carryNegative P R c hP hR hRP).2 hc
      omega
    have hp : ¬ 0 < c := by
      intro hc
      have hc' : 1 ≤ c := by omega
      have hm := mul_le_mul_of_nonneg_left hc' (le_of_lt hP)
      linarith
    have hc : c = 0 := by omega
    exact ⟨hc, by simpa [hc] using h⟩
  · rintro ⟨rfl,rfl⟩
    simp



-- Integer path extension, not carryless F3 arithmetic.
theorem radixCross {R : Type*} [CommRing R] (a b c d p q : R) :
    (a+p*b)*(c+q*d) = a*c+q*(a*d)+p*(b*c)+(p*q)*(b*d) := by ring

theorem radixSquare {R : Type*} [CommRing R] (a b p : R) :
    (a+p*b)^2 = a^2+2*p*(a*b)+p^2*b^2 := by ring

-- Most-significant nonzero digit determines the sign under the
-- explicit lower-tail bound. Reflect the whole digit path to get abs.
theorem leadingPositive (p tail : ℤ) (h : -p < tail) :
    0 < p+tail := by omega
theorem leadingNegative (p tail : ℤ) (h : tail < p) :
    -p+tail < 0 := by omega

theorem quadraticThirdDifference {R : Type*} [CommRing R] (c a b : R) :
    (c+a*3+b*3^2)-3*(c+a*2+b*2^2)+3*(c+a+b)-c = 0 := by ring

theorem fixtureNotQuadratic (c a b : ℚ)
    (h0 : c = 0) (h1 : c+a+b = 2)
    (h2 : c+2*a+4*b = 9) (h3 : c+3*a+9*b = 0) : False := by linarith

-- Shape only, not the source fixture: 0,3,4,3.
theorem pathShape : (0:ℕ) * (4-0) < 1 * (4-1) ∧
    (1:ℕ)*(4-1) < 2*(4-2) ∧ (3:ℕ)*(4-3) < 2*(4-2) := by decide



-- Least significant digit first. Prove the exact lower-tail bound
-- used by the leading support/sign masks, for every finite depth.
def radixValue : List ℤ → ℤ
  | [] => 0
  | d::ds => d+3*radixValue ds

theorem radixTailBound (xs : List ℤ)
    (h : ∀ d ∈ xs, -1 ≤ d ∧ d ≤ 1) :
    -(3:ℤ)^xs.length+1 ≤ 2*radixValue xs ∧
    2*radixValue xs ≤ (3:ℤ)^xs.length-1 := by
  induction xs with
  | nil => simp [radixValue]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    simp only [radixValue, List.length_cons, pow_succ]
    omega

theorem radixLeadingSign (xs : List ℤ)
    (h : ∀ d ∈ xs, -1 ≤ d ∧ d ≤ 1) :
    0 < (3:ℤ)^xs.length+radixValue xs ∧
    -(3:ℤ)^xs.length+radixValue xs < 0 := by
  have hb := radixTailBound xs h
  have hp : 0 < (3:ℤ)^xs.length := by positivity
  omega

-- Exact bucket, NOT a real mixture or a trained source result.
def fixtureBucket (low high : ℤ) : Option ℤ :=
  if low=0 ∧ high=0 then some 0 else
  if low=1 ∧ high=0 then some 2 else
  if low= -1 ∧ high=1 then some 9 else
  if low=0 ∧ high=1 then some 0 else none

theorem fixtureTwoMaskReadout (low high : ℤ) (h : Trit low) (k : Trit high)
    (v : ℤ) (hv : fixtureBucket low high = some v) :
    v = 2*(if low=1 ∧ high=0 then 1 else 0) +
        9*(if low= -1 ∧ high=1 then 1 else 0) := by
  rcases h with h|h|h <;> rcases k with k|k|k <;>
    subst low <;> subst high <;> norm_num [fixtureBucket] at hv ⊢ <;> omega

-- Native learning uses ordinary F3 linear constraints on a declared
-- sparse monomial feature carrier, not a full truth table. The row
-- elimination and prediction payment are independent of the neural source.
section NativeLearning
variable {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]

theorem learnerElimination (L : M →ₗ[ZMod 3] ZMod 3)
    (q r : M) (a y : ZMod 3) (hy : L r = y) :
    L (q - a • r) = L q - a * y := by
  simp [map_sub, map_smul, hy, smul_eq_mul]

theorem learnerPaidResidual (L : M →ₗ[ZMod 3] ZMod 3)
    (q r : M) (a y p : ZMod 3)
    (hy : L r = y) (hp : L (q - a • r) = p) :
    L q = p + a * y := by
  rw [learnerElimination L q r a y hy] at hp
  rw [← hp]
  ring

-- A genuine null direction separates completions on an unpaid query.
theorem learnerNullDirection (L D : M →ₗ[ZMod 3] ZMod 3)
    (q r : M) (hr : D r = 0) (hq : D q ≠ 0) :
    (L + D) r = L r ∧ (L + D) q ≠ L q := by
  constructor
  · simp [hr]
  · intro e
    apply hq
    have h : L q + D q = L q + 0 := by simpa using e
    exact add_left_cancel h
end NativeLearning

-- The endpoint-acquired family has a latent orientation gauge, not six
-- distinguishable task behaviours. Its coefficients are learned from the
-- declared finite endpoint bank; the following algebra is all-word.
theorem endpointGaugeStep {R : Type*} [CommRing R]
    (x s b e f g : R) (hb : b*b = 1)
    (he : e+g*b = 1) (hf : f+g = b) :
    x+b*(b*s) = x+s ∧
    e*(b*s)+f*x+g*(x+b*(b*s)) = b*(s+x) := by
  constructor
  · calc
      x+b*(b*s) = x+(b*b)*s := by ring
      _ = x+s := by rw [hb, one_mul]
  · calc
      e*(b*s)+f*x+g*(x+b*(b*s)) =
          (e+g*b)*(b*s)+(f+g)*x := by ring
      _ = b*(s+x) := by rw [he, hf, one_mul]; ring

-- A training-only endpoint filter retains exactly the joint compatible
-- family. No arbitrary completion or hidden-state target is needed.
theorem endpointFilterMembership {H O : Type*} [DecidableEq O]
    (bank : Finset H) (h : H) (predict : H → O) (target : O) :
    h ∈ bank.filter (fun c => predict c = target) ↔
    h ∈ bank ∧ predict h = target := by
  simp

-- Condition on the actual causal trits, not the entire coefficient
-- product. F and T parameters then occupy separate affine constraints.
section ConditionalEndpoint
variable {A B H X Y : Type*}
variable (F : A → X → H → Y) (T : B → H → X → Y → H)

theorem conditionalStepFactor (P : A → Prop) (Q : B → Prop)
    (K : H → Prop) (a : A) (b : B) (x : X) (h : H) :
    (P a ∧ Q b ∧ K (T b h x (F a x h))) ↔
      ∃ y z, (P a ∧ F a x h = y) ∧
        (Q b ∧ T b h x y = z) ∧ K z := by
  constructor
  · rintro ⟨ha, hb, hk⟩
    exact ⟨F a x h, T b h x (F a x h), ⟨ha, rfl⟩, ⟨hb, rfl⟩, hk⟩
  · rintro ⟨y, z, ⟨ha, hy⟩, ⟨hb, hz⟩, hk⟩
    exact ⟨ha, hb, by rw [hy, hz]; exact hk⟩

theorem conditionalStepDisjoint (a : A) (b : B) (x : X) (h : H)
    (y₁ y₂ : Y) (z₁ z₂ : H)
    (hy₁ : F a x h = y₁) (hy₂ : F a x h = y₂)
    (hz₁ : T b h x y₁ = z₁) (hz₂ : T b h x y₂ = z₂) :
    y₁ = y₂ ∧ z₁ = z₂ := by
  have hy : y₁ = y₂ := hy₁.symm.trans hy₂
  have hz₁' : T b h x y₂ = z₁ := by simpa only [hy] using hz₁
  exact ⟨hy, hz₁'.symm.trans hz₂⟩

-- Last observation is output only. Acquiring the unused next history
-- cannot add information about which parameters fit that observation.
theorem conditionalLastNoHistory (a : A) (b : B) (x : X) (h : H) (y : Y) :
    F a x h = y ↔ ∃ z, F a x h = y ∧ T b h x y = z := by
  constructor
  · intro e
    exact ⟨T b h x y, e, rfl⟩
  · rintro ⟨_, e, _⟩
    exact e
end ConditionalEndpoint

-- Network separator: once a shared causal boundary is fixed, distinct
-- original coefficient blocks are independent. This is the logical
-- factorization behind the sparse compatible-row join, not a clock bound.
theorem separatorProduct {A B S : Type*} (P : A → S → Prop)
    (Q : B → S → Prop) (s : S) :
    (∃ a b, P a s ∧ Q b s) ↔
      (∃ a, P a s) ∧ (∃ b, Q b s) := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a,b,ha,hb⟩

-- Independent future loss adds a boundary-dependent constant, so
-- minimization of a forgotten trace variable commutes with that addition.
theorem separatorMinAdd (a b c : ℕ) :
    min (a+c) (b+c) = min a b + c := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (Nat.add_le_add_right h c)]
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [min_eq_right h', min_eq_right (Nat.add_le_add_right h' c)]

-- Identical causal prefixes of a deterministic recurrence give exactly
-- the same state; intern the original prefix, not merely its output.
theorem sharedPrefixStep {H X : Type*} (step : H → X → H)
    (a b : H) (x : X) (h : a = b) : step a x = step b x := by
  rw [h]

-- Canonical ownership is a joint constraint on a single parameter;
-- contextual state is not identified by coefficient sharing.
theorem constituentJointCredit {P X Y : Type*} (K : P → X → Y)
    (a b : X) (u v : Y) (p : P) :
    (K p a = u ∧ K p b = v) ↔
      (p ∈ {q | K q a = u} ∩ {q | K q b = v}) := by
  rfl

theorem constituentCommonApplication {P X Y : Type*} (K : P → X → Y)
    (p : P) (a b : X) (ha : a = b) : K p a = K p b := by
  rw [ha]

theorem constituentSwapTransport {R : Type*} [CommSemiring R]
    (a b x y : R) : a*x+b*y = b*y+a*x := by
  exact add_comm _ _

theorem seamForcedOfNoDifference (a b : ZMod 3)
    (hp : a-b ≠ 1) (hn : a-b ≠ -1) : a=b := by
  have hz : a-b=0 := by
    have h : ∀ x : ZMod 3, x=0 ∨ x=1 ∨ x= -1 := by decide
    rcases h (a-b) with h₀ | h₁ | h₂
    · exact h₀
    · exact (hp h₁).elim
    · exact (hn h₂).elim
  exact sub_eq_zero.mp hz

-- Runtime query extension: one new deterministic output is a graph
-- extension, not a new training restriction. Iterating this step preserves
-- the original family. Existing ConsumerFibreRepairExact and
-- SemanticInterventionEquivarianceExact retain semantic authority.
theorem unlabelledQueryExtension {A Y : Type*}
    (P : A → Prop) (query : A → Y) (a : A) :
    P a ↔ ∃ y, P a ∧ query a = y := by
  constructor
  · intro ha
    exact ⟨query a, ha, rfl⟩
  · rintro ⟨_, ha, _⟩
    exact ha

theorem unlabelledQueryUnique {A Y : Type*}
    (query : A → Y) (a : A) (y z : Y)
    (hy : query a = y) (hz : query a = z) : y = z :=
  hy.symm.trans hz

-- A consumer's observed agreement is not permission to replace its
-- complete function. The opposite endpoint separates ordered comparison
-- from subtraction modulo three in the balanced residue chart.
theorem modularDifferenceNotOrderedComparison :
    ((-1 : ZMod 3) - 1) ≠ (-1 : ZMod 3) := by decide

-- The native hybrid elimination changes which coordinate is the
-- separator, not the compatible pair set. Counts at EVERY loss level
-- are preserved, so minimization and exact optimum multiplicity agree.
def coefficientTraceFibreEquiv {C Z : Type*} (valid : C → Z → Prop) :
    {p : C × Z // valid p.1 p.2} ≃ Σ z : Z, {c : C // valid c z} where
  toFun p := ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
  invFun p := ⟨(p.2.1, p.1), p.2.2⟩
  left_inv := by rintro ⟨⟨c,z⟩,h⟩; rfl
  right_inv := by rintro ⟨z,⟨c,h⟩⟩; rfl

theorem coefficientTraceLossCount {C Z : Type*} [Finite C] [Finite Z]
    (valid : C → Z → Prop) (loss : Z → ℕ) (k : ℕ) :
    Nat.card {p : C × Z // valid p.1 p.2 ∧ loss p.2 = k} =
      Nat.card (Σ z : Z, {c : C // valid c z ∧ loss z = k}) :=
  Nat.card_congr (coefficientTraceFibreEquiv (fun c z => valid c z ∧ loss z = k))

-- Exact lift of the actual selected F/T port transition. The zero route
-- is inactive, NOT an orientation-zero evaluation of a selected expert.
def taskRouteBlend (r t h : ZMod 3) : ZMod 3 :=
  r*t+(1-r*r)*h

theorem taskRouteBlendInactive (t h : ZMod 3) :
    taskRouteBlend 0 t h = h := by simp [taskRouteBlend]

theorem taskRouteBlendActive (r t h : ZMod 3) (hr : r ≠ 0) :
    taskRouteBlend r t h = r*t := by
  have hs : ∀ a : ZMod 3, a ≠ 0 → a*a=1 := by decide
  simp [taskRouteBlend, hs r hr]

theorem taskRouteBlendIrrelevantInactive (t u h : ZMod 3) :
    taskRouteBlend 0 t h = taskRouteBlend 0 u h := by
  simp [taskRouteBlend]

-- Persistent exact reset-window credit. None is a hard obstruction,
-- not zero loss or a missing observation. Natural numbers are objective
-- metadata, not learned values. Projection retains every coefficient's
-- cost, not only the minimizing fibre.
def creditJoin : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a+b)
  | _, _ => none

theorem creditJoinAssoc (a b c : Option ℕ) :
    creditJoin (creditJoin a b) c = creditJoin a (creditJoin b c) := by
  cases a <;> cases b <;> cases c <;> simp [creditJoin, Nat.add_assoc]

def creditFold : List (Option ℕ) → Option ℕ
  | [] => some 0
  | a :: as => creditJoin a (creditFold as)

theorem creditFoldAppend (xs ys : List (Option ℕ)) :
    creditFold (xs ++ ys) = creditJoin (creditFold xs) (creditFold ys) := by
  induction xs with
  | nil => cases h : creditFold ys <;> simp [creditFold, creditJoin, h]
  | cons a xs ih =>
      simp only [List.cons_append, creditFold, ih, creditJoinAssoc]

-- A deterministic reset window has a unique chronological trace for
-- each original coefficient member. Its projected credit is exactly
-- the original loss on that trace (including refusal).
theorem resetWindowCost {C Z : Type*} (trace : C → Z)
    (cost : C → Z → Option ℕ) (c : C) (z : Z)
    (h : trace c = z) :
    cost c z = cost c (trace c) := by rw [h]

-- Minimizing an earlier cost is not sufficient retained state:
-- the two competing coefficients reverse order after new evidence.
theorem persistentCreditWinnerReversal :
    (0 : ℕ) < 1 ∧ 1 + 0 < 0 + 3 := by decide

-- Actual radix-local-v1 obstruction. For its one active constant
-- orientation, the original scalar F/T/readout composition collapses
-- to an affine recurrence at each independent lexical coordinate.
theorem radixLocalHistoryCollapse
    (r a b c d x h : ZMod 3) (hr : r*r = 1) :
    r*(c*(r*h)+d*(a+b*(r*x))) = c*h+r*d*a+d*b*x := by
  calc
    _ = c*(r*r)*h+r*d*a+(r*r)*d*b*x := by ring
    _ = _ := by rw [hr]; ring

theorem radixLocalResetReadout
    (r a b d e f x : ZMod 3) (hr : r*r = 1) :
    e+f*(r*(d*(a+b*(r*x)))) = (e+f*r*d*a)+(f*d*b)*x := by
  calc
    _ = e+f*r*d*a+(r*r)*f*d*b*x := by ring
    _ = _ := by rw [hr]; ring

-- Mirror the original bounded SLR signed-support residual, not a
-- truth valuation. Authentication is a separate Boolean source property.
def AxisObservation := Option (Bool × Bool × Bool)
def AxisFrame := ℤ × Bool × Bool × Bool × Bool

def axisBit (b : Bool) : ℤ := if b then 1 else 0

def axisEncode : AxisObservation → AxisFrame
  | none => (0, false, false, false, false)
  | some (p,n,a) => (axisBit p-axisBit n, true, p,n,a)

def axisReopen : AxisFrame → AxisObservation
  | (_, false, _, _, _) => none
  | (_, true, p,n,a) => some (p,n,a)

theorem axisRoundtrip (x : AxisObservation) :
    axisReopen (axisEncode x) = x := by
  cases x with
  | none => rfl
  | some v => rcases v with ⟨p,n,a⟩; rfl

theorem axisEncodeInjective : Function.Injective axisEncode :=
  Function.LeftInverse.injective axisRoundtrip

theorem axisProjectionCollision :
    (axisEncode none).1 = (axisEncode (some (true,true,true))).1 := by
  norm_num [axisEncode, axisBit]

-- The actual task unroll supplies a unique total producer for every
-- removed trace. For a fixed coefficient c, a retained predecessor d
-- admits exactly the omitted extension fill c d. The loss depends only
-- on the retained consumer. Count equivalence is conditional on that
-- checked causal reconstruction, not a bound on arbitrary cyclic graphs.
def causalDemandEquiv {C D R : Type*} (fill : C → D → R) (c : C) :
    (Σ d : D, {r : R // fill c d = r}) ≃ D where
  toFun z := z.1
  invFun d := ⟨d, ⟨fill c d, rfl⟩⟩
  left_inv := by rintro ⟨d,⟨r,h⟩⟩; subst r; rfl
  right_inv := by intro d; rfl

theorem causalDemandLossCount {C D R : Type*} [Finite D]
    (fill : C → D → R) (c : C) (loss : D → Option ℕ) (k : Option ℕ) :
    Nat.card {z : (Σ d : D, {r : R // fill c d = r}) // loss z.1 = k} =
      Nat.card {d : D // loss d = k} := by
  apply Nat.card_congr
  exact {
    toFun := fun z => ⟨z.1.1,z.2⟩
    invFun := fun d => ⟨⟨d.1,⟨fill c d.1,rfl⟩⟩,d.2⟩
    left_inv := by rintro ⟨⟨d,⟨r,h⟩⟩,p⟩; subst r; rfl
    right_inv := by rintro ⟨d,h⟩; rfl }

-- Autonomous feedback after the first successful decoded token.
theorem radixFeedbackCollapse (a b c d e f r h : ZMod 3) (hr : r*r = 1) :
    r*(c*(r*h)+d*(a+b*(r*(e+f*h)))) =
      (c+d*b*f)*h+(r*d*a+d*b*e) := by
  calc
    _ = c*(r*r)*h+r*d*a+(r*r)*d*b*(e+f*h) := by ring
    _ = _ := by rw [hr]; ring

def affineStep (a b h : ZMod 3) : ZMod 3 := a*h+b

-- On F3 a scalar affine map is constant, a translation or a
-- reflection. All points are periodic after one step, period divides 6.
theorem affineFeedbackPeriod (a b h : ZMod 3) :
    (affineStep a b)^[7] h = affineStep a b h := by
  fin_cases a <;> fin_cases b <;> fin_cases h <;> decide

-- The consumer-first chart is functional substitution on the original
-- ternary coefficient addresses, not elimination of unused owners.
theorem coefficientCube (r : ZMod 3) : r^3 = r := by
  fin_cases r <;> decide

theorem missingSupportTerm (a b c d x : ZMod 3) :
    a+b*x+c*0+d*x*0 = a+b*x := by ring

-- Exact transported two-transition reduction, including the inactive
-- r=0 case. Capital-letter coordinates are the preceding neighbor.
theorem transportedMissingTwoStep
    (r a b t u A B U x xn x2 : ZMod 3) :
    r*(t*(r*(r*U*(A+B*r*xn)))+u*(a+b*r*x2)) +
      (1-r*r)*(r*u*(a+b*r*x)) =
    r*t*U*A+r^2*t*U*B*xn+r*u*a+r^2*u*b*x2 := by
  have h3 : r^3 = r := coefficientCube r
  have h4 : r^4 = r^2 := by
    calc
      _ = r^3*r := by ring
      _ = _ := by rw [h3] <;> ring
  calc
    _ = r^3*t*U*A+r^4*t*U*B*xn+r*u*a+r^2*u*b*x2+
        r*u*a+r^2*u*b*x-r^3*u*a-r^4*u*b*x := by ring
    _ = _ := by rw [h3,h4] <;> ring

-- Exact cumulative credit histogram. A bin is an observation class,
-- not a new learned value. Aggregation retains loss for EVERY member.
def creditBinCount {n : ℕ} (b : Fin n) : List (Fin n) → ℕ
  | [] => 0
  | x :: xs => (if b = x then 1 else 0) + creditBinCount b xs

theorem creditHistogramLoss {n : ℕ} (xs : List (Fin n)) (cost : Fin n → ℕ) :
    (∑ b : Fin n, creditBinCount b xs * cost b) = (xs.map cost).sum := by
  induction xs with
  | nil => simp [creditBinCount]
  | cons x xs ih =>
    simp only [creditBinCount, List.map_cons, List.sum_cons, Nat.add_mul,
      Finset.sum_add_distrib, ih]
    simp [ite_mul]

def creditHits : List Bool → ℕ
  | [] => 0
  | true :: xs => 1 + creditHits xs
  | false :: xs => creditHits xs

def creditMisses : List Bool → ℕ
  | [] => 0
  | true :: xs => creditMisses xs
  | false :: xs => 1 + creditMisses xs

theorem creditHitMissTotal (xs : List Bool) :
    creditHits xs + creditMisses xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [creditHits, creditMisses, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

-- The finite output table is supplied by its original activation owner.
-- The shader selects three disjoint support masks, not a float GELU.
def finiteActivationSelect (x n z p : ZMod 3) : ZMod 3 :=
  (-x*(x-1))*n + (1-x*x)*z + (-x*(x+1))*p

theorem finiteActivationSelectNegative (n z p : ZMod 3) :
    finiteActivationSelect (-1) n z p = n := by
  fin_cases n <;> fin_cases z <;> fin_cases p <;> decide

theorem finiteActivationSelectZero (n z p : ZMod 3) :
    finiteActivationSelect 0 n z p = z := by
  fin_cases n <;> fin_cases z <;> fin_cases p <;> decide

theorem finiteActivationSelectPositive (n z p : ZMod 3) :
    finiteActivationSelect 1 n z p = p := by
  fin_cases n <;> fin_cases z <;> fin_cases p <;> decide

-- Count new disjoint evidence in the original hit/miss word.
theorem creditMissesAppend (xs ys : List Bool) :
    creditMisses (xs ++ ys) = creditMisses xs + creditMisses ys := by
  induction xs with
  | nil => simp [creditMisses]
  | cons x xs ih =>
      cases x <;> simp [creditMisses, ih, Nat.add_assoc]

-- Observable chart of the actual reset, one/two-transition, all-missing
-- V2 receiver. Nonzero route is an explicit premise, not an assumption
-- about arbitrary PNF transport. No inverse of this quotient is claimed.
theorem creditObservableFirst
    (r a b u e f x : ZMod 3) (hr : r*r = 1) :
    e+f*(r*(u*(a+b*r*x))) =
    (e+f*r*u*a)+(f*u*b)*x := by
  calc
    _ = e+f*r*u*a+f*u*b*x*(r*r) := by ring
    _ = _ := by rw [hr] <;> ring

theorem creditObservableSecond
    (r a b t u A B U e f x z : ZMod 3) (hr : r*r = 1) :
    e+f*(r*(t*r*(r*(U*(A+B*r*x)))+u*(a+b*r*z))) =
    (e+f*r*u*a+f*t*r*U*A)+(f*t*U*B)*x+(f*u*b)*z := by
  have h4 : (r*r)*(r*r) = 1 := by rw [hr] <;> ring
  calc
    _ = e+f*r*u*a+f*t*r*U*A*(r*r)+f*t*U*B*x*((r*r)*(r*r))+
        f*u*b*z*(r*r) := by ring
    _ = _ := by rw [h4,hr] <;> ring

-- Root-conditioned product gluing: independently optimal local
-- witnesses give a global optimum only when the root is shared.
theorem creditRootStarMin {ι : Type*} [Fintype ι]
    {F : ι → Type*} (loss : (i : ι) → F i → ℕ)
    (w : (i : ι) → F i)
    (h : ∀ i x, loss i (w i) ≤ loss i x)
    (other : (i : ι) → F i) :
    (∑ i, loss i (w i)) ≤ ∑ i, loss i (other i) := by
  exact Finset.sum_le_sum (fun i _ => h i (other i))

-- In a block, the root pair determines all forward values, but the
-- suffix is not necessarily cancellative. Zero older coefficient is
-- the actual collision; it must retain every compatible root.
theorem blockOlderZeroForgets (j v x y z : ZMod 3) :
    j+0*x+v*z = j+0*y+v*z := by ring

theorem blockOlderNonzeroCancels (j k v x y z : ZMod 3)
    (hk : k ≠ 0) (h : j+k*x+v*z = j+k*y+v*z) : x = y := by
  have h0 : k*(x-y) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hk)

-- Exact radix prefix comparison used by ranked block gluing.
-- A strictly smaller high prefix makes every lower digit admissible.
theorem blockRadixPrefix (p q a b : ℕ) (ha : a < 3) (hb : b < 3) :
    3*p+a ≤ 3*q+b ↔ p < q ∨ (p = q ∧ a ≤ b) := by omega

theorem blockPaidPrefix (p q a b : ℕ) (h : p < q) (ha : a < 3) :
    3*p+a < 3*q+b := by omega

theorem blockPullIntersection {A B : Type*} (f : A → B)
    (P Q : B → Prop) (x : A) :
    (P (f x) ∧ Q (f x)) ↔ ((P ∘ f) x ∧ (Q ∘ f) x) := Iff.rfl

-- Suffix choices depend on the unresolved positions, not the old
-- numeric prefix. This is the exact one-digit transition invariant.
theorem blockTightTransition {I : Type*}
    (p q a b : I → ℕ) (h : ∀ i, p i ≤ q i)
    (ha : ∀ i, a i < 3) (hb : ∀ i, b i < 3) :
    (∀ i, 3*p i+a i ≤ 3*q i+b i) ↔
      (∀ i, p i = q i → a i ≤ b i) := by
  constructor
  · intro h' i he
    have hi := h' i
    rw [he] at hi
    omega
  · intro h' i
    have hi := h i
    by_cases he : p i = q i
    · have hle := h' i he
      omega
    · have hlt : p i < q i := by omega
      exact Nat.le_of_lt (blockPaidPrefix (p i) (q i) (a i) (b i) hlt (ha i))

-- Fixed learned reset-law transport is affine in the two original
-- radix root coordinates. No assertion about arbitrary learned maps.
theorem blockAffineRowStep
    (k v j a b c d e f x y : ZMod 3) :
    j+k*(a*x+b*y+c)+v*(d*x+e*y+f) =
    (k*a+v*d)*x+(k*b+v*e)*y+(j+k*c+v*f) := by ring

theorem blockAffineRawOffset (k v j x y : ZMod 3) :
    j+k*(x-1)+v*(y-1) = k*x+v*y+(j-k-v) := by ring

-- Two original choices with the same complete continuation key have
-- the same exterior cost; min-plus may discard only strict dominance.
theorem blockRepairDominance (a b tail : ℕ) (h : a ≤ b) :
    a+tail ≤ b+tail := Nat.add_le_add_right h tail

theorem blockRepairZeroUnique {ι : Type*} [Fintype ι] {A : Type*} [DecidableEq A]
    (old new : ι → A)
    (h : (∑ i, if old i = new i then (0 : ℕ) else 1) = 0) :
    old = new := by
  funext i
  by_contra hi
  have hz : (if old i = new i then (0 : ℕ) else 1) ≤
      ∑ j, if old j = new j then (0 : ℕ) else 1 :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp [hi,h] at hz

-- Forward and backward elimination share the same complete vocabulary
-- separator. A common exterior cost distributes through min; this is
-- the local min-plus law, not a universal affordable-width assertion.
theorem blockRepairMergeExterior (a b tail : ℕ) :
    min a b + tail = min (a+tail) (b+tail) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (Nat.add_le_add_right h tail)]
  · have h' : b ≤ a := by omega
    rw [min_eq_right h', min_eq_right (Nat.add_le_add_right h' tail)]

-- A prefix cost may be used to reject a worse prefix only when the
-- continuation is the same. With different tails there is no such rule.
theorem blockRepairStrictDominance (a b tail : ℕ) (h : a < b) :
    a+tail < b+tail := Nat.add_lt_add_right h tail

-- Fixed-target future supervision reads the already-computed state.
-- A causal prefix must not depend on the later observation used as its label.
def futurePrefix {I S : Type*} (step : I → S → S) : List I → S → S
  | [], s => s
  | u :: us, s => futurePrefix step us (step u s)

theorem futurePrefixHardRefusal {I S Y : Type*}
    (step : I → S → S) (read : S → Y)
    (us vs : List I) (s t : S) (a b : Y)
    (hp : us = vs) (hs : s = t) (hab : a ≠ b)
    (ha : read (futurePrefix step us s) = a)
    (hb : read (futurePrefix step vs t) = b) : False := by
  subst vs
  subst t
  exact hab (ha.symm.trans hb)

def futureWeightedMiss {Y : Type*} [DecidableEq Y] (w : ℕ) (y a : Y) : ℕ :=
  if y = a then 0 else w

-- Exact irreducible loss for two different labels on one causal prefix:
-- the smaller weight must be paid, and predicting a heavier label attains it.
theorem futureConflictFloor {Y : Type*} [DecidableEq Y]
    (a b y : Y) (wa wb : ℕ) (hab : a ≠ b) :
    min wa wb ≤ futureWeightedMiss wa y a + futureWeightedMiss wb y b := by
  by_cases ha : y = a
  · subst y
    simpa [futureWeightedMiss, hab] using Nat.min_le_right wa wb
  · by_cases hb : y = b
    · simpa [futureWeightedMiss, ha, hb] using Nat.min_le_left wa wb
    · simp only [futureWeightedMiss, if_neg ha, if_neg hb]
      exact le_trans (Nat.min_le_left wa wb) (Nat.le_add_right wa wb)

theorem futureConflictAttains {Y : Type*} [DecidableEq Y]
    (a b : Y) (wa wb : ℕ) (hab : a ≠ b) :
    ∃ y, futureWeightedMiss wa y a + futureWeightedMiss wb y b = min wa wb := by
  by_cases h : wa ≤ wb
  · refine ⟨b, ?_⟩
    simp [futureWeightedMiss, Ne.symm hab, min_eq_left h]
  · refine ⟨a, ?_⟩
    simp [futureWeightedMiss, hab, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

-- Finite-field function equality is not formal polynomial derivative
-- equality: X^3 = X on F3, yet their formal derivative evaluations differ.
theorem futureF3DerivativeObstruction :
    (∀ x : ZMod 3, x^3 = x) ∧
    (∀ x : ZMod 3, 3*x^2 ≠ 1) := by
  constructor
  · intro x; exact coefficientCube x
  · intro x; fin_cases x <;> decide

-- Both isolated axis differences vanish at the origin, but the joint
-- intervention is visible. A one-coordinate local test is insufficient.
theorem futureJointInteraction :
    ((1 : ZMod 3)*0 = 0*0) ∧ (0*1 = 0*0) ∧ (1*1 ≠ 0*0) := by decide


-- Actual transported reset-two joint observer, including the history
-- consumer missing from the previous 81-class token-only quotient.
@[ext] structure FutureJointChart where
  e : ZMod 3
  v : ZMod 3
  j : ZMod 3
  k : ZMod 3
  h : ZMod 3
  g : ZMod 3
  deriving DecidableEq

def futureJointChart (r a b t u A B U e f : ZMod 3) : FutureJointChart :=
  let H := r*u*a
  let G := u*b
  let E := e+f*H
  ⟨E,f*G,E+f*t*r*U*A,f*t*U*B,H,G⟩

theorem futureJointHistory (r a b u x : ZMod 3) (hr : r*r=1) :
    r*(u*(a+b*r*x)) = r*u*a+u*b*x := by
  calc
    _ = r*u*a+u*b*x*(r*r) := by ring
    _ = _ := by rw [hr]; ring

theorem futureJointProbeSeparation (p q : FutureJointChart)
    (first : ∀ x, p.e+p.v*x = q.e+q.v*x)
    (second : ∀ x z, p.j+p.k*x+p.v*z = q.j+q.k*x+q.v*z)
    (history : ∀ x, p.h+p.g*x = q.h+q.g*x) : p=q := by
  have he : p.e=q.e := by simpa using first 0
  have hv : p.v=q.v := by
    have h := first 1
    simp only [mul_one] at h
    rw [he] at h
    exact add_left_cancel h
  have hj : p.j=q.j := by simpa using second 0 0
  have hk : p.k=q.k := by
    have h := second 1 0
    simp only [mul_one,mul_zero,add_zero] at h
    rw [hj] at h
    exact add_left_cancel h
  have hh : p.h=q.h := by simpa using history 0
  have hg : p.g=q.g := by
    have h := history 1
    simp only [mul_one] at h
    rw [hh] at h
    exact add_left_cancel h
  exact FutureJointChart.ext he hv hj hk hh hg

-- A zero history slope implies zero token slope; if only the token
-- slope vanishes then f=0 and both later token coefficients collapse.
theorem futureJointZeroHistory (r a b t u A B U e f : ZMod 3)
    (hg : (futureJointChart r a b t u A B U e f).g=0) :
    (futureJointChart r a b t u A B U e f).v=0 := by
  change u*b=0 at hg
  simp [futureJointChart,hg]

theorem futureJointHiddenSlope (r a b t u A B U e f : ZMod 3)
    (hg : (futureJointChart r a b t u A B U e f).g≠0)
    (hv : (futureJointChart r a b t u A B U e f).v=0) :
    (futureJointChart r a b t u A B U e f).j =
      (futureJointChart r a b t u A B U e f).e ∧
    (futureJointChart r a b t u A B U e f).k=0 := by
  change u*b≠0 at hg
  change f*(u*b)=0 at hv
  have hf : f=0 := (mul_eq_zero.mp hv).resolve_right hg
  simp [futureJointChart,hf]

-- Explicit original preimage for f nonzero, for either route sign.
-- This is a section on the inhabited image, not recovery of all members.
theorem futureJointSection (r f E J K H G : ZMod 3)
    (hr : r*r=1) (hf : f*f=1) :
    futureJointChart r (r*H) G 1 1 (r*f*(J-E)) (f*K) 1 (E-f*H) f =
      ⟨E,f*G,J,K,H,G⟩ := by
  have hh : r*(r*H)=H := by
    calc
      _ = (r*r)*H := by ring
      _ = _ := by rw [hr,one_mul]
  have hj : f*r*(r*f*(J-E))=J-E := by
    calc
      _ = (r*r)*(f*f)*(J-E) := by ring
      _ = _ := by rw [hr,hf]; ring
  have hk : f*(f*K)=K := by
    calc
      _ = (f*f)*K := by ring
      _ = _ := by rw [hf,one_mul]
  simp only [futureJointChart,mul_one,one_mul,hh,hj,hk]
  apply FutureJointChart.ext <;> simp <;> ring

theorem futureJointHiddenSection (r E H G : ZMod 3) (hr : r*r=1) :
    futureJointChart r (r*H) G 0 1 0 0 1 E 0 =
      ⟨E,0,E,0,H,G⟩ := by
  have hh : r*(r*H)=H := by
    calc
      _ = (r*r)*H := by ring
      _ = _ := by rw [hr,one_mul]
  simp [futureJointChart,hh]

-- Concrete old-chart collision: f=0 hides nonzero history slope.
theorem futureOldChartCollision :
    let p := futureJointChart 1 0 0 0 1 0 0 1 0 0
    let q := futureJointChart 1 0 1 0 1 0 0 1 0 0
    (p.e,p.v,p.j,p.k)=(q.e,q.v,q.j,q.k) ∧ p.g≠q.g := by decide


-- Compact reset-two credit stores the original first histogram and the
-- second histogram, not only total mass. At each (x,z) seam every
-- second word consumes one first word with that exact seam.
theorem compactFutureSeamRemainder (first second : ℕ)
    (h : second ≤ first) : (first - second) + second = first :=
  Nat.sub_add_cancel h

theorem compactFutureSeamRefusal (first second : ℕ)
    (h : first < second) : ¬ ∃ single : ℕ, single + second = first := by
  rintro ⟨single, hs⟩
  omega

-- Explicit actual joint-chart per-word cost. No minimizer-only
-- compression: it preserves every original member's loss.
def compactFutureFirstCost (q : FutureJointChart) (x z : ZMod 3) (n : ℕ) : ℕ :=
  futureWeightedMiss n (q.e+q.v*x) z

def compactFutureSecondCost (q : FutureJointChart) (x z y : ZMod 3) (n : ℕ) : ℕ :=
  futureWeightedMiss n (q.j+q.k*x+q.v*z) y +
  futureWeightedMiss n (q.h+q.g*x) z

theorem compactFutureWeightedAdd {Y : Type*} [DecidableEq Y]
    (x y : Y) (a b : ℕ) :
    futureWeightedMiss (a+b) x y =
      futureWeightedMiss a x y + futureWeightedMiss b x y := by
  by_cases h : x=y <;> simp [futureWeightedMiss,h]

theorem compactFutureFirstAdd (q : FutureJointChart) (x z : ZMod 3) (a b : ℕ) :
    compactFutureFirstCost q x z (a+b) =
      compactFutureFirstCost q x z a + compactFutureFirstCost q x z b := by
  exact compactFutureWeightedAdd _ _ _ _

theorem compactFutureSecondAdd (q : FutureJointChart) (x z y : ZMod 3) (a b : ℕ) :
    compactFutureSecondCost q x z y (a+b) =
      compactFutureSecondCost q x z y a + compactFutureSecondCost q x z y b := by
  unfold compactFutureSecondCost
  rw [compactFutureWeightedAdd, compactFutureWeightedAdd]
  omega

-- The concrete original chart commutes with the selected native
-- post-observation history, first readout and reset-two second readout.
theorem compactFutureActualWord (r a b t u A B U e f x z : ZMod 3)
    (hr : r*r=1) :
    let q := futureJointChart r a b t u A B U e f
    let history := r*(u*(a+b*r*x))
    let prev := r*(U*(A+B*r*x))
    let next := r*(t*r*prev + u*(a+b*r*z))
    (e+f*history = q.e+q.v*x) ∧
    (e+f*next = q.j+q.k*x+q.v*z) ∧
    (history = q.h+q.g*x) := by
  dsimp [futureJointChart]
  have h1 := futureJointHistory r a b u x hr
  have h2 := futureJointHistory r A B U x hr
  have h3 := futureJointHistory r a b u z hr
  constructor
  · rw [h1]; ring
  · constructor
    · calc
        _ = e+f*((r*r)*t*(r*(U*(A+B*r*x)))+r*(u*(a+b*r*z))) := by ring
        _ = _ := by rw [hr,h2,h3]; ring
    · exact h1


-- Actual cumulative receiver compares the independently expected delta,
-- not a replacement host table. For nonnegative old/new costs the
-- forward update and backward difference are equivalent.
theorem residentFutureDifference (old next delta : ℕ) (h : old ≤ next) :
    next - old = delta ↔ next = old + delta := by omega

-- Source panel fixture: axes 0 and 1 agree on the fit prefix; the
-- third actual target shares axis 0 with the first, but differs on
-- axis 1. The old mask must refuse, not silently keep old loss as a
-- loss for a different objective.
theorem observedSupportPanelReopening :
    ((0 : ℕ), (0 : ℕ)).1 = ((0 : ℕ), (1 : ℕ)).1 ∧
    ((0 : ℕ), (0 : ℕ)) ≠ ((0 : ℕ), (1 : ℕ)) ∧
    ((0 : ℕ), (0 : ℕ)) ≠ ((1 : ℕ), (1 : ℕ)) := by decide

end AgdaMirror.X369TernarySourceMaskPullbackExact
