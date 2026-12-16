import Mathlib
import Welds.PNPConstructiveDescentExact

namespace PNPBinarySupport

-- Actual binary observable has no label 2. The full count is encoded in
-- the otherwise unused third contrast, so seed isolation is not necessary.
def contrast (a b : ℤ) : Fin 3 → ℤ :=
  ![2*a-b,2*b-a,-(a+b)]

theorem mass_readout (a b : ℤ) :
    -(contrast a b 2)=a+b := by simp [contrast]

theorem child0_readout (a b : ℤ) :
    contrast a b 0-contrast a b 2=3*a := by
  simp [contrast]; ring

theorem child1_readout (a b : ℤ) :
    contrast a b 1-contrast a b 2=3*b := by
  simp [contrast]; ring

-- Partial interval certificates suffice. No exact counting assumption.
theorem child_bounds (a b l u l0 u0 l1 u1 : ℤ)
    (ha : 0≤a) (hb : 0≤b) (hm : l≤a+b ∧ a+b≤u)
    (h0 : l0≤2*a-b ∧ 2*a-b≤u0)
    (h1 : l1≤2*b-a ∧ 2*b-a≤u1) :
    l0+l≤3*a ∧ 3*a≤u0+u ∧ l1+l≤3*b ∧ 3*b≤u1+u := by
  omega

theorem inherited_lower (a b l u : ℤ)
    (h : l≤a+b) (hb : b≤u) : l-u≤a := by omega

theorem inherited_upper (a b l u : ℤ)
    (h : a+b≤u) (hb : l≤b) : a≤u-l := by omega

theorem empty_of_upper (a b : ℕ) (h : a+b≤0) : a=0 ∧ b=0 := by omega

theorem positive_direction_exists (a b : ℤ)
    (ha : 0≤a) (hb : 0≤b) (h : 0<a+b) :
    0<2*a-b ∨ 0<2*b-a := by omega

theorem certified_child (a b L : ℤ) (h : 0<L) (hb : L≤a) :
    0<a := by omega

-- A verified anchor plus the complement of its exact point gives a
-- clipped-support receiver. This statement uses the original carrier.
theorem anchor_complete {A : Type*} (P : A → Prop) (x : A)
    (hx : P x) (empty : ¬∃ y, P y ∧ y≠x) :
    ∀ y, P y ↔ y=x := by
  intro y
  constructor
  · intro hy
    by_contra h
    exact empty ⟨y,hy,h⟩
  · rintro rfl
    exact hx

def guarded {A : Type*} (P : A → Prop) (zero : A) (z : Bool × A) : Prop :=
  (z.1=false ∧ z.2=zero) ∨ (z.1=true ∧ P z.2)

theorem guarded_puncture {A : Type*} (P : A → Prop) (zero : A) :
    (∃ z, guarded P zero z ∧ z≠(false,zero)) ↔ ∃ x, P x := by
  constructor
  · rintro ⟨⟨s,x⟩,h,hne⟩
    rcases h with ⟨hs,hx⟩ | ⟨hs,hx⟩
    · exact False.elim (hne (Prod.ext hs hx))
    · exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨(true,x),Or.inr ⟨rfl,hx⟩,fun h => Bool.noConfusion (congrArg Prod.fst h)⟩

-- On the original Boolean carrier a unit identity hash isolates its
-- already recovered witness; not a discovery theorem.
theorem identity_isolation {n : Nat} (P : (Fin n → Bool) → Prop)
    (x : Fin n → Bool) (hx : P x) :
    ∀ y, (P y ∧ (∀ i, y i=x i)) ↔ y=x := by
  intro y
  constructor
  · intro h
    exact funext h.2
  · rintro rfl
    exact ⟨hx,fun _ => rfl⟩

-- Sufficient uniform progress is the only universal premise here.
-- It is not asserted merely from the algebraic readout above.
theorem descent {A : Type*} (I : Nat → A → Prop)
    (step : Nat → A → A) (n : Nat) (x : A)
    (root : I 0 x)
    (progress : ∀ j<n, ∀ a, I j a → I (j+1) (step j a)) :
    ∃ y, I n y := by
  induction n with
  | zero => exact ⟨x,root⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (fun j hj => progress j (by omega))
    exact ⟨step n y,progress n (by omega) y hy⟩

end PNPBinarySupport


namespace PNPBinarySupport

-- Round rational endpoints inward first, since original contrast counts
-- are integers. The actual three-residue slice uses m=3*t+r.
theorem jointSlice (a b t r l0 u0 l1 u1 : ℤ)
    (hm : a+b=3*t+r) :
    (l0≤2*a-b ∧ 2*a-b≤u0 ∧ l1≤2*b-a ∧ 2*b-a≤u1) ↔
    (t+(l0+r+2)/3≤a ∧ a≤t+(u0+r)/3 ∧
      2*t+(2*r-u1+2)/3≤a ∧ a≤2*t+(2*r-l1)/3) := by
  omega

-- Exact axis readout: if child zero is empty the same mass occurs
-- in all three entries, with coefficients -1,2,-1.
theorem emptyChildZeroAxis (m l0 u0 l1 u1 l2 u2 : ℤ) :
    (0≤m ∧ l0≤ -m ∧ -m≤u0 ∧ l1≤2*m ∧ 2*m≤u1 ∧
      l2≤ -m ∧ -m≤u2) ↔
    (max 0 (max (-u0) (max ((l1+1)/2) (-u2)))≤m ∧
      m≤min (-l0) (min (u1/2) (-l2))) := by omega

theorem zeroCellOfZeroSum (xs : List ℕ) (h : xs.sum=0) :
    ∀ x ∈ xs, x=0 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons] at h
    have ha : a=0 := by omega
    have hs : as.sum=0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with he | he
    · exact he.trans ha
    · exact ih hs x he

-- Minkowski sum of finite integer intervals. These are the existing
-- disjoint original cells, not independent invented source witnesses.
def axisLoSum : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (l,_) :: rs => l + axisLoSum rs

def axisHiSum : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (_,u) :: rs => u + axisHiSum rs

def axisMassAllowed : List (ℤ × ℤ) → ℤ → Prop
  | [], m => m=0
  | (l,u) :: rs, m =>
      ∃ x : ℤ, l≤x ∧ x≤u ∧ axisMassAllowed rs (m-x)

theorem axisSumsOrdered (rs : List (ℤ × ℤ))
    (h : ∀ p ∈ rs, p.1≤p.2) :
    axisLoSum rs≤axisHiSum rs := by
  induction rs with
  | nil => simp [axisLoSum,axisHiSum]
  | cons p ps ih =>
    rcases p with ⟨l,u⟩
    have hp : l≤u := h (l,u) (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [axisLoSum,axisHiSum]
    omega

theorem axisMassIntervalExact (rs : List (ℤ × ℤ))
    (h : ∀ p ∈ rs, p.1≤p.2) (m : ℤ) :
    axisMassAllowed rs m ↔ axisLoSum rs≤m ∧ m≤axisHiSum rs := by
  induction rs generalizing m with
  | nil => simp [axisMassAllowed,axisLoSum,axisHiSum]; omega
  | cons p ps ih =>
    rcases p with ⟨l,u⟩
    have hp : l≤u := h (l,u) (by simp)
    have hr : ∀ q ∈ ps, q.1≤q.2 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have ho := axisSumsOrdered ps hr
    simp only [axisMassAllowed,axisLoSum,axisHiSum]
    constructor
    · rintro ⟨x,hx,hy,ht⟩
      have hb := (ih hr (m-x)).mp ht
      omega
    · rintro ⟨hl,hu⟩
      let x := max l (m-axisHiSum ps)
      have hxl : l≤x := le_max_left _ _
      have hxh : x≤u := by
        dsimp [x]
        exact max_le hp (by omega)
      have htl : axisLoSum ps≤m-x := by
        dsimp [x]
        omega
      have hth : m-x≤axisHiSum ps := by
        dsimp [x]
        omega
      exact ⟨x,hxl,hxh,(ih hr (m-x)).mpr ⟨htl,hth⟩⟩

-- A productive restriction need not certify that the parent is
-- inhabited. It preserves existence in both directions; hence a
-- verified rejection at the final original bit can certify emptiness.
theorem conditionalProductive (a b : ℕ)
    (h : 0<a+b → 0<a) : (0<a+b ↔ 0<a) := by
  constructor
  · exact h
  · omega

-- The actual normalized contrast endpoint has an explicit rational
-- output from any certified productive direction. Weaker information
-- than a count approximation suffices; the margin is 1/U.
theorem productiveContrastZero (a b U : ℚ)
    (ha : 1≤a) (hb : 0≤b) (hU : a+b≤U) :
    |1/U-(a-b)/(a+b)|<1 := by
  have hm : 0<a+b := by linarith
  have hu : 0<U := by linarith
  have hp : 0<1/U := one_div_pos.mpr hu
  have hprod : a+b≤a*U := by
    have h := mul_nonneg (sub_nonneg.mpr ha) (le_of_lt hu)
    nlinarith
  have hdiv : 1/U≤a/(a+b) :=
    (div_le_div_iff₀ hu hm).2 (by simpa [mul_comm] using hprod)
  have hd : (a-b)/(a+b) = 2*(a/(a+b))-1 := by
    field_simp [ne_of_gt hm]
    <;> ring
  have hupper : (a-b)/(a+b)≤1 :=
    (div_le_iff₀ hm).2 (by linarith)
  apply abs_lt.mpr
  constructor <;> linarith

theorem productiveContrastOne (a b U : ℚ)
    (ha : 0≤a) (hb : 1≤b) (hU : a+b≤U) :
    |-(1/U)-(a-b)/(a+b)|<1 := by
  have h := productiveContrastZero b a U hb ha (by linarith)
  have he : -(1/U)-(a-b)/(a+b) = -(1/U-(b-a)/(b+a)) := by
    rw [add_comm b a]
    ring
  rw [he,abs_neg]
  exact h

end PNPBinarySupport


namespace PNPBinarySupport
open scoped BigOperators

-- Each admitted local key carries its actual polarity counts. The
-- exterior's compatible assignments are nonnegative multiplicities,
-- not known global witnesses. A uniform local fraction survives any
-- exterior distribution without computing those multiplicities.
theorem weightedPolarity {K : Type*} (keys : Finset K)
    (w a b : K → ℚ) (rho : ℚ)
    (hw : ∀ k ∈ keys, 0 ≤ w k)
    (hr : ∀ k ∈ keys, rho * (a k + b k) ≤ a k) :
    rho * (∑ k ∈ keys, w k * (a k + b k)) ≤
      ∑ k ∈ keys, w k * a k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  calc
    rho * (w k * (a k + b k)) =
      w k * (rho * (a k + b k)) := by ring
    _ ≤ w k * a k := mul_le_mul_of_nonneg_left (hr k hk) (hw k hk)

theorem productiveRatioZero (a b rho : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < a+b)
    (hr : 0 < rho) (h : rho*(a+b) ≤ a) :
    |rho-(a-b)/(a+b)| ≤ 1-rho ∧
    |rho-(a-b)/(a+b)| < 1 := by
  have hratio : rho ≤ a/(a+b) := (le_div_iff₀ hm).2 h
  have hd : (a-b)/(a+b) = 2*(a/(a+b))-1 := by
    field_simp [ne_of_gt hm] <;> ring
  have hupper : (a-b)/(a+b) ≤ 1 :=
    (div_le_iff₀ hm).2 (by linarith)
  have hbound : |rho-(a-b)/(a+b)| ≤ 1-rho := by
    apply abs_le.mpr
    constructor <;> linarith
  exact ⟨hbound, by linarith⟩

theorem productiveRatioOne (a b rho : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < a+b)
    (hr : 0 < rho) (h : rho*(a+b) ≤ b) :
    |-rho-(a-b)/(a+b)| ≤ 1-rho ∧
    |-rho-(a-b)/(a+b)| < 1 := by
  have hbnd := productiveRatioZero b a rho hb ha (by linarith) (hr)
    (by simpa [add_comm] using h)
  have he : -rho-(a-b)/(a+b) = -(rho-(b-a)/(b+a)) := by
    rw [add_comm b a]
    ring
  rw [he,abs_neg]
  exact hbnd

-- A sequence of actual certified restrictions preserves the original
-- existential decision even when the initial formula is empty.
theorem productivePrefix (P : Nat → Prop) (k : Nat)
    (step : ∀ j < k, P j ↔ P (j+1)) : P 0 ↔ P k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (ih (fun j hj => step j (by omega))).trans
      (step k (by omega))

end PNPBinarySupport


namespace PNPBinarySupport

-- Canonical productive operations: the chosen repair index plus its
-- repaired point recover the original wrong-polarity point. This is
-- the finite cardinality payment, not a discovery or machine bound.
theorem finiteRepairBound {Bad Good : Type*} [Fintype Bad] [Fintype Good]
    (m : ℕ) (which : Bad → Fin m) (repair : Bad → Good)
    (hinj : ∀ x y, which x = which y → repair x = repair y → x = y) :
    Fintype.card Bad ≤ m * Fintype.card Good := by
  let f : Bad → Fin m × Good := fun x => (which x, repair x)
  have hf : Function.Injective f := by
    intro x y h
    exact hinj x y (congrArg Prod.fst h) (congrArg Prod.snd h)
  simpa using Fintype.card_le_of_injective f hf

-- Pay the existing weightedPolarity hypothesis without computing
-- either exact local histogram in the producer.
theorem repairCountFraction (a b m : ℕ) (h : b ≤ m*a) :
    (1 / ((m : ℚ)+1)) * ((a : ℚ)+(b : ℚ)) ≤ (a : ℚ) := by
  have hq : (b : ℚ) ≤ (m : ℚ)*(a : ℚ) := by exact_mod_cast h
  have hp : (0 : ℚ) < (m : ℚ)+1 := by positivity
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ hp).2
  linarith [hq]

-- Only a productive child is the consumer. Equal complete child
-- languages are stronger than the hypothesis actually required.
theorem repairSelector {R X Q : Type*}
    (accepts : R → X → Prop) (bit : R → X → Bool)
    (observe : R → Q) (choose : Q → Bool)
    (transport : ∀ r x, accepts r x →
      bit r x ≠ choose (observe r) →
      ∃ y, accepts r y ∧ bit r y = choose (observe r)) :
    ∀ r, (∃ x, accepts r x) →
      ∃ y, accepts r y ∧ bit r y = choose (observe r) := by
  intro r h
  obtain ⟨x,hx⟩ := h
  by_cases he : bit r x = choose (observe r)
  · exact ⟨x,hx,he⟩
  · exact transport r x hx he

-- Consumer-relative collision: equal observations do not suffice
-- when the only productive directions disagree.
theorem productiveSelectorCollision {R Q : Type*}
    (P : R → Bool → Prop) (q : R → Q) (s t : R)
    (same : q s = q t)
    (hs : P s false) (hs' : ¬ P s true)
    (ht : P t true) (ht' : ¬ P t false) :
    ¬ ∃ g : Q → Bool, ∀ r, (∃ b, P r b) → P r (g (q r)) := by
  rintro ⟨g,hg⟩
  have a := hg s ⟨false,hs⟩
  have b := hg t ⟨true,ht⟩
  rw [← same] at b
  cases h : g (q s) with
  | false => exact ht' (by simpa [h] using b)
  | true => exact hs' (by simpa [h] using a)

end PNPBinarySupport
