import Welds.PNPOriginalDisjointSupportReadLowerBoundExact

namespace PNPMCSPPrefixPatch

/-- Flip exactly one truth-table point. The Python B2 constructor
realizes the relevant target and rivals with n-1 and 2*n-1 gates.
These extensional lemmas charge samples, not arbitrary machine steps. -/
def flipAt {N : Nat} (f : Fin N → Bool) (j : Fin N) : Fin N → Bool :=
  fun x => if x = j then !(f x) else f x

theorem flip_diff {N : Nat} (f : Fin N → Bool) (j x : Fin N) :
    f x ≠ flipAt f j x ↔ x = j := by
  by_cases e : x = j
  · subst x
    cases h : f j <;> simp [flipAt,h]
  · simp [flipAt,e]

def prefixPoint {N k : Nat} (hk : k ≤ N) (j : Fin k) : Fin N :=
  ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Reuse the existing disjoint-support bound on the ACTUAL point rivals.
This is a teaching/point-isolation lower bound, not a lower bound on a
solver that can inspect syntax or construct a symbolic patch. -/
theorem point_isolation_requires_prefix {N k : Nat} (hk : k ≤ N)
    (target : Fin N → Bool) (sample : Finset (Fin N))
    (eligible : (Fin N → Bool) → Prop)
    (rivals : ∀ j : Fin k, eligible (flipAt target (prefixPoint hk j)))
    (isolates : ∀ f, eligible f →
      (∀ x ∈ sample, target x = f x) →
      ∀ x : Fin N, x.val < k → target x = f x) :
    k ≤ sample.card := by
  apply PNPResidualGeometryBridge.original_disjoint_support_read_lower_bound
    target (fun j : Fin k => flipAt target (prefixPoint hk j)) sample
  · intro j
    by_cases hm : prefixPoint hk j ∈ sample
    · exact ⟨prefixPoint hk j, hm, (flip_diff target _ _).2 rfl⟩
    · have same : ∀ x ∈ sample, target x = flipAt target (prefixPoint hk j) x := by
        intro x hx
        by_cases e : x = prefixPoint hk j
        · exact False.elim (hm (e ▸ hx))
        · simp [flipAt,e]
      exact False.elim ((flip_diff target (prefixPoint hk j) (prefixPoint hk j)).2 rfl
        (isolates _ (rivals j) same (prefixPoint hk j) j.isLt))
  · intro i j hne
    rw [Set.disjoint_left]
    intro x hi hj
    change target x ≠ flipAt target (prefixPoint hk i) x at hi
    change target x ≠ flipAt target (prefixPoint hk j) x at hj
    have he := ((flip_diff target _ _).1 hi).symm.trans ((flip_diff target _ _).1 hj)
    apply hne
    apply Fin.ext
    exact congrArg Fin.val he

/-- The patch emits XOR with the indicator of each disjoint dyadic cube.
The semantic proof needs only the exact hit count at each coordinate. -/
def toggleMasks : Bool → List Bool → Bool
  | b, [] => b
  | b, m::ms => toggleMasks (if m then !b else b) ms

def hitCount : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + hitCount bs

theorem toggle_zero (b : Bool) (ms : List Bool) (h : hitCount ms = 0) :
    toggleMasks b ms = b := by
  induction ms generalizing b with
  | nil => rfl
  | cons m ms ih =>
    cases m
    · exact ih b (by simpa [hitCount] using h)
    · simp [hitCount] at h

theorem toggle_one (b : Bool) (ms : List Bool) (h : hitCount ms = 1) :
    toggleMasks b ms = !b := by
  induction ms generalizing b with
  | nil => simp [hitCount] at h
  | cons m ms ih =>
    cases m
    · exact ih b (by simpa [hitCount] using h)
    · have hz : hitCount ms = 0 := by simp [hitCount] at h; omega
      exact toggle_zero (!b) ms hz

/-- All original coordinates outside the incoming block are retained;
inside, the unique mask hit is exactly the signed disagreement. -/
theorem patch_exact {N : Nat} (old want : Fin N → Bool)
    (masks : Fin N → List Bool) (inside : Fin N → Prop)
    [DecidablePred inside]
    (hits : ∀ x, hitCount (masks x) =
      if inside x ∧ old x ≠ want x then 1 else 0) (x : Fin N) :
    toggleMasks (old x) (masks x) = if inside x then want x else old x := by
  by_cases h : inside x
  · by_cases e : old x = want x
    · have hz : hitCount (masks x) = 0 := by simp [hits,h,e]
      simpa [h,e] using toggle_zero (old x) (masks x) hz
    · have ho : hitCount (masks x) = 1 := by simp [hits,h,e]
      have hn : !(old x) = want x := by
        cases hx : old x <;> cases hw : want x <;> simp_all
      simpa [h,hn] using toggle_one (old x) (masks x) ho
  · have hz : hitCount (masks x) = 0 := by simp [hits,h]
    simpa [h] using toggle_zero (old x) (masks x) hz


-- The standard AND/OR/NOT construction sets one point directly, without
-- a free XOR gate. Actual code uses a conjunction of address literals,
-- then OR for one or AND with the complemented mask for zero.
def pointSet (old mask b : Bool) : Bool :=
  if b then old || mask else old && !mask

theorem pointSet_exact (old mask b : Bool) :
    pointSet old mask b = (if mask then b else old) := by
  cases old <;> cases mask <;> cases b <;> rfl

theorem literalPointPatch_exact {N : Nat} (old : Fin N → Bool)
    (k : Fin N) (b : Bool) (mask : Fin N → Bool)
    (maskExact : ∀ x, mask x = true ↔ x = k) (x : Fin N) :
    pointSet (old x) (mask x) b = (if x = k then b else old x) := by
  rw [pointSet_exact]
  by_cases e : x = k
  · have h := (maskExact x).2 e
    simp [e,h]
  · have h : mask x = false := by
      cases hm : mask x
      · rfl
      · exact False.elim (e ((maskExact x).1 hm))
    simp [e,h]

theorem literalPointPatch_prefix {N : Nat} (old : Fin N → Bool)
    (k : Fin N) (b : Bool) (mask : Fin N → Bool)
    (maskExact : ∀ x, mask x = true ↔ x = k)
    (x : Fin N) (hx : x.val < k.val) :
    pointSet (old x) (mask x) b = old x := by
  rw [literalPointPatch_exact old k b mask maskExact]
  have ne : x ≠ k := by
    intro e
    subst x
    exact (Nat.lt_irrefl _) hx
  simp [ne]

#print axioms literalPointPatch_exact
#print axioms literalPointPatch_prefix

end PNPMCSPPrefixPatch
