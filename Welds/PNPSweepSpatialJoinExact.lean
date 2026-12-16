import Mathlib

namespace PNPSweepSpatialJoin

structure Pass (Q L R : Type) where
  rightward : Bool
  incoming : Q
  leftStep : Q → L → Q × L
  rightStep : Q → R → Q × R

def step {Q L R : Type} (p : Pass Q L R) (l : L) (r : R) :
    (Q × Q) × (L × R) :=
  if p.rightward then
    let ml := p.leftStep p.incoming l
    let out := p.rightStep ml.1 r
    ((ml.1, out.1), (ml.2, out.2))
  else
    let mr := p.rightStep p.incoming r
    let out := p.leftStep mr.1 l
    ((mr.1, out.1), (out.2, mr.2))

theorem joinRight {Q L R : Type} (p : Pass Q L R)
    (l : L) (r : R) (m o : Q) (l' : L) (r' : R)
    (hd : p.rightward = true)
    (hl : p.leftStep p.incoming l = (m,l'))
    (hr : p.rightStep m r = (o,r')) :
    step p l r = ((m,o),(l',r')) := by
  simp [step, hd, hl, hr]

theorem joinLeft {Q L R : Type} (p : Pass Q L R)
    (l : L) (r : R) (m o : Q) (l' : L) (r' : R)
    (hd : p.rightward = false)
    (hr : p.rightStep p.incoming r = (m,r'))
    (hl : p.leftStep m l = (o,l')) :
    step p l r = ((m,o),(l',r')) := by
  simp [step, hd, hr, hl]

def trace {Q L R : Type} : List (Pass Q L R) → L → R → List (Q × Q)
  | [], _, _ => []
  | p::ps, l, r =>
    let z := step p l r
    z.1 :: trace ps z.2.1 z.2.2

inductive Fits {Q L R : Type} : List (Pass Q L R) → L → R → List (Q × Q) → Prop
  | done (l : L) (r : R) : Fits [] l r []
  | next {p : Pass Q L R} {ps l r m o l' r' cs} :
      step p l r = ((m,o),(l',r')) →
      Fits ps l' r' cs → Fits (p::ps) l r ((m,o)::cs)

theorem traceExact {Q L R : Type} {ps : List (Pass Q L R)}
    {l : L} {r : R} {cs : List (Q × Q)}
    (h : Fits ps l r cs) : trace ps l r = cs := by
  induction h with
  | done l r => rfl
  | next e rest ih => simp [trace,e,ih]

theorem unique {Q L R : Type} {ps : List (Pass Q L R)}
    {l : L} {r : R} {cs ds : List (Q × Q)}
    (h : Fits ps l r cs) (g : Fits ps l r ds) : cs = ds :=
  (traceExact h).symm.trans (traceExact g)

/-- A single matrix-product entry's scalar summand is stable under
entrywise perturbations of factors in [0,1]. The whole inner sum incurs
at most dimension times the scalar bound. -/
theorem productError (a b c d e : ℝ)
    (ha : |a| ≤ 1) (hd : |d| ≤ 1)
    (hbd : |b-d| ≤ e) (hac : |a-c| ≤ e) :
    |a*b-c*d| ≤ 2*e := by
  have h1 : |a*(b-d)| ≤ e := by
    rw [abs_mul]
    calc
      |a| * |b-d| ≤ 1 * |b-d| :=
        mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ e := by simpa using hbd
  have h2 : |(a-c)*d| ≤ e := by
    rw [abs_mul]
    calc
      |a-c| * |d| ≤ |a-c| * 1 :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ ≤ e := by simpa using hac
  calc
    |a*b-c*d| = |a*(b-d)+(a-c)*d| := by congr 1 <;> ring
    _ ≤ |a*(b-d)| + |(a-c)*d| := abs_add_le _ _
    _ ≤ 2*e := by linarith

/-- External arrivals and failure flags are part of the fixed local
time-step functions and their states. Both sides consume the previous
tick's messages; there is no instantaneous circular dependency. -/
structure Tick (L R X Y : Type) where
  leftTick : L → Y → L × X
  rightTick : R → X → R × Y

def TimedState (L R X Y : Type) := (L × R) × (X × Y)

def tick {L R X Y : Type} (t : Tick L R X Y)
    (s : TimedState L R X Y) : TimedState L R X Y :=
  let lx := t.leftTick s.1.1 s.2.2
  let ry := t.rightTick s.1.2 s.2.1
  ((lx.1, ry.1), (lx.2, ry.2))

theorem tickJoin {L R X Y : Type} (t : Tick L R X Y)
    (l l' : L) (r r' : R) (x x' : X) (y y' : Y)
    (h : t.leftTick l y = (l',x'))
    (k : t.rightTick r x = (r',y')) :
    tick t ((l,r),(x,y)) = ((l',r'),(x',y')) := by
  simp [tick,h,k]

def timeline {L R X Y : Type} : List (Tick L R X Y) →
    TimedState L R X Y → List (TimedState L R X Y)
  | [], _ => []
  | t::ts, s => tick t s :: timeline ts (tick t s)

inductive TimedFits {L R X Y : Type} : List (Tick L R X Y) →
    TimedState L R X Y → List (TimedState L R X Y) → Prop
  | done (s : TimedState L R X Y) : TimedFits [] s []
  | next {t : Tick L R X Y} {ts s s' ss} :
      tick t s = s' → TimedFits ts s' ss →
      TimedFits (t::ts) s (s'::ss)

theorem timelineExact {L R X Y : Type}
    {ts : List (Tick L R X Y)} {s : TimedState L R X Y}
    {ss : List (TimedState L R X Y)} (h : TimedFits ts s ss) :
    timeline ts s = ss := by
  induction h with
  | done s => rfl
  | next e rest ih => simp [timeline,e,ih]

theorem timelineUnique {L R X Y : Type}
    {ts : List (Tick L R X Y)} {s : TimedState L R X Y}
    {ss zs : List (TimedState L R X Y)}
    (h : TimedFits ts s ss) (g : TimedFits ts s zs) : ss = zs :=
  (timelineExact h).symm.trans (timelineExact g)

end PNPSweepSpatialJoin
