import Mathlib
import Welds.PNPFixedSourceGainExact
import Welds.PNPSemanticFibreSpliceExact

namespace PNPModelCountLocalReceipt
open PNPFixedSourceGain

/-- Coprime markers larger than all original model counts cannot collide. -/
theorem markerDistinct (a b t u : Nat) (cop : Nat.Coprime a b)
    (hu : 0 < u) (large : u < a) : a*t ≠ b*u := by
  intro eq
  have dvd : a ∣ b*u := ⟨t, eq.symm⟩
  have du : a ∣ u := cop.dvd_of_dvd_mul_left dvd
  exact (Nat.not_le_of_gt large) (Nat.le_of_dvd hu du)

/-- The unit guess need not be fully pinned: all true coordinates
must have positive units, and false coordinates cannot have one. -/
theorem partialGuess (F : CNF n) (x : Assignment n) (h : Sat F x)
    (truePins : ∀ i, x i = true → [(i,true)] ∈ F) : guess F = x := by
  funext i
  cases hx : x i
  · have hn : [(i,true)] ∉ F := by
      intro hm
      obtain ⟨p,hp,he⟩ := h _ hm
      have ep : p = (i,true) := by simpa using hp
      subst p
      simp [hx] at he
    simp [guess,hn,hx]
  · simp [guess,truePins i hx,hx]

def partialRaw {n : Nat} (fallback : CNF n → Option (Assignment n))
    (F : CNF n) : Option (Assignment n) :=
  if eval F (guess F) then some (guess F) else fallback F

theorem partialAnchor {n : Nat} (fallback : CNF n → Option (Assignment n))
    (F : CNF n) (x : Assignment n) (h : Sat F x)
    (truePins : ∀ i, x i = true → [(i,true)] ∈ F) :
    run (partialRaw fallback) F = some x := by
  have eg := partialGuess F x h truePins
  have hv : eval F (guess F) = true := by
    rw [eg]
    exact (eval_exact F x).2 h
  have hx : eval F x = true := (eval_exact F x).2 h
  simp [run,partialRaw,eg,hx]

/-- Local frame: a genuine bounded window leaves all outside cells
unchanged. Matching incoming full frames and outgoing local frames
then reconstruct the same full end, even for a different donor. -/
theorem localFrame {C V : Type} (win : C → Bool)
    (beforeA beforeB afterA afterB : C → V)
    (before : beforeA = beforeB)
    (inside : ∀ c, win c = true → afterA c = afterB c)
    (frameA : ∀ c, win c = false → afterA c = beforeA c)
    (frameB : ∀ c, win c = false → afterB c = beforeB c) :
    afterA = afterB := by
  funext c
  cases h : win c
  · exact (frameA c h).trans ((congrFun before c).trans (frameB c h).symm)
  · exact inside c h

/-- Local receipts are recovered from the original output word, so
choices associated with different receipt vectors do not overlap. -/
theorem receiptSigmaInjective {R W : Type} {D : R → Type}
    (assemble : (Σ r, D r) → W) (receipt : W → R)
    (recover : ∀ r d, receipt (assemble ⟨r,d⟩) = r)
    (within : ∀ r, Function.Injective (fun d : D r => assemble ⟨r,d⟩)) :
    Function.Injective assemble := by
  rintro ⟨r,d⟩ ⟨s,e⟩ h
  have rs : r = s := (recover r d).symm.trans
    ((congrArg receipt h).trans (recover s e))
  subst s
  have de : d = e := within r h
  subst e
  rfl

/-- Cardinality of the disjoint union of locally reopenable products.
No free receipt acquisition or time lower bound is asserted. -/
theorem receiptCapacity {R W : Type} {D : R → Type}
    [Fintype R] [Fintype W] [∀ r, Fintype (D r)]
    (accepted : Finset W) (assemble : (Σ r, D r) → W)
    (receipt : W → R)
    (recover : ∀ r d, receipt (assemble ⟨r,d⟩) = r)
    (within : ∀ r, Function.Injective (fun d : D r => assemble ⟨r,d⟩))
    (sound : ∀ d, assemble d ∈ accepted) :
    Fintype.card (Σ r, D r) ≤ accepted.card := by
  exact PNPSemanticFibreSplice.spliceCard accepted assemble
    (receiptSigmaInjective assemble receipt recover within) sound

/-- Backward live-set transport. Only written live coordinates need
an outgoing receipt; live untouched coordinates use the incoming frame. -/
theorem liveFrame {C V : Type} (written live : C → Bool)
    (beforeA beforeB afterA afterB : C → V)
    (incoming : ∀ c, live c = true → written c = false →
      beforeA c = beforeB c)
    (outgoing : ∀ c, live c = true → written c = true →
      afterA c = afterB c)
    (frameA : ∀ c, written c = false → afterA c = beforeA c)
    (frameB : ∀ c, written c = false → afterB c = beforeB c) :
    ∀ c, live c = true → afterA c = afterB c := by
  intro c hl
  cases hw : written c
  · exact (frameA c hw).trans ((incoming c hl hw).trans (frameB c hw).symm)
  · exact outgoing c hl hw

end PNPModelCountLocalReceipt
