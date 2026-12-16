import RequestProject.Slr.WorldSemanticFibre

/-! Golden contract for the explicit Abstract AST argument projection.
This is not the meaning or execution of a Wikifunctions implementation.
External dynamic dependencies and runtime interpretation must be paid
separately. -/
namespace Wikidata.Slr.AbstractConstructorConsumer

structure OccupationCoordinate where
  subject : String
  countries : List String
  occupations : List String
  deriving DecidableEq, Repr

structure OfficeDetail where
  office : String
  ordinal : Nat
  startYear : Nat
  endYear : Nat
  deriving DecidableEq, Repr

structure Completion where
  explicit : OccupationCoordinate
  officeDetail : Option OfficeDetail
  deriving DecidableEq, Repr

def observation (c : Completion) : OccupationCoordinate := c.explicit

def q207Explicit : OccupationCoordinate := ⟨"Q207", ["Q30"], ["Q30461"]⟩

def office : OfficeDetail := ⟨"Q11696", 43, 2001, 2009⟩

/-- Reverse-solve: the explicit argument projection does not determine
    the office detail across possible completions. Neither completion
    asserts the actual historical truth or actual function output. -/
theorem occupationDoesNotDetermineOffice :
    ¬ (∃ f : OccupationCoordinate → Option OfficeDetail,
        ∀ c : Completion, f (observation c) = c.officeDetail) := by
  rintro ⟨f,h⟩
  have a := h ⟨q207Explicit, none⟩
  have b := h ⟨q207Explicit, some office⟩
  change f q207Explicit = none at a
  change f q207Explicit = some office at b
  have impossible := a.symm.trans b
  cases impossible

/-- A partial native interpretation coordinate has either a real answer or
a hold. The projection is justified on every live reading, not by equality
of the finite JSON branch outputs. Reuse the existing projected envelope
closure theorem at Option Answer; source factorisation remains separate. -/
def licenceOfEvaluatedInterpretations
    {S O R Q A C : Type} [DecidableEq A]
    (m : DocumentQueryModel S O R Q A)
    (s : S) (q : Q) (chosen : R)
    (chosenLive : m.live (m.observe s) chosen)
    (project : R → C) (domain : List C) (evaluate : C → Option A)
    (coverage : ∀ r, m.live (m.observe s) r → project r ∈ domain)
    (evaluationFactor : ∀ r, m.live (m.observe s) r →
      some (m.readingAnswer r q) = evaluate (project r))
    (sourceFactor : ∀ t, m.observe t = m.observe s →
      m.documentAnswer t q = m.readingAnswer chosen q)
    (checked : FiniteConsumer.checkConstant domain evaluate = true) :
    SourceQueryLicence m s q where
  observation := m.observe s
  sameProducedObservation := rfl
  chosenReading := chosen
  chosenIsLive := chosenLive
  consumerFactorises := sourceFactor
  consumerClosed := by
    intro r hr
    have h := FiniteConsumer.projectedEnvelopeConsumerClosed
      (m.live (m.observe s)) project domain evaluate
      (fun x => some (m.readingAnswer x q)) coverage evaluationFactor checked
      r hr chosen chosenLive
    exact Option.some.inj h

/-- A concrete live preimage of a held interpretation obstructs the required
evaluation factor. Equality of two held results cannot license a query. -/
theorem liveHoldBlocksEvaluationFactor
    {R C A : Type} (live : R → Prop) (project : R → C)
    (evaluate : C → Option A) (answer : R → A)
    (r : R) (hr : live r) (held : evaluate (project r) = none) :
    ¬ (∀ x, live x → some (answer x) = evaluate (project x)) := by
  intro factor
  have h := (factor r hr).trans held
  cases h

/-- Reverse discriminator: distinct available outputs on two witnessed live
interpretations rule out a licence, even if other arms are unobserved. -/
theorem evaluatedLiveDisagreementBlocksLicence
    {S O R Q A C : Type}
    {m : DocumentQueryModel S O R Q A} {s : S} {q : Q}
    (project : R → C) (evaluate : C → Option A)
    (factor : ∀ r, m.live (m.observe s) r →
      some (m.readingAnswer r q) = evaluate (project r))
    (x y : R) (hx : m.live (m.observe s) x)
    (hy : m.live (m.observe s) y)
    (different : evaluate (project x) ≠ evaluate (project y)) :
    ¬ Nonempty (SourceQueryLicence m s q) := by
  apply incompatibleLiveReadingsBlockQueryLicence x y hx hy
  intro h
  apply different
  rw [← factor x hx, ← factor y hy, h]

end Wikidata.Slr.AbstractConstructorConsumer

#print axioms Wikidata.Slr.AbstractConstructorConsumer.occupationDoesNotDetermineOffice

#print axioms Wikidata.Slr.AbstractConstructorConsumer.licenceOfEvaluatedInterpretations
#print axioms Wikidata.Slr.AbstractConstructorConsumer.liveHoldBlocksEvaluationFactor
#print axioms Wikidata.Slr.AbstractConstructorConsumer.evaluatedLiveDisagreementBlocksLicence
