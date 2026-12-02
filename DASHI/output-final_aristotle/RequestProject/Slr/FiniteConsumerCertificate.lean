import RequestProject.Slr.DocumentQuerySound

/-!
Finite, query-indexed consumer descent for a source-indexed semantic fibre.

The checker is executable with decidable reading and answer equality. Its
soundness theorem is kernel-visible. It does NOT assert that the finite rows
enumerate the entire production semantic fibre: completeness is an explicit
proof input. No Rust success marker, QID or parser span can replace that proof.

Agda owners: DASHI.Core.ConsumerDescentMinimalObserverExact and
DASHI.Reasoning.SemanticConsumerRelativeClosureExact.
-/

namespace Wikidata
namespace Slr
namespace FiniteConsumer

/-- Check that one consumer returns the same result on all listed readings.
    The supplied list is NOT assumed to be semantically exhaustive. -/
def checkConstant {Reading Answer : Type}
    [DecidableEq Answer]
    (readings : List Reading) (answer : Reading → Answer) : Bool :=
  readings.all (fun x =>
    readings.all (fun y => decide (answer x = answer y)))

/-- If the executable test succeeds, answers agree on its concrete rows. -/
theorem checkConstant_sound {Reading Answer : Type}
    [DecidableEq Answer]
    (readings : List Reading) (answer : Reading → Answer)
    (h : checkConstant readings answer = true) :
    ∀ x ∈ readings, ∀ y ∈ readings, answer x = answer y := by
  simp only [checkConstant, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- Exhaustive enumeration is supplied as a proof, not inferred from a
    candidate count or the absence of reported parser failures. -/
structure CompleteEnumeration
    {Source Observation Reading Query Answer : Type}
    (m : DocumentQueryModel Source Observation Reading Query Answer)
    (observation : Observation) where
  readings : List Reading
  complete : ∀ r, m.live observation r → r ∈ readings

/-- Convert a successful finite consumer check into closure over every
    production-live reading, *provided* the enumerator has a completeness
    witness. This is the crucial input that PR #112 does not yet supply. -/
theorem completeFiniteFibreConsumerClosed
    {Source Observation Reading Query Answer : Type}
    [DecidableEq Answer]
    (m : DocumentQueryModel Source Observation Reading Query Answer)
    (o : Observation) (q : Query)
    (rows : CompleteEnumeration m o)
    (h : checkConstant rows.readings (fun r => m.readingAnswer r q) = true) :
    ∀ x, m.live o x → ∀ y, m.live o y →
      m.readingAnswer x q = m.readingAnswer y q := by
  intro x hx y hy
  exact checkConstant_sound rows.readings
    (fun r => m.readingAnswer r q) h x
    (rows.complete x hx) y (rows.complete y hy)

/-- Construct an actual SourceQueryLicence from the checked finite-fibre
    result, its independent completeness proof and the separate
    source-to-reading correspondence. No semantic premise is synthesized
    from the output of SLR or from a string-valued review reference. -/
def licenceOfCompleteFiniteCheck
    {Source Observation Reading Query Answer : Type}
    [DecidableEq Answer]
    (m : DocumentQueryModel Source Observation Reading Query Answer)
    (source : Source) (q : Query) (o : Observation)
    (sourceEq : o = m.observe source)
    (rows : CompleteEnumeration m o)
    (chosen : Reading) (chosenLive : m.live o chosen)
    (factor :
      ∀ otherSource, m.observe otherSource = o →
        m.documentAnswer otherSource q = m.readingAnswer chosen q)
    (checked :
      checkConstant rows.readings (fun r => m.readingAnswer r q) = true) :
    SourceQueryLicence m source q where
  observation := o
  sameProducedObservation := sourceEq
  chosenReading := chosen
  chosenIsLive := chosenLive
  consumerFactorises := factor
  consumerClosed := by
    intro reading live
    exact completeFiniteFibreConsumerClosed m o q rows checked
      reading live chosen chosenLive

/-- A real production-live reading omitted from a finite Rust enumeration
is an exact obstruction to claiming that enumeration complete. This is the
fibre-coverage negative gate, not a heuristic based on candidate counts. -/
theorem omittedLiveReadingBlocksCompleteness
    {Source Observation Reading Query Answer : Type}
    (m : DocumentQueryModel Source Observation Reading Query Answer)
    (o : Observation) (readings : List Reading)
    (missing : Reading)
    (stillLive : m.live o missing)
    (omitted : missing ∉ readings) :
    ¬ ∃ rows : CompleteEnumeration m o, rows.readings = readings := by
  rintro ⟨rows, hRows⟩
  apply omitted
  simpa [hRows] using rows.complete missing stillLive

/-- Consumer-local projection avoids enumerating an entire dependent product.
The recorded coordinate domain may strictly overapproximate the admissible
readings. Constancy on the envelope descends to every live reading provided
the original producer supplies coverage and a query-factorisation witness. -/
theorem projectedEnvelopeConsumerClosed
    {Reading Coordinate Answer : Type} [DecidableEq Answer]
    (live : Reading → Prop) (project : Reading → Coordinate)
    (domain : List Coordinate) (evaluate : Coordinate → Answer)
    (answer : Reading → Answer)
    (coverage : ∀ r, live r → project r ∈ domain)
    (factor : ∀ r, live r → answer r = evaluate (project r))
    (checked : checkConstant domain evaluate = true) :
    ∀ x, live x → ∀ y, live y → answer x = answer y := by
  intro x hx y hy
  rw [factor x hx, factor y hy]
  exact checkConstant_sound domain evaluate checked _ (coverage x hx) _ (coverage y hy)

/-- The original query licence can be inhabited without materialising the
Cartesian product. An inhabited live fibre and the source-meaning
correspondence are still independent necessary inputs. -/
def licenceOfProjectedEnvelope
    {Source Observation Reading Query Answer Coordinate : Type}
    [DecidableEq Answer]
    (m : DocumentQueryModel Source Observation Reading Query Answer)
    (source : Source) (q : Query) (o : Observation)
    (sourceEq : o = m.observe source)
    (chosen : Reading) (chosenLive : m.live o chosen)
    (project : Reading → Coordinate) (domain : List Coordinate)
    (evaluate : Coordinate → Answer)
    (coverage : ∀ r, m.live o r → project r ∈ domain)
    (queryFactor : ∀ r, m.live o r → m.readingAnswer r q = evaluate (project r))
    (sourceFactor : ∀ otherSource, m.observe otherSource = o →
      m.documentAnswer otherSource q = m.readingAnswer chosen q)
    (checked : checkConstant domain evaluate = true) :
    SourceQueryLicence m source q where
  observation := o
  sameProducedObservation := sourceEq
  chosenReading := chosen
  chosenIsLive := chosenLive
  consumerFactorises := sourceFactor
  consumerClosed := by
    intro r hr
    exact projectedEnvelopeConsumerClosed (m.live o) project domain evaluate
      (fun x => m.readingAnswer x q) coverage queryFactor checked
      r hr chosen chosenLive


/-- Reverse-solve a nonconstant projected fibre to concrete coordinates.
    This is an envelope obstruction, not necessarily a live-reading
    counterexample until both coordinates have live preimages. -/
theorem projectedEnvelopeDisagreement
    {Coordinate Answer : Type} [DecidableEq Answer]
    (domain : List Coordinate) (evaluate : Coordinate → Answer)
    (failed : checkConstant domain evaluate = false) :
    ∃ x ∈ domain, ∃ y ∈ domain, evaluate x ≠ evaluate y := by
  classical
  by_cases hex : ∃ x ∈ domain, ∃ y ∈ domain, evaluate x ≠ evaluate y
  · exact hex
  · have all : ∀ x ∈ domain, ∀ y ∈ domain, evaluate x = evaluate y := by
      intro x hx y hy
      by_cases heq : evaluate x = evaluate y
      · exact heq
      · exact (hex ⟨x, hx, y, hy, heq⟩).elim
    have ok : checkConstant domain evaluate = true := by
      simpa only [checkConstant, List.all_eq_true, decide_eq_true_eq] using all
    rw [ok] at failed
    cases failed

/-- Exact live preimages turn an envelope disagreement into a genuine
    consumer non-descent witness, not merely a resource-pruning residual. -/
theorem projectedLiveDisagreementBlocksLicence
    {S O R Q A C : Type}
    {m : DocumentQueryModel S O R Q A}
    {s : S} {q : Q}
    (project : R → C) (evaluate : C → A)
    (factor : ∀ r, m.live (m.observe s) r →
      m.readingAnswer r q = evaluate (project r))
    (x y : R) (hx : m.live (m.observe s) x)
    (hy : m.live (m.observe s) y)
    (different : evaluate (project x) ≠ evaluate (project y)) :
    ¬ Nonempty (SourceQueryLicence m s q) := by
  apply incompatibleLiveReadingsBlockQueryLicence x y hx hy
  rw [factor x hx, factor y hy]
  exact different

/-- Compose two coordinate projections without materialising the original
    Cartesian reading space. This supplies the forward/reverse descent
    weld for successive actor, role, time and scope projections. -/
theorem composedEnvelopeConsumerClosed
    {R C D A : Type} [DecidableEq A]
    (live : R → Prop) (project : R → C) (reduce : C → D)
    (domain : List D) (evaluate : D → A) (answer : R → A)
    (coverage : ∀ r, live r → reduce (project r) ∈ domain)
    (factor : ∀ r, live r → answer r = evaluate (reduce (project r)))
    (checked : checkConstant domain evaluate = true) :
    ∀ x, live x → ∀ y, live y → answer x = answer y :=
  projectedEnvelopeConsumerClosed live (fun r => reduce (project r))
    domain evaluate answer coverage factor checked

/-- Exact restriction/recomposition: a retained answer may be reused only
with a pointwise transport witness. The refreshed side must be checked
against the successor evaluator. No claim that the declared dependency
restriction or the successor domain is complete follows from this lemma. -/
theorem retainedRefreshCheckParity
    {C A : Type} [DecidableEq A]
    (domain : List C) (dirty : C → Prop) [DecidablePred dirty]
    (old fresh rebuild : C → A)
    (retain : ∀ c ∈ domain, ¬ dirty c → old c = rebuild c)
    (refresh : ∀ c ∈ domain, dirty c → fresh c = rebuild c) :
    checkConstant domain (fun c => if dirty c then fresh c else old c) =
      checkConstant domain rebuild := by
  have same : ∀ c ∈ domain,
      (if dirty c then fresh c else old c) = rebuild c := by
    intro c hc
    by_cases h : dirty c
    · simpa [h] using refresh c hc h
    · simpa [h] using retain c hc h
  cases hCached : checkConstant domain (fun c => if dirty c then fresh c else old c) <;>
    cases hFull : checkConstant domain rebuild
  · rfl
  · exfalso
    have ok : checkConstant domain (fun c => if dirty c then fresh c else old c) = true := by
      simp only [checkConstant, List.all_eq_true, decide_eq_true_eq]
      intro x hx y hy
      rw [same x hx, same y hy]
      exact checkConstant_sound domain rebuild hFull x hx y hy
    rw [hCached] at ok
    cases ok
  · exfalso
    have ok : checkConstant domain rebuild = true := by
      simp only [checkConstant, List.all_eq_true, decide_eq_true_eq]
      intro x hx y hy
      have h := checkConstant_sound domain
        (fun c => if dirty c then fresh c else old c) hCached x hx y hy
      simpa only [same x hx, same y hy] using h
    rw [hFull] at ok
    cases ok
  · rfl

/-- Recompose disjoint retained/refreshed answer support using a common
anchor. Coverage and factorisation are still independent successor inputs.
The anchor may not be used to infer existence of a live reading. -/
theorem incrementalEnvelopeConsumerClosed
    {R C A : Type}
    (live : R → Prop) (project : R → C)
    (retained refreshed : List C) (evaluate : C → A) (answer : R → A)
    (anchor : A)
    (cover : ∀ r, live r → project r ∈ retained ∨ project r ∈ refreshed)
    (factor : ∀ r, live r → answer r = evaluate (project r))
    (retainPaid : ∀ c ∈ retained, evaluate c = anchor)
    (refreshPaid : ∀ c ∈ refreshed, evaluate c = anchor) :
    ∀ x, live x → ∀ y, live y → answer x = answer y := by
  have paid : ∀ r, live r → answer r = anchor := by
    intro r hr
    rw [factor r hr]
    rcases cover r hr with h | h
    · exact retainPaid (project r) h
    · exact refreshPaid (project r) h
  intro x hx y hy
  exact (paid x hx).trans (paid y hy).symm

/-- Construct the existing source licence directly from the incremental
partition. The source owner supplies coverage, factorisation and a live
witness; the retained and refreshed proofs need not rerun the full checker.
A shared answer alone is not evidence of source correspondence. -/
def licenceOfIncrementalEnvelope
    {S O R Q A C : Type}
    (m : DocumentQueryModel S O R Q A)
    (source : S) (q : Q) (o : O)
    (sourceEq : o = m.observe source)
    (chosen : R) (chosenLive : m.live o chosen)
    (project : R → C) (retained refreshed : List C)
    (evaluate : C → A) (anchor : A)
    (cover : ∀ r, m.live o r → project r ∈ retained ∨ project r ∈ refreshed)
    (queryFactor : ∀ r, m.live o r → m.readingAnswer r q = evaluate (project r))
    (sourceFactor : ∀ otherSource, m.observe otherSource = o →
      m.documentAnswer otherSource q = m.readingAnswer chosen q)
    (retainPaid : ∀ c ∈ retained, evaluate c = anchor)
    (refreshPaid : ∀ c ∈ refreshed, evaluate c = anchor) :
    SourceQueryLicence m source q where
  observation := o
  sameProducedObservation := sourceEq
  chosenReading := chosen
  chosenIsLive := chosenLive
  consumerFactorises := sourceFactor
  consumerClosed := by
    intro r hr
    exact incrementalEnvelopeConsumerClosed (m.live o) project retained refreshed
      evaluate (fun x => m.readingAnswer x q) anchor cover queryFactor
      retainPaid refreshPaid r hr chosen chosenLive

/-- The actual changed output cannot be outside a sound dirty restriction.
This is the reverse direction used to audit retained-certificate transport;
it does not imply every dirty row must change. -/
theorem changedAnswerRequiresDirty
    {C A : Type} (domain : List C) (dirty : C → Prop)
    (old rebuild : C → A)
    (transport : ∀ c ∈ domain, ¬ dirty c → old c = rebuild c)
    (c : C) (member : c ∈ domain) (changed : old c ≠ rebuild c) :
    dirty c := by
  classical
  by_contra clean
  exact changed (transport c member clean)

/-- A retained coordinate can use an earlier evaluation when the original
projection input is equal. Digest equality is deliberately not a premise:
the producer must supply actual input equality or separately checked transport.
This is the factor-local instance of retainedRefreshCheckParity. -/
theorem retainedProjectionOfEqualInput
    {I A : Type} (evaluate : I → A) (before after : I) (cached : A)
    (oldChecked : cached = evaluate before)
    (inputTransport : before = after) :
    cached = evaluate after :=
  oldChecked.trans (congrArg evaluate inputTransport)

/-- A changed projection necessarily changes an original input, for a fixed
evaluator. A changed input need not change the answer. -/
theorem changedProjectionRequiresChangedInput
    {I A : Type} (evaluate : I → A) (before after : I)
    (changed : evaluate before ≠ evaluate after) : before ≠ after := by
  intro same
  exact changed (congrArg evaluate same)

/-- The original licence, constructed from an actually transported retained
partition and freshly checked successor partition. The input type is the
original proof-relevant projection input, not a digest or receipt string.
The source owner must still pay coverage, factorisation and inhabitation. -/
def licenceOfTransportedIncrementalEnvelope
    {S O R Q A C I : Type}
    (m : DocumentQueryModel S O R Q A)
    (source : S) (q : Q) (o : O)
    (sourceEq : o = m.observe source)
    (chosen : R) (chosenLive : m.live o chosen)
    (project : R → C) (retained refreshed : List C)
    (oldInput successorInput : C → I) (evalInput : I → A)
    (anchor : A)
    (cover : ∀ r, m.live o r → project r ∈ retained ∨ project r ∈ refreshed)
    (queryFactor : ∀ r, m.live o r →
      m.readingAnswer r q = evalInput (successorInput (project r)))
    (sourceFactor : ∀ otherSource, m.observe otherSource = o →
      m.documentAnswer otherSource q = m.readingAnswer chosen q)
    (oldPaid : ∀ c ∈ retained, evalInput (oldInput c) = anchor)
    (transport : ∀ c ∈ retained, oldInput c = successorInput c)
    (refreshPaid : ∀ c ∈ refreshed, evalInput (successorInput c) = anchor) :
    SourceQueryLicence m source q :=
  licenceOfIncrementalEnvelope m source q o sourceEq chosen chosenLive project
    retained refreshed (fun c => evalInput (successorInput c)) anchor
    cover queryFactor sourceFactor
    (by
      intro c hc
      rw [← transport c hc]
      exact oldPaid c hc)
    refreshPaid

/-- A successor with two incompatible live readings cannot consume any old
licence as a successor licence. Restoration of an earlier observation is
not a proof that the current live fibre is covered. -/
theorem successorDisagreementRequiresWithdrawal
    {S O R Q A : Type}
    {m : DocumentQueryModel S O R Q A} {s : S} {q : Q}
    (x y : R)
    (hx : m.live (m.observe s) x) (hy : m.live (m.observe s) y)
    (different : m.readingAnswer x q ≠ m.readingAnswer y q) :
    ¬ Nonempty (SourceQueryLicence m s q) := by
  exact incompatibleLiveReadingsBlockQueryLicence x y hx hy different

end FiniteConsumer
end Slr
end Wikidata
