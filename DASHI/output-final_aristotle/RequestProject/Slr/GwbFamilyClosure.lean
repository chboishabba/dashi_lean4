import RequestProject.Slr.RelationalObservedMeet
import RequestProject.Slr.GwbRealSourceConsumer

/-! Independent finite checker for the native reciprocal residual closure.
The original family and derived closure are separate inputs. This is a
recorded-coordinate theorem, not an independent interpretation of English
or evidence of world event identity. Reuse the existing finite descent
and original-source counterexample owners. -/
namespace Wikidata.Slr.GwbFamilyClosure
open Lean

structure ResidualOccurrence where
  comparison : String
  ordinal : Nat
  leftSelector : String
  rightSelector : String
  residual : String
  deriving DecidableEq, Repr

def key (r : ResidualOccurrence) : String × Nat := (r.comparison, r.ordinal)

def checkPartition (original expanded : List ResidualOccurrence) : Bool :=
  decide (original.map key).Nodup &&
  decide (expanded.map key).Nodup &&
  original.all (fun r => decide (r ∈ expanded)) &&
  expanded.all (fun r => decide (r ∈ original))

/-- Bidirectional incidence and multiplicity preservation; no quotient
of two identical-looking residual bodies at different ordinals. -/
theorem checkedPartitionSound (original expanded : List ResidualOccurrence)
    (h : checkPartition original expanded = true) :
    (original.map key).Nodup ∧ (expanded.map key).Nodup ∧
      (∀ r ∈ original, r ∈ expanded) ∧ (∀ r ∈ expanded, r ∈ original) := by
  simpa only [checkPartition, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] using h

private def obj (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption
private def str (j : Json) (k : String) : Option String :=
  (j.getObjValAs? String k).toOption
private def nat (j : Json) (k : String) : Option Nat :=
  (j.getObjValAs? Nat k).toOption
private def bool (j : Json) (k : String) : Option Bool :=
  (j.getObjValAs? Bool k).toOption
private def rows (j : Json) (k : String) : Option (List Json) :=
  ((j.getObjValAs? (Array Json) k).toOption).map Array.toList

private def originalPair (p : Json) : Option (List ResidualOccurrence) := do
  let c ← obj p "comparison"
  let ref ← str c "comparison_ref"
  let l ← str p "left_selector_ref"
  let r ← str p "right_selector_ref"
  let rs ← rows c "residuals"
  pure (rs.zipIdx.map fun (v, i) => ⟨ref, i, l, r, v.compress⟩)

private def decodeMember (m : Json) : Option ResidualOccurrence := do
  if bool m "residual_paid" != some false then none else
  pure ⟨← str m "comparison_ref", ← nat m "ordinal",
    ← str m "left_selector_ref", ← str m "right_selector_ref",
    (← obj m "exact_residual").compress⟩

private def orbitKey (m : Json) : Option (String × String × String × String × String × String) := do
  let l ← str m "left_selector_ref"
  let r ← str m "right_selector_ref"
  let residual ← obj m "exact_residual"
  let kind ← str residual "kind"
  let obligation ← str residual "obligation_ref"
  let a ← obj residual "left_ref"
  let b ← obj residual "right_ref"
  if l == r then none
  else if l < r then pure (l, r, kind, obligation, a.compress, b.compress)
  else pure (r, l, kind, obligation, b.compress, a.compress)

private def decodeOrbit (row : Json) : Option (List ResidualOccurrence) := do
  let o ← obj row "orbit"
  let members ← rows o "members"
  let first ← members.head?
  let coordinate ← orbitKey first
  if !(members.all fun m => orbitKey m == some coordinate) then none else do
    let ms ← members.mapM decodeMember
    let forward := members.filter fun m => bool m "forward" == some true
    let backward := members.filter fun m => bool m "forward" == some false
    let f := forward.length
    let b := backward.length
    let status := if f == 1 && b == 1 then "exact_reverse_coordinate_pair"
      else if (f == 1 && b == 0) || (f == 0 && b == 1) then "directional_singleton"
      else "ambiguous_multiplicity"
    if f+b != members.length ||
        !(members.all fun m => match str m "left_selector_ref", str m "right_selector_ref" with
          | some l, some r => bool m "forward" == some (decide (l < r))
          | _, _ => false) ||
        nat o "forward_count" != some f || nat o "backward_count" != some b ||
        str o "coordinate_status" != some status ||
        bool o "residual_paid" != some false ||
        bool o "semantic_equivalence_paid" != some false ||
        bool row "semantic_residual_paid" != some false ||
        bool row "identity_paid" != some false then none else pure ms

def decodePartition (family closure : Json) :
    Option (List ResidualOccurrence × List ResidualOccurrence) := do
  let p ← obj family "projection"
  let original ← (← rows p "directed_comparisons").mapM originalPair
  let reviewRows ← rows closure "review_rows"
  let expanded ← reviewRows.mapM decodeOrbit
  let old := original.flatten
  let new := expanded.flatten
  if str closure "schema" != some "slr.family-closure.v1" ||
      str family "family_ref" != str closure "family_ref" ||
      str p "consumer_ref" != str closure "consumer_ref" ||
      nat closure "orbit_count" != some reviewRows.length ||
      nat closure "residual_occurrence_count" != some old.length ||
      bool closure "candidate_only" != some true ||
      bool closure "identity_paid" != some false ||
      bool closure "world_truth_paid" != some false ||
      bool closure "formal_consumer_equivalence_paid" != some false
  then none else pure (old, new)

def checkClosure (family closure : Json) : Bool :=
  match decodePartition family closure with
  | some (original, expanded) => checkPartition original expanded
  | none => false

theorem decodedClosureRetainsAll (family closure : Json)
    (original expanded : List ResidualOccurrence)
    (decoded : decodePartition family closure = some (original, expanded))
    (checked : checkClosure family closure = true) :
    (original.map key).Nodup ∧ (expanded.map key).Nodup ∧
      (∀ r ∈ original, r ∈ expanded) ∧ (∀ r ∈ expanded, r ∈ original) := by
  have h : checkPartition original expanded = true := by
    simpa [checkClosure, decoded] using checked
  exact checkedPartitionSound original expanded h

/-- Independent recorded dependency query. It distinguishes original
root and embedded heads but does not identify the meaning of the clause. -/
def isRootHead (dependency : String) : Bool := dependency == "ROOT"

theorem rootXcompRecordedDifferent :
    isRootHead "ROOT" ≠ isRootHead "xcomp" := by decide

theorem rootXcompCannotFactorThroughEqualSurface (surface : String) :
    ¬ ∃ consumer : String → Bool,
      consumer surface = isRootHead "ROOT" ∧ consumer surface = isRootHead "xcomp" := by
  rintro ⟨consumer, left, right⟩
  exact rootXcompRecordedDifferent (left.symm.trans right)

/-- Reopen the exact selected head from the original native factor inverse,
with the original family's predicate coordinate and parser metadata. -/
def headDependency (family closure : Json) (selector : String) : Option (String × String) := do
  let p ← obj family "projection"
  let old ← rows p "sources"
  let new ← rows closure "sources"
  let [a] := old.filter (fun s => str s "selector_ref" == some selector) | none
  let [b] := new.filter (fun s => str s "selector_ref" == some selector) | none
  let observation ← obj a "observation"
  if obj b "observation" != some observation then none else do
    let head ← str observation "predicate_candidate_ref"
    let factors ← rows b "original_batch_factors"
    let [f] := factors.filter (fun v => str v "factor_ref" == some head) | none
    let dependency ← str f "dependency"
    let literal ← str f "literal"
    let metadata ← (observation.getObjValAs? (Array String) "native_metadata_refs").toOption
    if bool f "selected_head_or_child" == some true &&
        metadata.contains ("syntax:predicate-dependency:" ++ dependency)
    then some (literal, dependency) else none

def checkRootDisagreement (family closure : Json) (a b : String) : Bool :=
  match headDependency family closure a, headDependency family closure b with
  | some (x, p), some (y, q) =>
      a != b && x == y && isRootHead p != isRootHead q
  | _, _ => false


/-- Scoped finite protection, not global ActiveProtected completeness.
The independently exported original open-obligation inventory is the left
input; the capsule's declared retained refs are the right input. -/
def checkProtectedRefs (original retained : List String) : Bool :=
  decide original.Nodup && decide retained.Nodup &&
  original.all (fun r => decide (r ∈ retained)) &&
  retained.all (fun r => decide (r ∈ original))

theorem checkedProtectedRefsSound (original retained : List String)
    (h : checkProtectedRefs original retained = true) :
    original.Nodup ∧ retained.Nodup ∧
      (∀ r ∈ original, r ∈ retained) ∧ (∀ r ∈ retained, r ∈ original) := by
  simpa only [checkProtectedRefs, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, and_assoc] using h

/-- An unlocated obligation is still protected. A missing protected
coordinate is a direct falsifier, regardless of routing support or count. -/
theorem omittedProtectedRefRejects (original retained : List String)
    (r : String) (active : r ∈ original) (omitted : r ∉ retained) :
    checkProtectedRefs original retained ≠ true := by
  intro h
  exact omitted ((checkedProtectedRefsSound original retained h).2.2.1 r active)

private def protectedStrings (j : Json) (k : String) : Option (List String) :=
  ((j.getObjValAs? (Array String) k).toOption).map Array.toList

/-- Reconstruct from a separately supplied original formal frontier.
Compare the original demand, obligation, route/evidence/payment bodies
exactly; do not infer proof authentication from their historical pointers.
The original inventory must itself be independently sourced; a copy
extracted from the candidate capsule is not independent acceptance. -/
def decodeScopedProtection (original envelope : Json) :
    Option (List String × List String) := do
  let body ← obj envelope "capsule"
  let formal ← obj body "formal_frontier"
  let header ← obj body "header"
  let trigger ← obj envelope "trigger"
  let obligations ← rows original "obligations"
  if !(obligations.all fun o => (bool o "is_open").isSome) then none else do
    let active ← (obligations.filter fun o => bool o "is_open" == some true).mapM
      (fun o => str o "obligation_ref")
    let retained ← protectedStrings formal "protected_open_obligation_refs"
    let selected ← str trigger "obligation_ref"
    if str original "schema" != some "slr.source-report-observed-formal-frontier.v1" ||
        str envelope "schema" != some "slr.scoped-state-capsule-envelope.v1" ||
        str body "protocol_version" != some "slr.scoped-state-capsule.v1" ||
        str original "source_revision_ref" != str header "source_revision_ref" ||
        str original "consumer_ref" != str header "consumer_ref" ||
        str original "source_revision_ref" != str formal "source_revision_ref" ||
        str original "consumer_ref" != str formal "consumer_ref" ||
        !(["demands", "obligations", "route_pointers", "evidence_pointers", "payment_pointers"].all
          fun k => (rows original k).isSome && rows original k == rows formal k) ||
        !(retained.contains selected) ||
        bool envelope "promotion_authorized" != some false ||
        bool body "global_protection_inventory_complete" != some false ||
        bool body "semantic_omission_authorized" != some false ||
        bool body "world_truth_paid" != some false
    then none else pure (active, retained)

def checkScopedProtection (original envelope : Json) : Bool :=
  match decodeScopedProtection original envelope with
  | some (active, retained) => checkProtectedRefs active retained
  | none => false

theorem decodedScopedProtectionRetainsAll (original envelope : Json)
    (active retained : List String)
    (decoded : decodeScopedProtection original envelope = some (active, retained))
    (checked : checkScopedProtection original envelope = true) :
    active.Nodup ∧ retained.Nodup ∧
      (∀ r ∈ active, r ∈ retained) ∧ (∀ r ∈ retained, r ∈ active) := by
  have h : checkProtectedRefs active retained = true := by
    simpa [checkScopedProtection, decoded] using checked
  exact checkedProtectedRefsSound active retained h

theorem protectedUnknownIsNotOmissible :
    checkProtectedRefs ["located", "unlocated"] ["located"] = false := by decide

end Wikidata.Slr.GwbFamilyClosure

#print axioms Wikidata.Slr.GwbFamilyClosure.checkedPartitionSound
#print axioms Wikidata.Slr.GwbFamilyClosure.decodedClosureRetainsAll
#print axioms Wikidata.Slr.GwbFamilyClosure.rootXcompCannotFactorThroughEqualSurface

#print axioms Wikidata.Slr.GwbFamilyClosure.checkedProtectedRefsSound
#print axioms Wikidata.Slr.GwbFamilyClosure.omittedProtectedRefRejects
#print axioms Wikidata.Slr.GwbFamilyClosure.decodedScopedProtectionRetainsAll
