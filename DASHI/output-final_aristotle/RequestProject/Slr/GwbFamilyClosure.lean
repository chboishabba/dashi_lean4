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

/-- Signed support for the bounded recorded dependency query, not
linguistic negation or world truth. An explicit xcomp observation supports
the complement of recorded ROOT; unavailable observations are handled
by the original source inverse. -/
def recordedRootSupport (dependency : String) : Bool × Bool :=
  (isRootHead dependency, !(isRootHead dependency))

theorem recordedRootPairAnswer (left right : String)
    (hl : left = "xcomp") (hr : right = "ROOT") :
    recordedRootSupport left = (false, true) ∧
    recordedRootSupport right = (true, false) := by
  subst left
  subst right
  decide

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


/-- A typed numeric node is revision-local. Two equal integers in
different source kinds are not the same dependency coordinate. -/
abbrev RecordedDependencyNode := Nat × Nat
abbrev RecordedDependencyEdge := RecordedDependencyNode × RecordedDependencyNode

inductive RecordedReach (seeds : List RecordedDependencyNode)
    (edges : List RecordedDependencyEdge) : RecordedDependencyNode → Prop where
  | seed {v} : v ∈ seeds → RecordedReach seeds edges v
  | step {a b} : RecordedReach seeds edges a → (a, b) ∈ edges →
      RecordedReach seeds edges b

/-- Independent bounded graph certificate. Each reached node must be
a seed or the endpoint of an edge from an earlier certified node.
This rules out disconnected cycles being smuggled into the cone. -/
def checkRecordedDiscovery (seeds : List RecordedDependencyNode)
    (edges : List RecordedDependencyEdge) :
    List RecordedDependencyNode → List RecordedDependencyNode → Bool
  | _, [] => true
  | prior, v :: tail =>
      (decide (v ∈ seeds) ||
        edges.any (fun e => decide (e.1 ∈ prior) && decide (e.2 = v))) &&
      checkRecordedDiscovery seeds edges (v :: prior) tail

theorem recordedDiscoverySound (seeds : List RecordedDependencyNode)
    (edges : List RecordedDependencyEdge)
    (prior todo : List RecordedDependencyNode)
    (hp : ∀ v ∈ prior, RecordedReach seeds edges v)
    (h : checkRecordedDiscovery seeds edges prior todo = true) :
    ∀ v ∈ todo, RecordedReach seeds edges v := by
  induction todo generalizing prior with
  | nil => simp
  | cons v tail ih =>
      have hs := (Bool.and_eq_true.mp h)
      have hv : RecordedReach seeds edges v := by
        rcases Bool.or_eq_true.mp hs.1 with hseed | hedge
        · exact RecordedReach.seed (of_decide_eq_true hseed)
        · obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp hedge
          have hm := Bool.and_eq_true.mp hmatch
          have hh : e.2 = v := of_decide_eq_true hm.2
          have hstep : RecordedReach seeds edges e.2 :=
            RecordedReach.step (hp e.1 (of_decide_eq_true hm.1)) he
          simpa [hh] using hstep
      have hp' : ∀ u ∈ v :: prior, RecordedReach seeds edges u := by
        intro u hu
        rcases List.mem_cons.mp hu with heq | hmem
        · simpa [heq] using hv
        · exact hp u hmem
      intro u hu
      rcases List.mem_cons.mp hu with heq | hmem
      · simpa [heq] using hv
      · exact ih (v :: prior) hp' hs.2 u hmem

def checkRecordedCone (seeds : List RecordedDependencyNode)
    (edges : List RecordedDependencyEdge)
    (discovery reached : List RecordedDependencyNode) : Bool :=
  decide discovery.Nodup &&
  decide reached.Nodup &&
  seeds.all (fun v => decide (v ∈ reached)) &&
  edges.all (fun e => !decide (e.1 ∈ reached) || decide (e.2 ∈ reached)) &&
  discovery.all (fun v => decide (v ∈ reached)) &&
  reached.all (fun v => decide (v ∈ discovery)) &&
  checkRecordedDiscovery seeds edges [] discovery

theorem recordedReachContained (seeds : List RecordedDependencyNode)
    (edges : List RecordedDependencyEdge) (reached : List RecordedDependencyNode)
    (hseed : ∀ v ∈ seeds, v ∈ reached)
    (hclosed : ∀ e ∈ edges, e.1 ∈ reached → e.2 ∈ reached)
    {v : RecordedDependencyNode} (h : RecordedReach seeds edges v) :
    v ∈ reached := by
  induction h with
  | seed hs => exact hseed _ hs
  | step _ he ih => exact hclosed _ he ih

/-- Both directions, relative to a supplied independently enumerated
finite edge inventory. Neither graph coverage nor semantic licence follows. -/
theorem checkedRecordedConeExact (seeds : List RecordedDependencyNode)
    (edges : List RecordedDependencyEdge)
    (discovery reached : List RecordedDependencyNode)
    (h : checkRecordedCone seeds edges discovery reached = true) :
    ∀ v, v ∈ reached ↔ RecordedReach seeds edges v := by
  have hh :
      discovery.Nodup ∧ reached.Nodup ∧
      (∀ v ∈ seeds, v ∈ reached) ∧
      (∀ e ∈ edges, (!decide (e.1 ∈ reached) || decide (e.2 ∈ reached)) = true) ∧
      (∀ v ∈ discovery, v ∈ reached) ∧
      (∀ v ∈ reached, v ∈ discovery) ∧
      checkRecordedDiscovery seeds edges [] discovery = true := by
    simpa only [checkRecordedCone, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, and_assoc] using h
  have closed : ∀ e ∈ edges, e.1 ∈ reached → e.2 ∈ reached := by
    intro e he ha
    have hv := hh.2.2.2.1 e he
    have ht : decide (e.1 ∈ reached) = true := decide_eq_true ha
    rw [ht] at hv
    exact of_decide_eq_true (by simpa using hv)
  intro v
  constructor
  · intro hv
    exact recordedDiscoverySound seeds edges [] discovery (by simp)
      hh.2.2.2.2.2.2 v (hh.2.2.2.2.2.1 v hv)
  · intro hv
    exact recordedReachContained seeds edges reached hh.2.2.1 closed hv

/-- Explicit negative controls: equal surrogate ID across kinds is not
an identity; a disconnected cycle cannot pay an extra retained node. -/
theorem recordedDependencyCycleCannotInventReach :
    checkRecordedCone [(1, 7)] [((2, 7), (3, 7)), ((3, 7), (2, 7))]
      [(1, 7), (2, 7), (3, 7)] [(1, 7), (2, 7), (3, 7)] = false := by decide

theorem recordedDependencyWithdrawalCannotHideDemand :
    checkRecordedCone [(1, 7)] [((1, 7), (2, 7)), ((2, 7), (7, 12))]
      [(1, 7), (2, 7)] [(1, 7), (2, 7)] = false := by decide

private def decodeDepNode (j : Json) : Option RecordedDependencyNode := do
  let a ← j.getArr?.toOption
  if a.size != 2 then none else do
    let k ← a[0]?.bind (fun x => x.getNat?.toOption)
    let id ← a[1]?.bind (fun x => x.getNat?.toOption)
    if k == 0 || id == 0 then none else some (k, id)

private def decodeDepEdge (j : Json) : Option RecordedDependencyEdge := do
  let a ← j.getArr?.toOption
  if a.size != 3 then none else do
    let x ← a[0]?.bind decodeDepNode
    let y ← a[1]?.bind decodeDepNode
    let lane ← a[2]?.bind (fun x => x.getStr?.toOption)
    if lane.isEmpty then none else some (x, y)

/-- Original input must be a separate original graph export, not a copy
of the candidate selected edges. Authentication is external. -/
def checkRecordedDependencyJson (original candidate : Json) : Bool :=
  (do
    let originalSeeds ← rows original "seed_nodes"
    let originalEdges ← rows original "edges"
    let candidateSeeds ← rows candidate "seed_nodes"
    let reachedRows ← rows candidate "reached_nodes"
    let discoveryRows ← rows candidate "discovery_order"
    let seeds ← originalSeeds.mapM decodeDepNode
    let edges ← originalEdges.mapM decodeDepEdge
    let reached ← reachedRows.mapM decodeDepNode
    let discovery ← discoveryRows.mapM decodeDepNode
    if str candidate "status" != some "finite_recorded_dependency_frontier" ||
       str original "run" != str candidate "run" ||
       str original "document" != str candidate "document" ||
       str original "packet" != str candidate "packet" ||
       str original "run" == none || str original "document" == none ||
       str original "packet" == none ||
       candidateSeeds != originalSeeds ||
       nat candidate "scoped_edge_count" != some originalEdges.length ||
       bool candidate "consumer_reuse_authorized" != some false ||
       bool candidate "publication_authorized" != some false
    then none else some (checkRecordedCone seeds edges discovery reached)).getD false

end Wikidata.Slr.GwbFamilyClosure

#print axioms Wikidata.Slr.GwbFamilyClosure.checkedPartitionSound
#print axioms Wikidata.Slr.GwbFamilyClosure.decodedClosureRetainsAll
#print axioms Wikidata.Slr.GwbFamilyClosure.rootXcompCannotFactorThroughEqualSurface

#print axioms Wikidata.Slr.GwbFamilyClosure.checkedProtectedRefsSound
#print axioms Wikidata.Slr.GwbFamilyClosure.omittedProtectedRefRejects
#print axioms Wikidata.Slr.GwbFamilyClosure.decodedScopedProtectionRetainsAll

#print axioms Wikidata.Slr.GwbFamilyClosure.checkedRecordedConeExact
