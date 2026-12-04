import RequestProject.Slr.Proof
import RequestProject.Cli.Fetch

/-!
Source-checked GWB Wikimedia world graph → JMD item-property proofs.

Input: the ORIGINAL SLR gwb-wikimedia-world-graph.json
(schema slr-wikimedia-world-follow-v1), not a novel generated ontology.
For each graph edge, independently reopen JMD's original cached
Special:EntityData QID JSON and re-import its item-valued claims.
The native SLR graph explicitly does not preserve Wikidata statement
context, so it is never taken as a property proof.

A supported result is only relative to the independently imported
JMD snapshot. No assertion of historical truth, synchronous multi-QID
snapshot, paragraph meaning, same-actor identity, or world occurrence.

Original JMD importer/getter/property theorem: meta-introspector.
SLR GWB world follow and Agda roadmap: chboishabba.
-/

namespace Wikidata
namespace Slr
namespace GwbWorldGraph

open Lean

private def str? (j : Json) (field : String) : Option String :=
  (j.getObjValAs? String field).toOption

private def bool? (j : Json) (field : String) : Option Bool :=
  (j.getObjValAs? Bool field).toOption

private def nat? (j : Json) (field : String) : Option Nat :=
  (j.getObjValAs? Nat field).toOption

private def arr? (j : Json) (field : String) : Option (Array Json) :=
  (j.getObjValAs? (Array Json) field).toOption

/-- The exact limited SLR world-follow ABI. These rows are acquisition
candidates, not checked statements in the JMD KB. -/
def checkCandidateWorldGraph (graph : Json) : Bool :=
  let nodes := (arr? graph "nodes").getD #[]
  let edges := (arr? graph "item_property_edges").getD #[]
  let summary := (graph.getObjVal? "summary").toOption.getD Json.null
  let ids := nodes.toList.map (fun node => str? node "node_id")
  str? graph "schema" == some "slr-wikimedia-world-follow-v1" &&
  bool? graph "candidate_only" == some true &&
  bool? graph "semantic_promotion" == some false &&
  !nodes.isEmpty && !edges.isEmpty &&
  ids.all (fun id => id.isSome && !(id.getD "").isEmpty) &&
  decide ids.Nodup &&
  nodes.toList.all (fun node =>
    bool? node "identity_coordinate_only" == some true) &&
  edges.toList.all (fun edge =>
    (match str? edge "source", str? edge "property_id",
           str? edge "target" with
     | some source, some property, some target =>
         ids.contains (some source) &&
         source.startsWith "Q" && property.startsWith "P" &&
         target.startsWith "Q"
     | _, _, _ => false) &&
    bool? edge "semantic_promotion" == some false &&
    bool? edge "native_statement_context_retained" == some false) &&
  nat? summary "qid_node_count" == some nodes.size &&
  nat? summary "item_property_edge_count" == some edges.size

structure CheckedCandidateWorldGraph (graph : Json) where
  checked : checkCandidateWorldGraph graph = true

theorem candidateWorldGraphNeverClaimsNativeStatementContext
    {graph : Json} (receipt : CheckedCandidateWorldGraph graph) :
    checkCandidateWorldGraph graph = true :=
  receipt.checked

/-- The JMD native imported PKB is constructed from item-valued,
nondeprecated properties in the exact independently fetched EntityData
responses; it is NOT constructed from the acquisition graph edges.
The public JMD property proof checks every positive relation below. -/
def pkbFromImportedEntities (entities : List Cli.Entity) : PKB :=
  let statements := entities.flatMap fun entity =>
    entity.claims.map fun (p, target) =>
      (Pid.wd p, Qid.wd entity.id, Qid.wd target)
  { base := Cli.kbOfEntities "GWB independently checked Wikidata snapshots" entities
    props := (statements.map fun item => item.1).dedup
    stmts := statements }

/-- Proof-relevant positive result for an imported JMD KB. -/
structure CheckedWorldProperty where
  pkb : PKB
  property : Pid
  subject : Qid
  object : Qid
  supported : pkb.supportsB property subject object = true

theorem checkedWorldPropertySound (witness : CheckedWorldProperty) :
    ∃ p, (p, witness.subject, witness.object) ∈ witness.pkb.stmts ∧
      witness.pkb.isSubPropertyOf p witness.property = true :=
  PKB.supportsB_iff.mp witness.supported

/-- This separately checks the original JMD getter identity: the actual
returned EntityData is not accepted merely because it was stored as QID.json.
The getter can use its existing offline/cache path. -/
def jsonEntityMatchesQid (qid : String) (json : Json) : Bool :=
  let entities := Cli.entitiesOfJson json
  entities.length == 1 &&
  entities.any (fun e => e.id == qid)

/-- A graph edge is a proved JMD relation only when the independent PKB
derived from EntityData supports it. Never attach this certificate merely
because the SLR world-follow graph contains the same triple. -/
def proofForEdge? (kb : PKB) (edge : Json) :
    Option CheckedWorldProperty := do
  let src ← str? edge "source"
  let property ← str? edge "property_id"
  let target ← str? edge "target"
  let p := Pid.wd property
  let s := Qid.wd src
  let o := Qid.wd target
  if h : kb.supportsB p s o = true then
    some ⟨kb, p, s, o, h⟩
  else
    none

/-- The local source-object validator is kernel-auditable. -/
theorem propertyOfCheckedEdgeSound
    {kb : PKB} {edge : Json} {w : CheckedWorldProperty}
    (h : proofForEdge? kb edge = some w) :
    ∃ p, (p, w.subject, w.object) ∈ w.pkb.stmts ∧
      w.pkb.isSubPropertyOf p w.property = true :=
  checkedWorldPropertySound w

/-- Report individual supported and still-unverified graph edges. A missing
target or changed live statement is a research obligation, NOT refutation. -/
def checkGraphAgainstImportedKB (graph : Json) (kb : PKB) :
    Array (Json × Option CheckedWorldProperty) :=
  ((arr? graph "item_property_edges").getD #[]).map
    (fun edge => (edge, proofForEdge? kb edge))

/-- The entire edge inventory remains accounted for: supported and
unresolved edges both retain their original source graph row. -/
theorem checkedGraphInventoryExact (graph : Json) (kb : PKB) :
    (checkGraphAgainstImportedKB graph kb).size =
      ((arr? graph "item_property_edges").getD #[]).size := by
  simp [checkGraphAgainstImportedKB]

/-- A generic year-level consumer over an original Wikidata time snak.
We reject ambiguous precision, non-Gregorian calendars, uncertain intervals
and missing coordinates. This does not interpret prose or claim day equality. -/
def exactGregorianYearSnak (property : String) (year : Nat) (snak : Json) : Bool :=
  let value := ((snak.getObjVal? "datavalue").toOption.getD Json.null)
  let time := (value.getObjVal? "value").toOption.getD Json.null
  let calendar := str? time "calendarmodel"
  let precision := nat? time "precision"
  str? snak "property" == some property &&
  str? snak "snaktype" == some "value" &&
  str? value "type" == some "time" &&
  (calendar == some "http://www.wikidata.org/entity/Q1985727" ||
    calendar == some "https://www.wikidata.org/entity/Q1985727") &&
  (match precision with | some p => decide (9 ≤ p ∧ p ≤ 14) | none => false) &&
  nat? time "before" == some 0 && nat? time "after" == some 0 &&
  nat? time "timezone" == some 0 &&
  decide (1000 ≤ year ∧ year ≤ 9999) &&
  ((str? time "time").getD "").startsWith ("+" ++ toString year ++ "-")

def exactYearQualifier (property : String) (year : Nat) (statement : Json) : Bool :=
  let qualifiers := (statement.getObjVal? "qualifiers").toOption.getD Json.null
  match (arr? qualifiers property).map Array.toList with
  | some [snak] => exactGregorianYearSnak property year snak
  | _ => false

/-- Do not join a start from one statement to an end from another. Both
qualifiers are checked on the SAME original nondeprecated item statement. -/
def yearIntervalStatementMatches (property target : String)
    (startYear endYear : Nat) (statement : Json) : Bool :=
  let mainsnak := (statement.getObjVal? "mainsnak").toOption.getD Json.null
  str? mainsnak "property" == some property &&
  str? mainsnak "snaktype" == some "value" &&
  Cli.statementValueId? statement == some target &&
  (str? statement "rank" == some "normal" || str? statement "rank" == some "preferred") &&
  Cli.statementRank statement != "deprecated" &&
  (match str? statement "id" with | some id => !id.isEmpty | none => false) &&
  decide (startYear ≤ endYear) &&
  exactYearQualifier "P580" startYear statement &&
  exactYearQualifier "P582" endYear statement

def originalPropertyRows (entity : Json) (subject property : String) : List Json :=
  let entities := (entity.getObjVal? "entities").toOption.getD Json.null
  let record := (entities.getObjVal? subject).toOption.getD Json.null
  let claims := (record.getObjVal? "claims").toOption.getD Json.null
  ((arr? claims property).getD #[]).toList

def qualifiedYearRows (entity : Json) (subject property target : String)
    (startYear endYear : Nat) : List Json :=
  (originalPropertyRows entity subject property).filter
    (yearIntervalStatementMatches property target startYear endYear)

theorem qualifiedYearRowsExact (entity : Json) (subject property target : String)
    (startYear endYear : Nat) (statement : Json) :
    statement ∈ qualifiedYearRows entity subject property target startYear endYear ↔
    statement ∈ originalPropertyRows entity subject property ∧
    yearIntervalStatementMatches property target startYear endYear statement = true := by
  simp [qualifiedYearRows, List.mem_filter]

/-- Construct the JMD property proof directly from the independently
    reopened original EntityData, not from an SLR candidate triple. -/
def importedEntityPropertyProof? (qidMatches : Bool) (kb : PKB)
    (subject property target : String) : Option CheckedWorldProperty := do
  if !qidMatches then none else
    let p := Pid.wd property
    let s := Qid.wd subject
    let o := Qid.wd target
    if h : kb.supportsB p s o = true then
      some ⟨kb, p, s, o, h⟩
    else none

/-- Original JMD constructor, definitionally equal to the factored importer.
The shared KB is never accepted without its exact original import binding. -/
def originalEntityPropertyProof? (entity : Json)
    (subject property target : String) : Option CheckedWorldProperty :=
  importedEntityPropertyProof? (jsonEntityMatchesQid subject entity)
    (pkbFromImportedEntities (Cli.entitiesOfJson entity)) subject property target

theorem originalEntityPropertyProof_factor (entity : Json)
    (subject property target : String) :
    originalEntityPropertyProof? entity subject property target =
      importedEntityPropertyProof? (jsonEntityMatchesQid subject entity)
        (pkbFromImportedEntities (Cli.entitiesOfJson entity)) subject property target := rfl

/-- The qualified producer retains the full native statement JSON. The
    independent property proof and the same-row time check are separate
    requirements. Unsupported qualifiers do not become negative facts. -/
structure OriginalQualifiedYearWitness (entity : Json)
    (subject property target : String) (startYear endYear : Nat) where
  statement : Json
  originalMatch : statement ∈ qualifiedYearRows entity subject property target startYear endYear
  propertyProof : CheckedWorldProperty
  independentlyImported :
    originalEntityPropertyProof? entity subject property target = some propertyProof

def originalQualifiedYearWitnesses (entity : Json)
    (subject property target : String) (startYear endYear : Nat) :
    List (OriginalQualifiedYearWitness entity subject property target startYear endYear) :=
  match h : originalEntityPropertyProof? entity subject property target with
  | none => []
  | some proof =>
    (qualifiedYearRows entity subject property target startYear endYear).attach.map
      (fun row => ⟨row.val, row.property, proof, h⟩)

theorem originalQualifiedYearWitnessSound
    {entity : Json} {subject property target : String} {startYear endYear : Nat}
    (w : OriginalQualifiedYearWitness entity subject property target startYear endYear) :
    w.statement ∈ originalPropertyRows entity subject property ∧
    yearIntervalStatementMatches property target startYear endYear w.statement = true :=
  (qualifiedYearRowsExact entity subject property target startYear endYear w.statement).mp w.originalMatch


/-- Exact source-relative identity/revision check. The external byte digest
is checked independently; this predicate does not claim a live world fact. -/
def exactEntityRevision (entity : Json) (subject : String) (revision : Nat) : Bool :=
  let record := ((entity.getObjVal? "entities").toOption.getD Json.null)
  let row := (record.getObjVal? subject).toOption.getD Json.null
  jsonEntityMatchesQid subject entity &&
    nat? row "lastrevid" == some revision && revision != 0

/-- Source-relative recorded-model premise, with the original JMD witness.
The type retains the exact importer call, not a free-standing Boolean. -/
def RecordedItemPremise (entity : Json) (subject property target : String)
    (revision : Nat) : Prop :=
  exactEntityRevision entity subject revision = true ∧
    ∃ w, originalEntityPropertyProof? entity subject property target = some w

theorem recordedItemPremiseOfChecks (entity : Json) (subject property target : String)
    (revision : Nat) (hr : exactEntityRevision entity subject revision = true)
    (hp : (originalEntityPropertyProof? entity subject property target).isSome = true) :
    RecordedItemPremise entity subject property target revision := by
  refine ⟨hr, ?_⟩
  cases h : originalEntityPropertyProof? entity subject property target with
  | none => simp [h] at hp
  | some w => exact ⟨w, by simp [h]⟩

/-- A qualified premise requires a proof-relevant original same-statement
witness, not independently selected start/end values. -/
def RecordedQualifiedYearPremise (entity : Json) (subject property target : String)
    (revision startYear endYear : Nat) : Prop :=
  exactEntityRevision entity subject revision = true ∧
    Nonempty (OriginalQualifiedYearWitness entity subject property target startYear endYear)

theorem recordedQualifiedYearPremiseOfChecks (entity : Json)
    (subject property target : String) (revision startYear endYear : Nat)
    (hr : exactEntityRevision entity subject revision = true)
    (hp : (originalQualifiedYearWitnesses entity subject property target startYear endYear).isEmpty = false) :
    RecordedQualifiedYearPremise entity subject property target revision startYear endYear := by
  refine ⟨hr, ?_⟩
  cases h : originalQualifiedYearWitnesses entity subject property target startYear endYear with
  | nil => simp [h] at hp
  | cons w ws => exact ⟨w⟩

/-- The actual positive property theorem remains the original JMD owner. -/
theorem recordedItemPremiseSound {entity : Json} {subject property target : String}
    {revision : Nat} (h : RecordedItemPremise entity subject property target revision) :
    ∃ w : CheckedWorldProperty,
      originalEntityPropertyProof? entity subject property target = some w ∧
      ∃ p, (p, w.subject, w.object) ∈ w.pkb.stmts ∧
        w.pkb.isSubPropertyOf p w.property = true := by
  obtain ⟨w, hw⟩ := h.2
  exact ⟨w, hw, checkedWorldPropertySound w⟩

/-- Preserve same-row qualifier soundness and exact property proof identity. -/
theorem recordedQualifiedYearPremiseSound {entity : Json} {subject property target : String}
    {revision startYear endYear : Nat}
    (h : RecordedQualifiedYearPremise entity subject property target revision startYear endYear) :
    ∃ w : OriginalQualifiedYearWitness entity subject property target startYear endYear,
      w.statement ∈ originalPropertyRows entity subject property ∧
      yearIntervalStatementMatches property target startYear endYear w.statement = true := by
  obtain ⟨w⟩ := h.2
  exact ⟨w, originalQualifiedYearWitnessSound w⟩


/-- DASHI factorisation of the original JMD importer, retaining its exact
proof witness rather than trusting a cached Boolean or caller KB. -/
theorem recordedItemPremiseOfSharedChecks (entity : Json)
    (subject property target : String) (revision : Nat)
    (qidMatches : Bool) (kb : PKB)
    (hm : qidMatches = jsonEntityMatchesQid subject entity)
    (hk : kb = pkbFromImportedEntities (Cli.entitiesOfJson entity))
    (hr : exactEntityRevision entity subject revision = true)
    (hp : (importedEntityPropertyProof? qidMatches kb subject property target).isSome = true) :
    RecordedItemPremise entity subject property target revision := by
  subst qidMatches
  subst kb
  exact recordedItemPremiseOfChecks entity subject property target revision hr hp

/-- The shared property witness and the original same-row qualification
are independent requirements. No cross-row start/end join is permitted. -/
theorem recordedQualifiedYearPremiseOfSharedChecks (entity : Json)
    (subject property target : String) (revision startYear endYear : Nat)
    (qidMatches : Bool) (kb : PKB)
    (hm : qidMatches = jsonEntityMatchesQid subject entity)
    (hk : kb = pkbFromImportedEntities (Cli.entitiesOfJson entity))
    (hr : exactEntityRevision entity subject revision = true)
    (hp : (importedEntityPropertyProof? qidMatches kb subject property target).isSome = true)
    (hy : (qualifiedYearRows entity subject property target startYear endYear).isEmpty = false) :
    RecordedQualifiedYearPremise entity subject property target revision startYear endYear := by
  have item := recordedItemPremiseOfSharedChecks entity subject property target revision
    qidMatches kb hm hk hr hp
  obtain ⟨w, hw⟩ := item.2
  refine ⟨hr, ?_⟩
  cases hrows : qualifiedYearRows entity subject property target startYear endYear with
  | nil => simp [hrows] at hy
  | cons row rows =>
    exact ⟨⟨row, by simp [hrows], w, hw⟩⟩

end GwbWorldGraph
end Slr
end Wikidata
