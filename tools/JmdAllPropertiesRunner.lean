import RequestProject.Slr.GwbWorldGraphProof
import RequestProject.Snaks

/-! JMD/meta-introspector: original getter/importer, property and rank engines.
DASHI source-bound all-property campaign. No semantic promotion. -/
open Lean Wikidata Wikidata.Slr.GwbWorldGraph

namespace JmdAllProperties
def field (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD Json.null
def str (j : Json) (k : String) : String :=
  (j.getObjValAs? String k).toOption.getD ""
def entries (entity : Json) (qid : String) : List (String × Json) :=
  Cli.objEntries (field (field (field entity "entities") qid) "claims")
def propertyIds (entity : Json) (qid : String) : List String :=
  (entries entity qid).map Prod.fst
def rows (entity : Json) (qid : String) : List (String × Json) :=
  (propertyIds entity qid).flatMap fun p =>
    (originalPropertyRows entity qid p).map fun row => (p, row)
theorem rowsExact (entity : Json) (qid p : String) (row : Json) :
    (p, row) ∈ rows entity qid ↔
      p ∈ propertyIds entity qid ∧ row ∈ originalPropertyRows entity qid p := by
  simp only [rows, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p', hp, row', hr, heq⟩
    have hp' : p' = p := congrArg Prod.fst heq
    have hr' : row' = row := congrArg Prod.snd heq
    subst p'
    subst row'
    exact ⟨hp, hr⟩
  · rintro ⟨hp, hr⟩
    exact ⟨p, hp, row, hr, rfl⟩

def shape (qid p : String) (row : Json) : Bool :=
  let m := field row "mainsnak"
  let kind := str m "snaktype"
  (str row "id").toLower.startsWith (qid.toLower ++ "$") &&
  str row "type" == "statement" && str m "property" == p &&
  !(str m "datatype").isEmpty &&
  ["normal", "preferred", "deprecated"].contains (str row "rank") &&
  ["value", "somevalue", "novalue"].contains kind &&
  ((m.getObjVal? "datavalue").toOption.isSome == (kind == "value"))

structure RecordedRow (entity : Json) (qid : String) where
  coordinate : String × Json
  original : coordinate ∈ rows entity qid
  checked : shape qid coordinate.1 coordinate.2 = true

theorem recordedRowSound {entity : Json} {qid : String}
    (w : RecordedRow entity qid) :
    w.coordinate.1 ∈ propertyIds entity qid ∧
    w.coordinate.2 ∈ originalPropertyRows entity qid w.coordinate.1 :=
  (rowsExact entity qid w.coordinate.1 w.coordinate.2).mp w.original

def checkedRows (entity : Json) (qid : String) : List (RecordedRow entity qid) :=
  (rows entity qid).attach.filterMap fun r =>
    if h : shape qid r.val.1 r.val.2 = true then
      some ⟨r.val, r.property, h⟩
    else none

def typedItemTarget (row : Json) : Option String := do
  let m := field row "mainsnak"
  if str m "datatype" != "wikibase-item" || str m "snaktype" != "value" ||
     str row "rank" == "deprecated" then none
  else
    let target ← Cli.statementValueId? row
    if target.startsWith "Q" then some target else none

/-- Raw best-rank selection, not historical truth or the JMD nondeprecated
item proof. Keep all original rows regardless of selection. -/
def bestRank (entity : Json) (qid p : String) (row : Json) : Bool :=
  if (originalPropertyRows entity qid p).any (fun r => str r "rank" == "preferred")
  then str row "rank" == "preferred"
  else str row "rank" == "normal"

/-- Project to the ORIGINAL JMD snak model. A concrete value whose
typed decoder has not been installed still supports existence, not a
fabricated time/quantity/string value. String payload equality is not
external ID, media, or URL denotation; raw datatype remains in the row. -/
def snakProjection (row : Json) : String × Snak :=
  let m := field row "mainsnak"
  let dv := field m "datavalue"
  if str m "snaktype" == "novalue" then ("novalue", .noValue)
  else if str m "snaktype" == "somevalue" then ("somevalue", .someValue)
  else match typedItemTarget row with
    | some target => ("item", .value (.item (.wd target)))
    | none =>
      if str dv "type" == "string" then
        match (dv.getObjValAs? String "value").toOption with
        | some s => ("string_payload", .value (.str s))
        | none => ("value_exists_only", .someValue)
      else ("value_exists_only", .someValue)

def bestRankSnakBase (entity : Json) (qid : String) : SnakBase :=
  ((rows entity qid).filter fun r => bestRank entity qid r.1 r.2).map
    (fun r => ⟨.wd qid, .wd r.1, (snakProjection r.2).2⟩)

theorem consistentBestRankSnakEntails (entity : Json) (qid : String)
    (st : SnakStmt) (h : SnakBase.clashFreeB (bestRankSnakBase entity qid) = true)
    (hm : st ∈ bestRankSnakBase entity qid) :
    SnakBase.Satisfiable (bestRankSnakBase entity qid) ∧
    SnakBase.Entails (bestRankSnakBase entity qid) st :=
  ⟨SnakBase.satisfiable_iff_clashFreeB.mpr h, SnakBase.entails_of_mem hm⟩

def rowReceipt (entity : Json) (qid : String) (w : RecordedRow entity qid) : Json :=
  let p := w.coordinate.1
  let row := w.coordinate.2
  let target := typedItemTarget row
  let itemProof := target.bind fun t => originalEntityPropertyProof? entity qid p t
  Json.mkObj [
    ("property", toJson p), ("statement", row),
    ("recorded_row_checked", toJson true),
    ("best_rank_selected", toJson (bestRank entity qid p row)),
    ("snak_projection", toJson (snakProjection row).1),
    ("item_target", toJson target),
    ("jmd_item_property_supported", toJson itemProof.isSome),
    ("typed_value_semantics_paid", toJson false),
    ("article_alignment_paid", toJson false),
    ("world_truth_paid", toJson false)]

def digestFile (path : String) : IO String := do
  let result ← IO.Process.output {cmd := "sha256sum", args := #[path]}
  if result.exitCode != 0 then return ""
  return (result.stdout.splitOn " ").head!

def run (qid path expected output : String) : IO UInt32 := do
  if expected.length != 64 || (← digestFile path) != expected then
    IO.eprintln "ENTITY_DIGEST_MISMATCH"
    return 1
  let raw ← IO.FS.readFile path
  if (← digestFile path) != expected then return 1
  let entity ← match Json.parse raw with
    | .ok j => pure j
    | .error e => throw (IO.userError e)
  let record := field (field entity "entities") qid
  let some revision := (record.getObjValAs? Nat "lastrevid").toOption | return 1
  let props := propertyIds entity qid
  let all := rows entity qid
  let valid := checkedRows entity qid
  let ids := all.map fun r => (str r.2 "id").toLower
  if !jsonEntityMatchesQid qid entity || revision == 0 || props.isEmpty ||
     all.isEmpty || !(decide ids.Nodup) ||
     !(entries entity qid).all (fun r =>
       r.1.startsWith "P" && (r.2.getArr?).toOption.isSome) ||
     valid.length != all.length then
    IO.eprintln "ENTITY_INVENTORY_REJECTED"
    return 1
  let receipts := valid.map (rowReceipt entity qid)
  let itemCount := (receipts.filter fun r =>
    (r.getObjValAs? Bool "jmd_item_property_supported").toOption == some true).length
  let eligible := (all.filter fun r => (typedItemTarget r.2).isSome).length
  let best := (all.filter fun r => bestRank entity qid r.1 r.2).length
  let base := bestRankSnakBase entity qid
  let consistent := SnakBase.clashFreeB base
  let report := Json.mkObj [
    ("schema", toJson ("jmd.all-original-properties.v1" : String)),
    ("qid", toJson qid), ("entity_revision", toJson revision),
    ("entity_sha256", toJson expected), ("properties", toJson props),
    ("property_count", toJson props.length),
    ("recorded_statement_count", toJson all.length),
    ("checked_statement_count", toJson valid.length),
    ("best_rank_selected_count", toJson best),
    ("best_rank_snak_projection_count", toJson base.length),
    ("best_rank_snak_clash_free", toJson consistent),
    ("best_rank_projected_entailment_count", toJson (if consistent then base.length else 0)),
    ("snak_entailment_scope", toJson ("original-best-rank-projection-only" : String)),
    ("eligible_item_count", toJson eligible),
    ("jmd_item_property_supported_count", toJson itemCount),
    ("statements", toJson receipts),
    ("article_alignment_paid", toJson false), ("world_truth_paid", toJson false)]
  IO.FS.writeFile output (report.pretty ++ "\n")
  IO.println s!"JMD_ALL_PROPERTIES: {qid} properties={props.length} rows={valid.length} item_supported={itemCount}/{eligible}"
  return if itemCount == eligible && consistent then 0 else 3
end JmdAllProperties

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--acquire", qid, cache] => do
    let dir : System.FilePath := cache
    let _ ← Wikidata.Cli.fetchEntityJson dir false qid
    let path := Wikidata.Cli.cachePath dir qid
    let hash ← JmdAllProperties.digestFile path.toString
    IO.println s!"JMD_ENTITY_INPUT {qid} {path} {hash}"
    return if hash.length == 64 then 0 else 1
  | [qid, path, expected, output] => JmdAllProperties.run qid path expected output
  | _ =>
    IO.eprintln "usage: lake env lean --run tools/JmdAllPropertiesRunner.lean QID ENTITY_JSON EXPECTED_SHA256 OUTPUT"
    return 2

#print axioms JmdAllProperties.rowsExact
#print axioms JmdAllProperties.recordedRowSound
#print axioms Wikidata.Slr.GwbWorldGraph.checkedWorldPropertySound

#print axioms JmdAllProperties.consistentBestRankSnakEntails
