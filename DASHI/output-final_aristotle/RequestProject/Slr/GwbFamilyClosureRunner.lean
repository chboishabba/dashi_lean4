import RequestProject.Slr.GwbFamilyClosure

open Lean Wikidata.Slr.GwbFamilyClosure

def main (args : List String) : IO UInt32 := do
  let [familyPath, closurePath, left, right] := args
    | do IO.eprintln "usage: GwbFamilyClosureRunner FAMILY_JSON CLOSURE_JSON LEFT_SELECTOR RIGHT_SELECTOR"; return 2
  let rawFamily ← IO.FS.readFile familyPath
  let rawClosure ← IO.FS.readFile closurePath
  let .ok family := Json.parse rawFamily | return 1
  let .ok closure := Json.parse rawClosure | return 1
  if !checkClosure family closure then
    IO.eprintln "GWB_CLOSURE_PARTITION_REJECTED"
    return 1
  let some (original, expanded) := decodePartition family closure | return 1
  let leftHead := headDependency family closure left
  let rightHead := headDependency family closure right
  if leftHead.isNone || rightHead.isNone || left == right then
    IO.eprintln "GWB_CLOSURE_HEAD_INVERSE_REJECTED"
    return 1
  if (← IO.FS.readFile familyPath) != rawFamily || (← IO.FS.readFile closurePath) != rawClosure then return 1
  IO.println (Json.mkObj [
    ("schema", toJson ("slr.golden-family-closure.v1" : String)),
    ("original_residual_count", toJson original.length),
    ("expanded_residual_count", toJson expanded.length),
    ("exact_recorded_partition_checked", toJson true),
    ("left_head", toJson leftHead),
    ("right_head", toJson rightHead),
    ("equal_surface_root_disagreement", toJson (checkRootDisagreement family closure left right)),
    ("all_live_semantic_readings_covered", toJson false),
    ("formal_document_equivalence_paid", toJson false),
    ("world_truth_paid", toJson false)]).pretty
  return 0
