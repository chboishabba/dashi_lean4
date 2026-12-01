import RequestProject.Slr.GwbFamilyClosure

open Lean Wikidata.Slr.GwbFamilyClosure

def runScopedProtection (args : List String) : IO UInt32 := do
  let [originalPath, capsulePath] := args
    | do IO.eprintln "usage: GwbFamilyClosureRunner source-state-capsule ORIGINAL_FORMAL_FRONTIER_JSON CAPSULE_JSON"; return 2
  let rawOriginal ← IO.FS.readFile originalPath
  let rawCapsule ← IO.FS.readFile capsulePath
  let .ok original := Json.parse rawOriginal | return 1
  let .ok capsule := Json.parse rawCapsule | return 1
  if !checkScopedProtection original capsule then
    IO.eprintln "SLR_SCOPED_PROTECTION_REJECTED"
    return 1
  let some (active, retained) := decodeScopedProtection original capsule | return 1
  if (← IO.FS.readFile originalPath) != rawOriginal || (← IO.FS.readFile capsulePath) != rawCapsule then return 1
  IO.println (Json.mkObj [
    ("schema", toJson ("slr.golden-scoped-protection.v1" : String)),
    ("original_open_obligation_count", toJson active.length),
    ("retained_open_obligation_count", toJson retained.length),
    ("exact_scoped_protection_checked", toJson true),
    ("original_formal_pointer_bodies_checked", toJson true),
    ("global_protection_inventory_complete", toJson false),
    ("independent_original_export_authenticated", toJson false),
    ("formal_pointer_authentication_paid", toJson false),
    ("promotion_authorized", toJson false),
    ("world_truth_paid", toJson false)]).pretty
  return 0

def main (args : List String) : IO UInt32 := do
  if args.head? == some "source-state-capsule" then
    return ← runScopedProtection args.tail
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
