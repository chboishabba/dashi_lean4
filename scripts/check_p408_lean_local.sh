#!/usr/bin/env bash
set -euo pipefail

# Local, no-Nix validation for the P.408 Lean surfaces.  The source check is
# intentionally the default: it validates the current file without forcing
# code generation or downloading a toolchain closure.
root_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
runner="$root_dir/scripts/run_lean428_local.sh"

if [[ ! -x "$runner" ]]; then
  echo "missing executable runner: $runner" >&2
  exit 2
fi

cd "$root_dir"

emit_olean=0
search=0
if [[ "${1:-}" == "--emit-olean" ]]; then
  emit_olean=1
  shift
  "$runner" -o YangMills/CSK10/P408CSK10Bidi.olean \
    YangMills/CSK10/P408CSK10Bidi.lean
fi

if [[ "${1:-}" == "--search" ]]; then
  search=1
  shift
fi

"$runner" YangMills/CSK10/P408CSK10Bidi.lean

if [[ "${1:-}" == "--dependents" ]]; then
  shift
  if [[ "$emit_olean" -eq 0 ]]; then
    "$runner" -o YangMills/CSK10/P408CSK10Bidi.olean \
      YangMills/CSK10/P408CSK10Bidi.lean
  fi
  "$runner" -o YangMills/CSK10/P408CSK10Indexed.olean \
    YangMills/CSK10/P408CSK10Indexed.lean
  for source in \
    YangMills/CSK10/P408CSK10Indexed.lean \
    YangMills/CSK10/P408CSK10P33Bridge.lean \
    YangMills/CSK10/P408CSK10SignedCenter.lean; do
    "$runner" "$source"
  done
  "$runner" -o YangMills/CSK10/P408CSK10TypedSpan.olean \
    YangMills/CSK10/P408CSK10TypedSpan.lean
  "$runner" YangMills/CSK10/P408CSK10TypedSpan.lean
fi

if [[ "$search" -eq 1 ]]; then
  search_artifacts="$(mktemp -d "${TMPDIR:-/tmp}/p408-lean-search-artifacts.XXXXXX")"
  "$runner" -o YangMills/CSK10/P408CSK10Bidi.olean \
    YangMills/CSK10/P408CSK10Bidi.lean
  "$runner" -o YangMills/CSK10/P408CSK10Indexed.olean \
    YangMills/CSK10/P408CSK10Indexed.lean
  "$runner" -o YangMills/CSK10/P408CSK10TypedSpan.olean \
    YangMills/CSK10/P408CSK10TypedSpan.lean
  search_file="$(mktemp "${TMPDIR:-/tmp}/p408-lean-search.XXXXXX.lean")"
  trap 'mv -f YangMills/CSK10/P408CSK10Bidi.olean "$search_artifacts/"; mv -f YangMills/CSK10/P408CSK10Indexed.olean "$search_artifacts/"; mv -f YangMills/CSK10/P408CSK10TypedSpan.olean "$search_artifacts/"; rm -f "$search_file"; rmdir "$search_artifacts" 2>/dev/null || true' EXIT
  cat >"$search_file" <<'EOF'
import YangMills.CSK10.P408CSK10Bidi
import YangMills.CSK10.P408CSK10TypedSpan

namespace DASHI.YM.P408

example (w : CSK10PhysicalInsertionSpanBridge) :
    w.effectiveCost ≤ w.E := by
  exact?

example (w : CSK10TypedResponseIdentification (Fin 1) (Fin 1)) :
    w.responseFunctional w.span.conditionalScore =
      w.responseFunctional w.span.insertedScore := by
  exact?

example (w : CSK10TypedPhysicalSpanBridge (Fin 1) (Fin 1)) :
    w.D = w.M + w.epsilon := by
  exact?

end DASHI.YM.P408
EOF
  "$runner" "$search_file"
fi

if [[ $# -ne 0 ]]; then
  echo "usage: $0 [--emit-olean] [--dependents] [--search]" >&2
  exit 2
fi

echo "PASS P408 local Lean 4.28 source validation"
