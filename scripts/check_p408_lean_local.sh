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

if [[ "${1:-}" == "--emit-olean" ]]; then
  shift
  "$runner" -o YangMills/CSK10/P408CSK10Bidi.olean \
    YangMills/CSK10/P408CSK10Bidi.lean
fi

"$runner" YangMills/CSK10/P408CSK10Bidi.lean

if [[ "${1:-}" == "--dependents" ]]; then
  shift
  for source in \
    YangMills/CSK10/P408CSK10Indexed.lean \
    YangMills/CSK10/P408CSK10P33Bridge.lean \
    YangMills/CSK10/P408CSK10SignedCenter.lean; do
    "$runner" "$source"
  done
fi

if [[ $# -ne 0 ]]; then
  echo "usage: $0 [--emit-olean] [--dependents]" >&2
  exit 2
fi

echo "PASS P408 local Lean 4.28 source validation"
