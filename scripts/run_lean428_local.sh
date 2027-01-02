#!/usr/bin/env bash
set -euo pipefail

# Local Lean 4.28 runner for this checkout.  It reuses the already-present
# Lean and OLean artifacts; it never builds Mathlib.  When the matching Nix
# release binary is already in the store, prefer it because the cached Mathlib
# headers were produced by that release build.  Otherwise use the pinned elan
# toolchain through the compatibility loader.

repo_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
default_direct=0
if [[ -n "${LEAN428_TOOLCHAIN:-}" ]]; then
  toolchain="$LEAN428_TOOLCHAIN"
else
  toolchain=""
  for candidate in /nix/store/*-lean4-4.28.0; do
    if [[ -x "$candidate/bin/lean" ]]; then
      toolchain="$candidate"
      default_direct=1
      break
    fi
  done
  if [[ -z "$toolchain" ]]; then
    toolchain="/home/c/.elan/toolchains/leanprover--lean4---v4.28.0"
  fi
fi
loader="${LEAN428_LOADER:-/usr/lib64/ld-linux-x86-64.so.2}"
batteries="${LEAN428_BATTERIES:-$repo_dir/.lake/packages/batteries/.lake/build/lib/lean}"
direct="${LEAN428_DIRECT:-$default_direct}"

if [[ ! -x "$loader" || ! -x "$toolchain/bin/lean" || ! -d "$batteries" ]]; then
  echo "Lean 4.28 local prerequisites are missing" >&2
  exit 2
fi

deps=()
while IFS= read -r path; do
  deps+=("$path")
done < <(find "$repo_dir/.lake/packages" -type d -path '*/.lake/build/lib/lean' -print)

lean_path="$repo_dir:$repo_dir/.lake/build/lib/lean:$batteries:$toolchain/lib/lean"
for path in "${deps[@]}"; do
  lean_path="$lean_path:$path"
done

export LEAN_PATH="$lean_path"
export PATH="$repo_dir/.lean428-bin:$PATH"

# Some cached v4.28.0 OLean artifacts are produced by the Nix release build,
# whose Lean commit differs from the elan toolchain while retaining the same
# public version.  In that case the Nix executable must be invoked directly so
# its embedded RUNPATH selects its matching glibc; routing it through the host
# loader causes either an OLean-header mismatch or a GLIBC_PRIVATE failure.
if [[ "$direct" == "1" ]]; then
  exec "$toolchain/bin/lean" "$@"
fi

exec "$loader" --library-path "$toolchain/lib/lean:/usr/lib64:/usr/lib" \
  "$toolchain/bin/lean" "$@"
