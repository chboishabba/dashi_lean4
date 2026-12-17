#!/usr/bin/env bash
set -euo pipefail

# Local Lean 4.28 runner for this checkout.  It reuses the already-present
# elan toolchain and the sibling Batteries build; it does not invoke Nix or
# download a closure.  The toolchain binaries carry a Nix interpreter path,
# so invoke them through the host loader available on this machine.

repo_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
toolchain="${LEAN428_TOOLCHAIN:-/home/c/.elan/toolchains/leanprover--lean4---v4.28.0}"
loader="${LEAN428_LOADER:-/usr/lib64/ld-linux-x86-64.so.2}"
batteries="${LEAN428_BATTERIES:-/home/c/Documents/code/agda2lean/comparison/.lake/packages/batteries/.lake/build/lib/lean}"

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
exec "$loader" --library-path "$toolchain/lib/lean:/usr/lib64:/usr/lib" \
  "$toolchain/bin/lean" "$@"
