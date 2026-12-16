#!/usr/bin/env bash
# Local source materialization for the existing five-theorem adapter.
# Original fork remains the default; the licensed editions are opt-in.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
SIDECAR="$ROOT/proofs/alpoge-lean433"
SOURCE="${GRH_P0_SOURCE:-original}"
case "$SOURCE" in
  original) DEFAULT="$ROOT/.local/alpoge-rh-v4331" ;;
  compact|readable) DEFAULT="$ROOT/.local/alpoge-grh-v4350" ;;
  *) echo "Unknown GRH_P0_SOURCE: $SOURCE" >&2; exit 2 ;;
esac
python3 - "$SIDECAR" "$SOURCE" "${1:-$DEFAULT}" <<'PY'
import json
import os
import pathlib
import subprocess
import sys

sidecar, source, target = pathlib.Path(sys.argv[1]), sys.argv[2], pathlib.Path(sys.argv[3]).resolve()
original = json.loads((sidecar / "fork_pin.json").read_text())
if source == "original":
    pin = original
    project = ""
    tree = None
    blobs = pin["git_blobs"]
else:
    pin = json.loads((sidecar / "licensed_rewrite_pin.json").read_text())
    edition = pin["editions"][source]
    project, tree = edition["project"], edition["tree"]
    if edition["git_blobs"]["src/Statements.lean"] != original["git_blobs"]["src/Statements.lean"]:
        sys.exit("BLOCKED: original statement blob mismatch")
    blobs = {**pin["root_git_blobs"], **{f"{project}/{p}": h for p, h in edition["git_blobs"].items()}}

def git(*args):
    return subprocess.check_output(["git", "-C", str(target), *args], text=True).strip()

def require(ok, why):
    if not ok:
        sys.exit("BLOCKED: " + why)

def clean():
    require(not git("status", "--porcelain=v1", "--untracked-files=all"), "dirty source checkout")
    flags = git("ls-files", "-v").splitlines()
    require(not any(s[:1] == "S" or s[:1].islower() for s in flags),
            "skip-worktree or assume-unchanged source paths")

verify_only = os.environ.get("GRH_P0_VERIFY_ONLY") == "1"
if not target.exists():
    require(not verify_only, "source disappeared during build")
    target.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "clone", pin["url"], str(target)], check=True)
require(target.is_dir() and (target / ".git").exists(), "not a source Git checkout")
require(pathlib.Path(git("rev-parse", "--show-toplevel")).resolve() == target, "wrong checkout root")
require(git("remote", "get-url", "origin") in {pin["url"], pin["url"].removesuffix(".git")},
        "unexpected source origin")
clean()  # reject local changes BEFORE changing HEAD
revision = pin["revision"]
git("cat-file", "-e", revision + "^{commit}")
if git("rev-parse", "HEAD") != revision:
    require(not verify_only, "source HEAD changed during build")
    git("checkout", "--detach", revision)
require(git("rev-parse", "HEAD") == revision, "source revision mismatch")
clean()
if tree is not None:
    require(git("rev-parse", f"HEAD:{project}") == tree, "edition tree mismatch")
for p, digest in blobs.items():
    require(git("rev-parse", "HEAD:" + p) == digest, "committed blob mismatch: " + p)
    require(git("hash-object", "--no-filters", str(target / p)) == digest,
            "working bytes mismatch: " + p)
root = target / project
require((root / "lean-toolchain").read_text().strip() == pin["toolchain"], "toolchain mismatch")
manifest = json.loads((root / "lake-manifest.json").read_text())
require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [pin["mathlib_revision"]],
        "Mathlib revision mismatch")
print(f"PINNED SOURCE {source}: {revision}")
print(f"PROJECT: {root}")
print(f"Verified {len(blobs)} Git blob and working-byte pins; exact statement interface.")
print("SOURCE PROVENANCE ONLY: no proof replay performed.")
PY
REPO=https://github.com/chboishabba/riemann-hypothesis-lean.git
PIN=7cbf7a0c32fca1badf05931879a37c3f8a2b03b4
MAIN_BLOB=dbd5db70bc11b35f18fa5751216ab335321e7bfc
STATEMENTS_BLOB=1cd1bce93344065936b2b392b23306254e0785ef
MATHLIB=0df444a360eaa60ab8c11dca51a86af692955474
# Entire proof/dependency source matches the community original 40e56bab.
SOURCE_TREE=b41b516b1f7baee4d83ced235ecc71fd43c97695
MANIFEST_BLOB=b4d1ec31575a26b2159ec3a262b482bc051f3f6f
LAKEFILE_BLOB=07e85dc8afcf28b4885a8f092154c8b74c8cf800
TOOLCHAIN_BLOB=a8afa7d1b02d96f0671eba854a8dc4b416beb473
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
TARGET="${1:-$ROOT/.local/alpoge-rh-v4331}"
if [[ ! -d "$TARGET/.git" ]]; then
  if [[ -e "$TARGET" ]]; then echo "Refusing non-git target: $TARGET" >&2; exit 2; fi
  mkdir -p "$(dirname "$TARGET")"
  git clone "$REPO" "$TARGET"
fi
origin="$(git -C "$TARGET" remote get-url origin)"
if [[ "$origin" != "$REPO" && "$origin" != https://github.com/chboishabba/riemann-hypothesis-lean ]]; then
  echo "Unexpected source origin: $origin" >&2; exit 2
fi
git -C "$TARGET" cat-file -e "$PIN^{commit}"
git -C "$TARGET" checkout --detach "$PIN"
[[ "$(git -C "$TARGET" rev-parse HEAD)" == "$PIN" ]] || exit 3
[[ -z "$(git -C "$TARGET" status --porcelain)" ]] || {
  echo "Source checkout is dirty; refusing to claim immutable source" >&2
  exit 3
}
[[ "$(git -C "$TARGET" rev-parse HEAD:src)" == "$SOURCE_TREE" ]] || exit 4
[[ "$(git -C "$TARGET" rev-parse HEAD:lake-manifest.json)" == "$MANIFEST_BLOB" ]] || exit 4
[[ "$(git -C "$TARGET" rev-parse HEAD:lakefile.toml)" == "$LAKEFILE_BLOB" ]] || exit 4
[[ "$(git -C "$TARGET" rev-parse HEAD:lean-toolchain)" == "$TOOLCHAIN_BLOB" ]] || exit 4
[[ "$(git -C "$TARGET" rev-parse HEAD:src/Main.lean)" == "$MAIN_BLOB" ]] || exit 4
[[ "$(git -C "$TARGET" rev-parse HEAD:src/Statements.lean)" == "$STATEMENTS_BLOB" ]] || exit 4
[[ "$(cat "$TARGET/lean-toolchain")" == "leanprover/lean4:v4.33.1" ]] || exit 4
python3 - "$TARGET/lake-manifest.json" "$MATHLIB" <<'PY'
import json,sys
manifest=json.load(open(sys.argv[1],encoding="utf-8"))
assert any(p["name"]=="mathlib" and p["rev"]==sys.argv[2] for p in manifest["packages"])
PY
printf 'PINNED ORIGINAL SOURCE: %s\nSHA: %s\nComplete source tree, dependency and statement pins: MATCH\n' "$TARGET" "$PIN"
printf 'NEXT (local-only, opt-in): cd %q && lake exe cache get && lake build Main\n' "$TARGET"
printf 'After Main builds in the source environment, check the authored RHAdmission.lean against EXACT this toolchain.\n'
printf 'No Lean/Agda checker has been invoked by this script.\n'
