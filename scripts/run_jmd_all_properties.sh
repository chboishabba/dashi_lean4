#!/usr/bin/env bash
# Original JMD getter/cache + golden all-property proof. No CI or PG dependency.
# Input TSV: QID<TAB>original EntityData path<TAB>expected SHA256.
# Paths are interpreted relative to the caller's working directory.
set -euo pipefail
[[ $# == 2 ]] || { echo "usage: $0 PINNED_ENTITY_TSV OUTPUT_DIR" >&2; exit 2; }
manifest="$(realpath "$1")"
mkdir -p "$2"
out="$(realpath "$2")"
root="$(cd "$(dirname "$0")/.." && pwd)"
caller="$PWD"
limit="${JMD_TIMEOUT_SECONDS:-90}"
[[ "$limit" =~ ^[1-9][0-9]*$ && "$limit" -le 90 ]] || exit 2
[[ -f "$manifest" ]] || exit 2
total="$(awk 'NF {n++} END {print n+0}' "$manifest")"
((total > 0)) || exit 2
cd "$root"
git rev-parse HEAD > "$out/lean-head.txt"
sha256sum "$manifest" > "$out/manifest.sha256"
start=$SECONDS
done_count=0
held=0
declare -A seen=()
while IFS=$'\t' read -r qid path digest extra || [[ -n "${qid:-}" ]]; do
  [[ -z "$qid" ]] && continue
  [[ "$qid" =~ ^Q[1-9][0-9]*$ && "$digest" =~ ^[0-9a-f]{64}$ && -z "${extra:-}" ]] || exit 2
  [[ -z "${seen[$qid]:-}" ]] || { echo "duplicate QID $qid" >&2; exit 2; }
  seen[$qid]=1
  [[ "$path" = /* ]] || path="$caller/$path"
  dest="$out/$qid.all-properties.json"
  # Resume only with same source/checkout/manifest via fresh verifier run; retain old result until successful replacement.
  status=0
  timeout --kill-after=5s "$limit" lake env lean --run tools/JmdAllPropertiesRunner.lean "$qid" "$path" "$digest" "$dest.tmp" >"$out/$qid.log" 2>&1 || status=$?
  if [[ "$status" == 0 || "$status" == 3 ]] && jq -e --arg q "$qid" --arg sha "$digest" '.qid==$q and .entity_sha256==$sha and .recorded_statement_count==.checked_statement_count and .world_truth_paid==false' "$dest.tmp" >/dev/null; then
    mv "$dest.tmp" "$dest"
    sha256sum "$dest" > "$dest.sha256"
    ((status==0)) || held=$((held+1))
  else
    held=$((held+1))
    rm -f "$dest.tmp"
  fi
  done_count=$((done_count+1))
  elapsed=$((SECONDS-start))
  awk -v n="$done_count" -v total="$total" -v e="$elapsed" -v h="$held" 'BEGIN { if(e<1)e=1; printf "JMD %d/%d held=%d rate=%.3f entities/s ETA=%.1fs\n",n,total,h,n/e,(total-n)*e/n }'
done < "$manifest"
printf 'processed=%s held=%s total=%s\n' "$done_count" "$held" "$total"
((done_count==total && held==0))
