"""Build a deterministic SLR-to-numeric source-coordinate crosswalk.

Every target is mapped by an exact token sequence containing bounded context on
both sides. Ambiguous or absent sequences fail closed; surface-only matching is
never accepted.
"""
from __future__ import annotations

import argparse, hashlib, json, re
from pathlib import Path

TOKEN = re.compile(r"\w+(?:['’]\w+)?|[^\w\s]", re.UNICODE)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tokens(text: str) -> list[tuple[str, int, int]]:
    return [(m.group(), m.start(), m.end()) for m in TOKEN.finditer(text)]


def locate(seq: list[str], haystack: list[tuple[str, int, int]]) -> list[int]:
    words = [x[0] for x in haystack]
    return [i for i in range(len(words) - len(seq) + 1)
            if words[i:i + len(seq)] == seq]


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--slr-source", type=Path, required=True)
    p.add_argument("--numeric-source", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--context", type=int, default=16)
    args = p.parse_args()
    slr = args.slr_source.read_text(encoding="utf-8")
    numeric = args.numeric_source.read_text(encoding="utf-8")
    st, nt = tokens(slr), tokens(numeric)
    targets = [("Bush_19", 4061, 4065), ("Bush_22", 4310, 4314), ("he", 4534, 4536)]
    rows = []
    for name, start, end in targets:
        target = [i for i, (_, a, b) in enumerate(st) if a == start and b == end]
        if len(target) != 1:
            raise SystemExit(f"target {name} is not a unique SLR token")
        i = target[0]
        lo, hi = max(0, i - args.context), min(len(st), i + args.context + 1)
        sequence = [x[0] for x in st[lo:hi]]
        matches = locate(sequence, nt)
        if len(matches) != 1:
            raise SystemExit(f"{name}: context matched {len(matches)} numeric locations")
        j = matches[0] + (i - lo)
        surface, ns, ne = nt[j]
        if surface != slr[start:end]:
            raise SystemExit(f"{name}: mapped literal mismatch")
        rows.append({
            "name": name,
            "slr_span": [start, end],
            "numeric_span": [ns, ne],
            "surface": surface,
            "context_tokens_each_side": args.context,
            "context_token_sha256": hashlib.sha256(
                json.dumps(sequence, ensure_ascii=False, separators=(",", ":")).encode()
            ).hexdigest(),
            "unique_context_match": True,
        })
    result = {
        "schema": "gwb-slr-numeric-source-crosswalk-v1",
        "slr_source_sha256": digest(args.slr_source),
        "numeric_source_sha256": digest(args.numeric_source),
        "method": "exact-token-sequence-with-bounded-context",
        "nearest_name_matching": False,
        "rows": rows,
    }
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("GWB_NUMERIC_SOURCE_CROSSWALK_OK", len(rows))


if __name__ == "__main__":
    main()
