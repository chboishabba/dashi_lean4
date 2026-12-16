#!/usr/bin/env python3
"""Audit actual Lean axiom output; no proof authority from text alone."""
import argparse
import pathlib
import re

UPSTREAM = (
    "riemannHypothesis",
    "riemannZeta_eq_zero_re",
    "LFunction_ne_zero_of_half_lt_re",
    "LFunction_eq_zero_re",
    "LFunction_eq_zero_re_of_isPrimitive",
)
ADAPTER = tuple("DASHI.AlpogeRH." + x for x in (
    "original_mathlib_rh",
    "original_riemann_zero_location",
    "original_dirichlet_nonvanishing",
    "original_dirichlet_zeros",
    "original_primitive_dirichlet_zeros",
    "original_dirichlet_zero_horizontal",
    "original_dirichlet_cosh_collapse",
))
CLAY = tuple("DASHI.AlpogeRH." + x for x in (
    "original_clay_rh",
    "original_clay_xi",
    "original_clay_mathlib_roundtrip",
    "original_all_zeta_subtype_critical",
    "original_all_xi_subtype_axis",
))
ROOT = tuple("MillenniumExternal.AlpogeRH." + x for x in (
    "originalXiZetaZeroEquiv",
    "originalXiParameter_im",
    "originalXiParameter_im_zero_iff",
    "originalXiZeroOnAxis_iff_zetaCritical",
    "clay_of_admitted_mathlib",
    "mathlib_of_clay",
    "clay_iff_mathlib",
))
XI = ("MillenniumExternal.AlpogeRH.originalAllXiZerosAxis_iff_allNontrivialZetaCritical",)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(txt, targets):
    result = {}
    for full in targets:
        # Lean v4.33.1 and v4.35.0 Elab/Print.lean printAxiomsOf.
        pat = (r"(?m)^(?:[^\r\n]*:\d+:\d+:[ \t]*info:[ \t]*|info:[ \t]*)?'"
               + re.escape(full)
               + r"' (?:depends on axioms:[ \t]*\[([^\]]*)\]|does not depend on any axioms)[ \t]*\r?$")
        receipts = list(re.finditer(pat, txt))
        if len(receipts) != 1:
            raise ValueError(f"expected one axiom receipt for {full}, got {len(receipts)}")
        raw = receipts[0].group(1)
        axioms = [] if raw is None else [a.strip() for a in raw.split(",")]
        if raw is not None and (not all(axioms) or len(axioms) != len(set(axioms))):
            raise ValueError(f"malformed axiom list for {full}")
        extra = set(axioms) - ALLOWED
        if extra:
            raise ValueError(f"unexpected axioms for {full}: {sorted(extra)}")
        result[full] = sorted(axioms)
    return result


def audit_version(txt, expected):
    if expected not in ("4.33.1", "4.35.0"):
        raise ValueError("unknown pinned Lean version")
    lines = [line.strip() for line in txt.splitlines() if line.strip()]
    if len(lines) != 1:
        raise ValueError("expected a single actual Lean version banner")
    match = re.fullmatch(r"Lean \(version ([0-9]+\.[0-9]+\.[0-9]+)(?:,.*)?\)", lines[0])
    if match is None or match.group(1) != expected:
        raise ValueError("actual Lean version differs from selected pin")
    return expected


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("upstream", "adapter", "clay", "root", "xi", "version"))
    parser.add_argument("log", type=pathlib.Path)
    parser.add_argument("--expected-version")
    args = parser.parse_args()
    try:
        if args.mode == "version":
            print("PASS exact Lean version:", audit_version(
                args.log.read_text(encoding="utf-8"), args.expected_version))
            return
        if args.expected_version is not None:
            raise ValueError("--expected-version applies only to version mode")
        result = audit(args.log.read_text(encoding="utf-8"), {"upstream": UPSTREAM, "adapter": ADAPTER, "clay": CLAY, "root": ROOT, "xi": XI}[args.mode])
    except (ValueError, OSError) as exc:
        parser.exit(1, f"BLOCKED: {exc}\n")
    for name, axioms in result.items():
        print(f"PASS axiom receipt: {name}: {axioms}")
    print(f"PASS {len(result)}/{len(result)} {args.mode} axiom receipts")


if __name__ == "__main__":
    main()
