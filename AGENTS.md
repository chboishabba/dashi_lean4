# Lean proof-work instructions

## T3 worktree policy

Use the shared checkout for delegated T3 work by default. Delegations must
pass `isolation: "shared"`; do not create private worktrees unless the task
explicitly requires isolation. Before removing a worktree, preserve any
uncommitted changes and verify that its committed branch is merged or pushed.

## Project-directory working rule

Always work from the active project/repository directory and keep generated
outputs there. Do not copy or clone the project into `/tmp/`, and do not use
`/tmp/` for source trees, worktrees, builds, or artifacts unless it is strictly
necessary for the task or the user explicitly requests it. If a temporary
location is unavoidable, state why and clean it up when finished.

## Navier–Stokes: reuse canonical mathematical owners

Before creating or extending an `NSBControl/Rational345RNNN*.lean` file,
inspect the existing real radius-four proof chain, in this order:

1. `NSBControl/Rational345R823DecisionFreeze.lean` — terminal auxiliary reserve decision and explicit physical-integral witness.
2. `NSBControl/Rational345R823RealR749R760.lean` — original-multiplicity signed cells and complete same-object R760 fold.
3. `NSBControl/Rational345R823RealSemanticProvenance.lean` — literal reserve/demand definitions.
4. `NSBControl/Rational345R830PhysicalPacketSegment.lean` — physical real-time negative trajectory.
5. `NSBControl/Rational345Round71TrajectoryPhysical.lean` — Fourier reality and transversality along the real Galerkin flow.

For A/B/C/D navigation use the registered routes in the sister
`dashi_agda/config/ns-round-extraction-targets.json`, via
`python scripts/ns_canonical_focus.py --route R823` from that repository.

The R823 theorem is a **source-written challenge to an auxiliary universal
reserve shortcut**, not a proof of the official unforced periodic Clay B
alternative. Kernel certification is not conferred by a source declaration,
Boolean flag, classifier or agent summary; independently validate exact
dependency, theorem statement and axiom/build receipts.

Prefer repairing an exact existing theorem over creating another numbered
module or a conditional carrier that just renames the unpaid proposition.
Preserve attribution and original signed-cell multiplicities. Newly added
numbered modules require a concrete source/semantic necessity, not another
scheduler or proof-status wrapper.

## Focused Lean checks

Use the repository runner for focused Lean 4.28 checks:

```bash
scripts/run_lean428_local.sh YangMills/Path/To/Target.lean
```

The runner prefers an already-installed Nix Lean 4.28 release when it finds
one, because the repository's existing Mathlib OLean cache was produced by
that compatible release. It uses the repository's existing dependency
artifacts and never builds Mathlib. Do not invoke an ad-hoc Lean/Nix binary,
copy a runner from a temporary directory into the repository, or rebuild
Mathlib merely to perform a focused check. If the required cached dependency
artifacts are absent, report that as the verification blocker. Use `#print
axioms` on the target declarations when auditing a new proof.

When the runner has selected the existing Nix v4.28.0 release build, it
automatically uses the supported direct-launch compatibility mode. The explicit
form remains available when a particular store path must be selected:

```bash
LEAN428_TOOLCHAIN=/nix/store/<lean4-4.28.0-store-path> \
LEAN428_DIRECT=1 \
scripts/run_lean428_local.sh YangMills/Path/To/Target.lean
```

`LEAN428_DIRECT=1` is only for a toolchain whose OLean headers match the cache;
the store path must resolve to Lean 4.28.0. The runner still supplies the
repository and prebuilt dependency search paths, and this mode never invokes a
Mathlib build.
