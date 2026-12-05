# Direct Lax owner audit (Section 63)

Isolated from the recipient Lean 4.28.0 build. Source package only, not kernel accepted. Pinned Lax concepts/proofs dependency graph is declared by the upstream proofs/lakefile.toml and concepts/lakefile.toml, which were inspected at the pinned revision. The root package is deliberately unchanged.

Local acceptance: from this directory resolve the pinned Lake dependencies and build DirectOwner. Inspect every print-axioms result; do not promote a declaration while non-foundational concept axioms remain. In particular Streaming.circuit_machine has a deeper verifier compilation dependency chain. Do not infer exact recipient machine clock or exponent from polynomial class equivalence. The physical donor-word parser is in Agda PR #1548; native integration of the fixed verifier program and physical resource bound remains unpaid.

Attribution: Édouard Bonnet, cook-levin 905f2da2698d5b38002676f74632aa716e731389; classical-complexity 0c0840319318215fd7b36a9a822b81ce55cf6941. Source is adapted from the original proof bodies, not claimed as a novel Cook–Levin theorem.
