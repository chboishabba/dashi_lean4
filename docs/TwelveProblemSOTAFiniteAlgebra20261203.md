# Twelve-problem SOTA: finite algebra completion cut

2026-12-03. Companion to Agda golden [PR #1568](https://github.com/chboishabba/dashi_agda/pull/1568), controlling [roadmap](https://github.com/chboishabba/dashi_agda/blob/193a69749686bd8a8e4ea6831b71aac74ea7b402/Docs/roadmaps/TwelveProblemSOTAWeld20261203.md). This isolated branch is based on Lean main with Mathlib v4.28.0. Original Agda owners remain authoritative; no semantic replacement. Proof source commit 337794241d7cb2aa699376aa921db2871d9c3241.

## Exact source additions

[Integration/TwelveProblemFiniteAlgebraExact.lean](../Integration/TwelveProblemFiniteAlgebraExact.lean)

- Matrix: original Strassen seven multiplication formulas, with explicit exact 2x2 correctness over a commutative ring. Not yet a recursive size/cost theorem, arbitrary field asymptotic upper or lower bound, or GPU runtime theorem. Strassen 1969 doi:10.1007/BF02165411.
- LP: finite rational matrix/transpose pairing by finite sum exchange; signed weak duality on unrestricted primal variables and nonnegative dual multipliers; exact tight optimum, negative certificate of infeasibility, and unbounded feasible ray with positive objective. No strong duality proof or algorithm constructing certificates. This removes the nonnegative row-value hypothesis of the first Agda consumer, at the Lean statement level only. The original NS affine Farkas owner is a specific ansatz, not this entire problem.
- Code: concrete finite binary linear syndrome via ZMod 2, additive observation and error-only syndrome for a valid codeword. No syndrome-decoding producer, attack, or scheme security result. The Agda generic syndrome/noisy residual distinction is preserved.

## Existing Lean prior art, no duplicate import

Reopened original #78 at 32a7c06f2795427680173a3e61ec00c55e2e21fe: Integration/OpenAIMath/UpstreamPin.lean and Upstream378FiniteCNFBridge.lean. The latter is intentionally gated on the newer upstream toolchain and exact SAT/Encoding declarations; it is not imported here. Reopened #119 at 3c7ec2f03f46cdb4344c207c8d9b15b1b8a25199: Welds/PNPTerminalConsumerLeavesExact.lean; C/H/S remains the original endpoint and finite source types. Do not duplicate that endpoint or infer P=NP from the new SAT source. RH/GRH upstream proof and NS actual theorem carriers need pinned independent source and comparison. All other lanes and exact negative controls are recorded in the Agda controlling roadmap.

Next: version-pin post-November-14 upstream matrix/LP, ETH and RH/NS sources; inspect actual declarations and axioms; prove carrier and cost equivalence. For matrix and LP, reverse-solve from actual upstream witness algorithm/obstruction into native cylinder contraction and exact finite certificate consumers. For remaining cryptographic lanes use published standard correctness/test vectors, without equating a finite receipt with a security claim.

Acceptance: proof bodies written, neither Lean nor Agda nor Lake installed in this runtime, no CI invoked; no kernel receipt, no externally imported theorem, no claim of end-to-end closure. The exact files are committed together with this roadmap. Native local replay from repository root, with the existing Mathlib pin, is the next acceptance gate.
