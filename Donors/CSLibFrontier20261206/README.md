# CSLib Frontier donor weld (2026-12-06)

This isolated package uses upstream Lean v4.37.0-rc1 and pins CSLib Frontier at
39bf4f39bb74e497204a508c06e3d308fa292e0f (transitive Mathlib pin
31ce06eaadf4a200c0e1407c5f10953cf606b8f8). No change to main project toolchain.
Build locally with `lake update` and `lake build DirectOwners` only after review.
No native elaboration or axiom audit has been performed, no CI or external PR.

Classical Fliess realization, and Nisan's separate layered ABP theorem, retain
their historical ownership. Upstream Hankel (Samuel Schlesinger, Olivia Daniels),
Rep (Anthropic, Samuel Schlesinger), and real-line/two-site price results
(Aviv Bar Natan, Samuel Schlesinger) are imports, not reattributed DASHI results.
Research direction and source-aligned contextual/phase and metric-spider synthesis:
Johl Brown / DASHI, agent-assisted; existing JMD/DASHI owners retain provenance.
See Agda Docs/SourceAttributionPolicy.md and PNP terminal roadmap §67.

The proof uses upstream `Rep` and `Matrix.cRank`, not a new automaton carrier.
Finite rank is an explicit hypothesis; abstract basis choice is not an efficient
acquisition algorithm. General commutative ring converse is not claimed.
The price file supplies only an already-known real-line pullback and exact numeric
obstruction to one proposed geometric mean; the full tripod is not yet certified.
