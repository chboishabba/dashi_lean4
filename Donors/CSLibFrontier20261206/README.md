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
The finite-group phase application supplies an identity Hankel minor and
matching group-state realization (all fields, including modular characteristic).
The price file supplies a conditional native receiver of the simultaneous
singleton graph-wire exponent theorem and a CAT(0) radial lift to arbitrary
finite-arity spiders, plus an exact squared Hilbert distortion bound.
The mathematical source consequence is unconditional over fields, but the
external spectral existence/conversion and native elaboration are still unpaid.
No new axiom is introduced to hide this gap.

External theorem: Péter Vrana and Jeroen Zuiddam, The asymptotic spectrum of
tensors is connected, arXiv:2611.34664v1 (2026-11-25), Theorem 4.12, explicitly
crediting Wigderson–Zuiddam Theorem 12.23 and Lemma 8.8; Theorem 6.8 / Corollary
6.15 for the complex non-crossing cut case. The original singleton complex
quantum functionals are Christandl, Vrana and Zuiddam, DOI 10.1090/jams/996.
CSLib Price.Basic credits Anthropic and Christian Reitwiessner; Geodesic credits
Vincent Liew. Basrak, Limit theorems for the inductive mean on metric trees,
DOI 10.1239/jap/1294170525, remains a classical metric-spider source.
No priority claim for the underlying spectral, metric-tree, or automata results.

First source commits (UTC; Melbourne AEDT +11h):
- Fliess candidate: 5d135b3ca96ffada85af9f7dbc4a777bfd059a21, 2026-12-06 05:26:18Z.
- Star and radial receiver: 14f045e2aec087bd24f98a77f5e1a182b22bda73, 2026-12-06 05:28:49Z.
- General finite-group phase: 1b95da927bf1d5888c9b8e7797404557a0a79843.
- Distortion receiver: 06fddf5045ab7058cdca2d95f9a86f1e8fb348f0.
These are source timestamps/identifiers, not kernel or publication receipts.
