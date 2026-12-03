# X369 native sparse attention — real analytic weld
Golden source: Agda #1550 commit b4fdf55eae25a1158f4fb658d40cddbf922c54ba,
Docs/roadmaps/X369NativeSparseRelationshipDiscoveryP020261203.md.
Runtime: LeechTransformer #5 commits 600a6c87 and f223f7e2.
Existing Lean owners audited: AgdaMirror/Core/IndexedRelationalHyperfabric.lean
(exact consumer factorisation and collision obstruction, not approximation);
AgdaMirror/Analysis/ResidualBudgetMarginCompilerExact.lean (separate rational
budget margins). Search index did not return attention/cylinder results;
directory inspection targeted AgdaMirror/Cognition/PNF, Core and Analysis.
No exhaustive all-PR Lean audit claimed.

Source-written theorem file AgdaMirror/Cognition/PNF/X369SparseAttentionResidualExact.lean:
- omittedRatioLE: exact real ratio bound;
- mixtureError: normed-space weighted-mixture bound given normalized means;
- cylinderMassUpper: finite real exp mass bound given score enclosure;
- CarryLedger / carryBalance: append/carry invariant n = r + 2*m,
  yielding at most n/2 merge events. Actual runtime trace admission separate.
No sorry, no asserted kernel acceptance. Remaining: normalized finite
weighted mean norm producer and actual Cauchy geometry score enclosure,
native directed rounding (including underflow), disjoint frontier trace,
amortized end-to-end discovery bound under explicit input conditions,
native training, and measured GPU acceptance. Agda remains golden;
Lean proof is a parallel authority, not imported as an Agda proof.
No CI invocation; no execution of Lean kernel in authoring environment.
