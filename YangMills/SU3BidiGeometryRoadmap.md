# 4D SU(3) Yang--Mills bidi geometry roadmap

## Controlling shared middle

The controlling intermediate object is
`SU3BidiSharedMiddle State Obs`.  Its `sameFamily` is the existing centered
same-family weld.  It fixes, in one dependent object:

| component | source of truth |
|---|---|
| E1 cutoff law | `sameFamily.source.cutoffLaw` |
| E1 candidate law | `sameFamily.source.continuumLaw` |
| OS Hilbert carrier | `sameFamily.data.Hilbert` |
| discrete transfer | `sameFamily.transfer` |
| vacuum-orthogonal sector | `vacuumOrthogonalSubmodule sameFamily.vacuum` |
| Wilson generators | `sameFamily.centeredExcitationVector` |
| dense span | `sameFamily.dense_centered_span` |
| decay | `sameFamily.centered_excitation_pair_half_rate` |
| physical time | `physicalTime` |

No forward proof may select a different continuum law or transfer family after
this object is chosen.

## Bidi weld

The forward edge is already constructive:

`LiteralWilsonMarkedExpansionLocalizationSource`
→ `toPointwiseLocalizationSource`
→ `toMixedHalfRateSource`
→ the `sameFamily.source` field.

The backward edge is already constructive on the same carrier:

`sameFamily`
→ centered Wilson vectors
→ dense excitation span
→ `SpectralWindowLowerBound`
→ `no_sameH_subgap_transfer_window`.

`SU3BidiSharedMiddleWeld.lean` is the weld.  Its theorem
`shared_middle_accepts_forward_and_backward_edges` proves that the two edges
meet without a carrier conversion.

## Exact remaining source obligations

These are not new architecture.  They are the source fields needed to inhabit
the shared middle and its two physical consumers:

1. **D1 source identity:** inhabit
   `literalWilsonForwardSource marked = sameFamily.source` for the literal
   SU(3) marked Wilson expansion.  The finite contour crossover and entropy
   work supplies the finite side; the remaining identity is the original
   Wilson response/localization equality at every cutoff.
2. **E1 source convergence:** provide the actual gauge-field topology, uniform
   coercive moment bound, compact sublevels, and all bounded-continuous scalar
   limits consumed by `ContinuumProkhorov`.  That theorem then creates the
   unique `sameFamily.source.continuumLaw`; no second E1 law is permitted.
3. **D2 source identification:** provide the continuous-time OS extension and
   the same-H spectral-window lower-bound producer.  The dense half-rate
   theorem already kills every strict subgap window once that producer is
   attached to `sameFamily.excitationTransfer`.
4. **N1 source transport:** provide a renormalized finite four-point source
   with a uniform positive lower bound and convergence.  The theorem
   `same_E1_four_point_lower_bound` transports it to the same E1 limit, and
   `same_E1_four_point_nonzero` excludes Gaussian collapse.

## Order of execution

1. Construct the literal marked source and pay the source-identity equality.
2. Feed its actual laws into `ContinuumProkhorov`; retain the resulting law in
   the shared middle.
3. Attach the OS continuous semigroup and spectral-window producer to the
   existing transfer, then use the backward theorem.
4. Attach the renormalized four-point sequence to that same E1 law and use the
   N1 transport theorem.

The terminal Clay flag remains false until these source fields are inhabited.

## Finite-cube Taylor/BIDI intersection

`LiteralSU3FiniteCubeTaylorChain.lean` is the finite local intersection used by
the forward edge.  It now contains the explicit 136-coordinate fluctuation
carrier, the real exponential Mayer bound, the Mathlib Taylor norm estimate,
the factorial-strengthened Taylor boundary, and the ordered finite-product
telescoping identity.  Its `LiteralSU3FiniteCubeInput` keeps the local
curvature remainder and weighted activity mass on the same source object, and
`SU3BidiSharedMiddle.fromFiniteCubeTaylorChain` feeds that object directly into
the existing shared middle without a carrier conversion.

The remaining source-facing inputs are therefore explicit and local:

* the literal marked Wilson source and its equality to the selected
  `sameFamily.source`;
* the finite-cube curvature remainder bound;
* the weighted activity-mass bound needed by `oneStepRGNormEstimate`.

### BIDI reverse-solve of the finite cube

The forward and backward requirements now meet at the following typed
intersection rather than at a second terminal wrapper:

| forward requirement | shared-middle field | backward consumer |
|---|---|---|
| literal plaquette carrier | `literalSU3WilsonFiniteCubeInput` | `oneStepRGNormEstimate` |
| local tree-gauge Taylor remainder | `localTaylorRemainderBound` | finite-block curvature budget |
| Mayer mass on the same Wilson plaquettes | `weightedMassBound` | contour/activity norm |
| marked source response | `markedSource` plus `hSameSource` | `SU3BidiSharedMiddle.fromFiniteCubeTaylorChain` |

`literalSU3WilsonFiniteCubeInput` is the geometry-forward constructor.  It
fixes `Plaquette` to
`FourDimensionalTorusSite L × Fin 4 × Fin 4`, fixes the support to
`fourDimensionalPlaquetteSet L`, and fixes both action and Mayer activity to
the literal `SU3Matrix` Wilson definitions.  It therefore cannot be inhabited
by a surrogate finite index set.  The two remaining quantitative arguments
are the actual same-object curvature and weighted-mass inequalities.

The reverse solve is consequently:

1. derive the local Taylor remainder from the cube-tree gauge localization;
2. derive the weighted Mayer mass from the literal contour source;
3. use `literalSU3WilsonFiniteCubeInput_oneStepRGNormEstimate_from_action`;
4. pass the resulting finite source and the exact source identity into
   `SU3BidiSharedMiddle.fromFiniteCubeTaylorChain`.

No new continuum law, Hilbert carrier, or transfer operator is introduced at
this intersection.  The E1/D2/N1 consumers remain attached to the same
`sameFamily` object already fixed by the weld.

No new terminal Clay wrapper or promotion flag is introduced by this cut.
