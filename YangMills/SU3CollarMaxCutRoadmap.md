# SU(3) collar max-cut roadmap

## Current branch

This roadmap is attached to the source-native collar branch. It does not merge PR #133 or import the divergent chart head, and it does not import terminal axiom-wrapper files.

## Landed finite source

- The enlarged-cube internal/collar/external split has an exact Wilson action decomposition.
- The normalized internal conditional expectation has strict positive denominator and exact exterior cancellation.
- The finite Gaussian-scale collar theorem supplies the literal Wilson small-field event mass.
- The finite-cube Taylor chain supplies the Wilson action versus quadratic action remainder.
- The exponential weight difference is now converted into a pointwise Wilson-versus-quadratic integrand estimate in `LiteralSU3CollarSourceNativeStep.lean`.

## This cut

1. `su3_collar_weighted_marginal_transport` consumes the full literal Gibbs event mass from the finite collar theorem. The event is not replaced by an unweighted Haar estimate.
2. `su3_collar_good_field_weight_error` derives the pointwise exponential-weight error from the public action remainder and action nonnegativity.
3. `su3_collar_good_field_integrand_error` multiplies that estimate by a bounded observable.
4. `LiteralSU3NormalizedResidualFloor` is the exact same-object L5 source. Its positivity and uniform quantifiers are explicit. A nonzero commutator does not inhabit this record by itself.

## Exact remaining source fields

- Full Gibbs-to-collar Fubini identity for the collar event indicator. The current finite probability theorem gives the weighted event mass bound; the explicit disintegration equality still needs a measurable-event indicator proof.
- Integrability/normalization of the good-branch numerator and denominator, then integration of the pointwise error into the normalized comparison bound.
- A genuine normalized residual floor `δG > 0` for the moving Wilson marks, with cutoff and volume quantifiers. The commutator witness is only a nonzero local direction.
- The all-scale RG norm induction consuming the normalized collar comparison.
- E1 changing-cutoff continuum construction, D2 same-continuum spectral transfer, and N1 non-Gaussian survival.

## Branch hygiene

The divergent chart branch and PR #133 remain unmerged. The collar branch contains no terminal Clay axiom-wrapper files from that PR.

`clayYangMillsPromoted` remains `false`.
