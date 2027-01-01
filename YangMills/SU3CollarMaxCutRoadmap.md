# SU(3) collar max-cut roadmap

## Current branch

This roadmap is attached to the source-native collar branch. It does not merge PR #133 or import the divergent chart head, and it does not import terminal axiom-wrapper files.

## Landed finite source

- The enlarged-cube internal/collar/external split has an exact Wilson action decomposition.
- The normalized internal conditional expectation has strict positive denominator and exact exterior cancellation.
- The finite Gaussian-scale collar theorem supplies the literal Wilson small-field event mass.
- The finite-cube Taylor chain supplies the Wilson action versus quadratic action remainder.
- The exponential weight difference is converted into a pointwise Wilson-versus-quadratic integrand estimate in `LiteralSU3CollarSourceNativeStep.lean`.
- `su3_collar_gibbs_fubini_identity` supplies the full internal/collar/external Gibbs disintegration.
- `normalized_integral_ratio_of_pointwise_error_source` supplies the probability-measure numerator/denominator comparison.

## This cut

1. The commented collar-event source remains outside this finite-window cut; no unweighted Haar estimate is substituted for it.
2. `su3_collar_good_field_weight_error` derives the pointwise exponential-weight error from the public action remainder and action nonnegativity.
3. `su3_collar_good_field_integrand_error` multiplies that estimate by a bounded observable.
4. `LiteralSU3NormalizedResidualFloor` now contains a source observable, the centered normalized Wilson response, a positive `beta₀`, and a physical-lattice quantifier. The `residual_is_wilson` field is the same-object identity. A nonzero commutator does not inhabit the floor by itself.
5. `LiteralSU3SameTrajectoryRGIncrement.lean` is the shared-middle weld.  Each
   increment is definitionally tied to one collar good/bad comparison datum,
   and the E1 scalar limit is the `tsum` of that same increment sequence.
   D2 and N1 records carry explicit same-E1 identities, so they cannot silently
   switch to a different cutoff trajectory.
6. The geometric constructor now derives absolute summability and the explicit
   tail bound `∑ |increment m| ≤ C / (1 - q)` from `0 ≤ q < 1`; summability is
   no longer an independent field when the physical geometric majorant is
   available.  The normalized one-step ratio is exposed as the exact
   `2 M ε / Z` estimate consumed by that majorant.

## Exact remaining source fields

- A measurable-event indicator specialization of the full Fubini identity, so the collar event itself is written as an explicit boundary integral rather than only consumed through its literal Gibbs probability.
- Instantiation of the normalized ratio theorem with the collar-specific numerator, denominator, and good-event integrability witnesses.
- The residual is now `β · Var(A_L)` for the literal action-density observable on a finite nonempty `L` set and finite `[β₀, β₁]` window. The source and constructor are bound to that same object; arbitrary source observables cannot silently change the residual.
- `literalSU3_floor_of_variance_window` constructs the normalized floor algebraically from the exact finite-window variance target. No infinite-`β` ray remains.
- The all-scale RG norm induction consuming the normalized collar comparison.
- The physical summability/geometric majorant for the literal collar increments
  is still the one-step/all-scale RG input.
- E1 still needs the full Wilson cylinder/tightness source beyond the scalar
  trajectory observable.
- D2 still needs the same-E1 transfer-operator decay/gap source.
- N1 still needs the same-E1 renormalized cumulant lower bound.

## Branch hygiene

The divergent chart branch and PR #133 remain unmerged. The collar branch contains no terminal Clay axiom-wrapper files from that PR.

`clayYangMillsPromoted` remains `false`.
