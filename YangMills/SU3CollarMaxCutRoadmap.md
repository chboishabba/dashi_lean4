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

## Current normalized-collar weld

`LiteralSU3NormalizedWilsonCollarWeld.lean` fixes the two weights on one
internal collar fibre:

- `literalSU3CollarWilsonWeight` is the full Wilson action density;
- `literalSU3CollarGaussianWeight` is the quadratic cube density with the
  unchanged exterior remainder;
- `literalSU3CollarWilsonWeight_denominator_floor` gives the explicit finite-
  volume floor `exp (-12 * beta * L^4)`;
- `literalSU3Collar_good_fiber_pointwise_error` gives the literal good-fibre
  error constant `6 * (R+3)^4 * beta * C_prod(r) * r^3`;
- `literalSU3CollarNormalizedErrorConstant` and
  `literalSU3CollarContractionQ` are the resulting concrete `C` and `q`.

The kernel-checked smallness theorem is intentionally conditional on the
displayed scalar inequality `C < 1`; it does not relabel that inequality as a
proof. The next implementation phase must establish it from a normalized local
denominator floor and the Gaussian-scale radius, uniformly along the selected
Wilson trajectory.

## Full-chain shared-middle weld

`LiteralSU3NormalizedWilsonFullChain.lean` now puts the nine requested stages
on one source-native carrier:

- the literal Wilson fibre has a proved measurable bounded weight and the
  explicit same-fibre denominator floor;
- the Gaussian weight has a typed measurability source and a proved
  integrability theorem from its literal nonnegative `≤ 1` bound;
- a normalized good/bad fibre estimate records the exact weighted Fubini
  decompositions and derives the normalized ratio inequality;
- `LiteralSU3UniformCollarMajorant` gives concrete `C`, `q`, `0 ≤ q < 1`, and
  the geometric tail bound, while `LiteralSU3InfraredCrossoverMajorant`
  carries the post-crossover tail on the same increment sequence;
- `LiteralSU3FullChainSource` constructs the existing same-trajectory E1,
  D2, and N1 records without changing the trajectory or carrier.
- `LiteralSU3ContinuumOSSource` consumes the existing literal moment source and
  physical reflection weld, deriving one probability law, finite-prefix
  tightness, projective-prefix recovery, and continuum OS2 on that same law.

This is a weld, not a promotion: the source fields for global Gaussian
measurability, the physical `q < 1` inequality, the all-scale running-coupling
majorant, the E1 Wilson moment/cylinder source, the D2 recovery/gap source, and
the N1 renormalized cumulant remain explicit. `clayYangMillsPromoted` remains
`false`.

## Next phase: remaining lemmas, in order

The source-native algebraic/measure-theoretic weld for this phase is now in
`LiteralSU3NextPhaseWeld.lean`.  It provides the chart-floor implication, the
weighted event specialization of the literal Gibbs Fubini theorem, the exact
one-step `q < 1` consumer, beta-trajectory telescoping, the infrared tail
consumer, and same-object E1/D2/N1 transport lemmas.  These theorems do not
inhabit the physical source fields by themselves.

The chart portion is now stronger: the quantitative SU(3) Haar-ball lower
bound is lifted to arbitrary finite products, and the actual collar Wilson
fibre has a concrete positive chart-mass denominator floor.  The remaining
chart input is the sharper coercive/Jacobian estimate needed for uniform
trajectory constants.

The small-field transport also now exposes the exact same-object indicator
identity `literalSU3CollarSmallFieldIndicator_eq_colSet` and a direct
even-torus probability-to-bad-mass consumer
`literalSU3CollarWeightedBadMass_from_literal_probability`.

The shared-middle carrier is now explicit in
`LiteralSU3WilsonTrajectoryFibre.lean`: chart, Wilson/Gaussian weights,
residual, scale transport, and the E1/D2/N1 readbacks are indexed by the same
trajectory fibre.  The remaining work is therefore numerical/source-native:
populate this carrier from the actual running Wilson trajectory and prove the
uniform estimates listed below.

The concrete constructor
`literalSU3IndexedWilsonFibre_of_literalCollar` now instantiates that carrier
with the literal restricted Wilson and quadratic collar weights.  The helper
`LiteralSU3LiteralCollarTrajectoryInput.ofQuadraticAction` reduces the
Gaussian source to the actual measurable quadratic-action field at each scale;
the field is intentionally still explicit until that measurability theorem is
proved from the chart assembly.

The normalized comparison is now also welded to the trajectory increment:
`LiteralSU3CollarNormalizedSource.toStepDatum_increment_bound` consumes the
existing ratio estimate, and
`LiteralSU3NormalizedCollarTrajectoryInput.toRG` converts a per-scale family
of literal normalized sources plus a concrete geometric majorant into the
existing summable same-trajectory RG record.  The remaining q-gate is only the
source-native proof of that geometric majorant, not a carrier-conversion gap.

1. **Normalized local denominator floor.** Replace the crude full-volume floor
   with a source-native lower bound for the same collar fibre, using the
   exponential-chart Haar density and tree-gauge quadratic coercivity. Prove it
   for the actual `w` above, not for a decoupled model.
2. **Good-fibre mass transport.** Prove the weighted Fubini identity that
   transports the literal Wilson good-collar event to the internal fibre at
   fixed collar/exterior data, and bound the bad branch by `2 * M * delta`.
3. **Pointwise-to-normalized comparison.** Prove integrability of the concrete
   Gaussian weight on the same fibre and apply the ratio theorem with the local
   denominator floor.
4. **Concrete one-step contraction.** Choose the Gaussian-scale `r`, `delta`,
   and running-coupling regime; prove the explicit
   `2*M*delta + 2*M*epsilon/Zfloor < 1`, yielding `q < 1` and a uniform `C`.
5. **All-scale trajectory.** Instantiate the geometric majorant in
   `LiteralSU3SameTrajectoryRGIncrement` and prove its beta-remainder and
   infrared-crossover hypotheses along the literal trajectory.
6. **E1 continuum source.** Prove tightness, projective consistency, and
   OS0/OS1/OS3/OS4/OS5 convergence for the same changing-cutoff Wilson family.
7. **D2 same-object spectral transfer.** Prove identification of the E1 OS
   Hilbert space, Mosco/strong-resolvent recovery, vacuum projection
   continuity, and a positive vacuum-orthogonal gap.
8. **N1 same-object interaction.** Transport a renormalized gauge-invariant
   observable and prove a uniform nonzero connected four-point cumulant lower
   bound in the same E1 limit.

## Exact next source obligations after `LiteralSU3NextPhaseWeld`

1. Instantiate `LiteralSU3ChartLocalDenominatorSource` with the actual
   exponential-chart image and prove its chart mass and pointwise Wilson
   lower bound from the collar background/coercivity data.
2. Export a public measurable quadratic-action theorem and use it to build
   `LiteralSU3GaussianWeightMeasurabilitySource.ofQuadraticAction` for every
   selected collar fibre.
3. Apply `literalSU3CollarWeightedGoodMass_fubini` to the measurable literal
   small-field event and identify its fibre indicator with
   `su3CollarSmallFieldColSet`; then derive the weighted bad mass.
4. Supply the same-object scalar inequality
   `literalSU3CollarNormalizedErrorConstant < 1` uniformly on the selected
   trajectory.  The theorem `literalSU3CollarOneStepQ_lt_one` then gives the
   concrete `q < 1`.
5. Supply the literal running-coupling remainder and crossover hypotheses to
   `LiteralSU3RunningBetaSource` and `LiteralSU3InfraredCrossoverSource`.
6. Instantiate the five OS0/OS1/OS3/OS4/OS5 fields in
   `LiteralSU3WilsonE1OS0OS5Source` for the changing-cutoff Wilson family.
7. Instantiate same-E1 Hilbert identification, Mosco recovery, vacuum
   projection continuity, and the positive gap in
   `LiteralSU3SameE1MoscoGapWeld`.
8. Supply the finite renormalized cumulant eventual lower bound and its
   same-E1 limit to `LiteralSU3SameE1RenormalizedFourPointSource`.

### Next-phase handoff

1. `literalSU3CollarGaussianWeight_measurable_of_chart`: extend the chart-ball
   `AEMeasurable su3LogCoords` result to the selected good-fibre indicator and
   instantiate the Gaussian measurability source.
2. `literalSU3CollarWeightedGoodMass_fubini`: rewrite the literal Gibbs mass of
   the good collar event with `su3_collar_gibbs_fubini_identity` and
   `su3CollarSmallFieldEvent_eq_preimage`, then derive the weighted bad mass.
3. `literalSU3CollarLocalDenominatorFloor`: lower-bound the same Wilson fibre
   by the chart image of the quadratic coercivity ball, retaining the Jacobian
   lower bound in the normalized denominator.
4. `literalSU3CollarOneStepQ_lt_one`: instantiate the Gaussian radius and
   beta threshold to produce one uniform concrete `C` and `q < 1`.
5. `literalSU3SameTrajectoryInfraredMajorant`: prove the beta-remainder and
   crossover tail hypotheses for the literal running-coupling sequence.
6. `literalSU3WilsonE1Source`: prove the actual Wilson finite-prefix moment
   bound and the remaining OS0/OS1/OS3/OS4/OS5 transport. Tightness,
   projective-prefix recovery, and OS2 now have direct consumers in
   `LiteralSU3ContinuumOSSource`.
7. `literalSU3SameE1MoscoGap`: identify the finite transfer operators with the
   E1 OS Hilbert space and construct Mosco recovery plus positive gap transfer.
8. `literalSU3SameE1RenormalizedUrsell`: define the renormalized observable on
   that E1 source and prove the uniform `κ₄ > 0` connected four-point lower
   bound.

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

## Local Gaussian source cut landed

`LiteralSU3CollarLocalGaussianSource.lean` now exposes the source-native
restricted target that was missing from the previous weld:

- explicit finite upper bound for the collar rest action;
- explicit `48 * β * (R + 3)^4 * r^2` upper bound for the quadratic cube
  action on the measurable chart-good fibre;
- Gaussian weight `AEMeasurable` and integrability on that restricted fibre;
- a restricted Gaussian denominator floor retaining the chart mass;
- the ordered-field theorem reducing the concrete normalized `q < 1` gate to
  one displayed local-floor/error inequality.

The theorem is deliberately restricted to the chart-good fibre.  It does not
assert global `su3LogCoords` measurability or turn the local scalar gate into
a uniform RG theorem.

The constructor `LiteralSU3RestrictedGaussianFloorData.of_good_fibre` now
packages the explicit finite action upper bound and a supplied positive chart
mass into the denominator-floor source.  The next phase is therefore not a
carrier weld.  Its exact source obligations are:

1. prove a uniform lower bound for that chart mass along the selected Wilson
   trajectory;
2. instantiate the scalar gate
   `2 * M * δ + 2 * M * ε / z < 1` and obtain numerical `C` and `q < 1`;
3. prove the literal running-coupling remainder and infrared crossover;
4. prove the actual Wilson E1 tightness/cylinder source and OS0, OS1, OS3,
   OS4, OS5 on the same changing-cutoff law;
5. identify the same E1 OS Hilbert space, prove Mosco/strong-resolvent
   recovery, and transfer a positive vacuum-orthogonal gap;
6. define the same-E1 renormalized observable and prove a surviving connected
   four-point lower bound `κ₄ > 0`.

The final five items remain physical source inputs.  This branch does not
replace them with terminal axioms or promote `clayYangMillsPromoted`.

## Next phase exact lemmas after this cut

1. Prove a same-trajectory lower bound for the **mass** of the chart-good
   fibre, uniform in the selected collar/exterior data; the current floor
   consumes that positive mass explicitly.
2. Instantiate the local error ratio
   `2 * M * δ + 2 * M * ε / z < 1` with the Gaussian radius and the literal
   Wilson trajectory, yielding numerical `C` and `q` rather than a supplied
   scalar inequality.
3. Prove the running-coupling remainder and the post-crossover majorant for
   that same trajectory.
4. Supply the actual Wilson cylinder moment/tightness source and transport
   OS0, OS1, OS3, OS4, and OS5 on the same E1 limit.
5. Supply same-E1 transfer-operator identification, Mosco/strong-resolvent
   recovery, vacuum projection continuity, and a positive vacuum-orthogonal
   gap.
6. Supply the same-E1 renormalized observable and a uniform surviving
   connected four-point lower bound `κ₄ > 0`.

Items 3--6 remain physical source inputs.  No terminal theorem is promoted by
this roadmap update.


The trajectory source now exposes its concrete normalized increment bound,
absolute-sum bound, and finite-prefix convergence directly.  Thus the
remaining all-scale input is exactly the numerical source bound supplying
`C`, `q`, and the beta/IR estimates; summability and scalar trajectory
convergence are no longer separate weld obligations.


## 2027-01-02 chart/branch weld

Added `LiteralSU3CollarChartGoodBad.lean`.

Closed in this cut:

- `literalSU3ChartLog` is the measurable indicator representative on the
  (1/6) SU(3) chart ball.
- `literalSU3ChartCubeQuadAction` is a globally measurable quadratic-action
  representative.
- Under the explicit four-link chart coverage predicate, the representative
  equals the original `su3CubeQuadAction`.
- The actual collar assembly is measurable in the internal Wilson fibre.
- The original quadratic action is AEMeasurable on any measurable restricted
  fibre whose points satisfy that coverage predicate.
- The literal `literalSU3CollarGoodFiber` Wilson/Gaussian pointwise error is
  exported after zero extension, and the normalized good-branch ratio bound is
  instantiated on the same fibre.

Still source inputs, not promoted by this cut:

- measurable coverage of the full selected collar fibre;
- the fixed-fibre Wilson/Gaussian denominator floors for the good branch;
- the averaged bad-mass-to-normalized-ratio transport;
- numerical (C,q) with (q<1);
- beta remainder/IR crossover, E1, D2, and N1 physical sources.

## 2027-01-02 selected-fibre source weld

Added `LiteralSU3CollarSourceWeld.lean`.

Closed in this cut:

- `literalSU3CollarFullChartFibre` is the selected internal Wilson fibre whose
  membership is exactly the four-link chart coverage predicate.
- Membership transports directly to the chart/quadratic-action equality on the
  assembled full Wilson configuration.
- `literalSU3CollarLocalizedChartFibre` is the measurable preimage of the
  existing literal cube-localization event, and its points are proved to
  satisfy the four-link chart coverage predicate using the explicit four-edge
  decomposition of every cube plaquette.
- `literalSU3CollarChartGoodFibre` is a genuinely measurable internal-fibre
  carrier using the chart-indicator logarithm.  On that carrier the indicator
  logarithm is converted back to `su3LogCoords`, and the literal Wilson versus
  quadratic weight error is obtained from the existing Taylor-chain theorem.
- `LiteralSU3GaussianChartFloorData.denominator_floor` proves the fixed-fibre
  Gaussian denominator floor from a measurable positive chart, its Gaussian
  integrability source, and the local upper bound on the quadratic-plus-rest
  action.
- `normalized_bad_branch_bound` transports a weighted bad mass estimate into a
  normalized observable ratio on the same probability measure.
- `normalized_bad_branch_from_probability` specializes that transport to a
  literal probability bad-event bound.
- `literalSU3CollarBadObservable_from_literal_probability` consumes the
  existing even-torus Wilson small-field probability theorem and produces the
  normalized bad-observable mass estimate on the literal Wilson probability
  measure.
- `LiteralSU3UniformNumericalSource.toMajorant` welds any proved numerical
  `(C,q)` source into the existing trajectory majorant without changing the
  indexed fibre.

The remaining inputs are now isolated at the source boundary rather than
hidden in a wrapper: a measurable full-fibre coverage/mass theorem, a concrete
local action upper bound for the Gaussian chart floor, the Wilson-versus-
Gaussian numerical inequality `q < 1`, and then the literal running-coupling,
continuum OS, same-E1 Mosco/gap, and same-E1 renormalized cumulant sources.


## Running-beta/all-scale source weld (2027-01-02)

Added `LiteralSU3WilsonRunningBetaSource.lean` and its audit test.

This weld consumes the local normalized collar result without changing the
Wilson carrier:

- `LiteralSU3WilsonRunningBetaData` carries the literal beta recurrence,
  weak-coupling floor, `Cβ / β` remainder estimate, and the legacy summable
  remainder bound used by the existing trajectory consumer.
- `literalSU3RunningBetaSource_ofWilsonTrajectory` proves the recurrence
  iterate and the uniform remainder consequence from `β ≥ beta_star`.
- `LiteralSU3WilsonCollarStepSource.of_error_radius` consumes the checked
  local `q < 1` theorem.  `of_even_wilson` also transports the even-torus
  weighted bad-mass theorem into that same finite Wilson step.
- `LiteralSU3WilsonAllScaleRGSource` binds the per-scale collar q values,
  beta trajectory, geometric majorant, and infrared tail on one source object,
  and derives summability plus conversion to
  `LiteralSU3SameTrajectoryRGIncrement`.

These are source-native consumers, not fabricated physical inhabitants.  The
actual `Cβ / β` Wilson remainder, uniform geometric majorant, and infrared
tail remain explicit fields until proved from the literal RG calculation.

### Exact next source obligations

1. Inhabit `LiteralSU3WilsonRunningBetaData.remainder_bound` and prove its
   crossover-domain validity from the normalized Wilson activity.
2. Inhabit `LiteralSU3WilsonAllScaleRGSource.majorantC`,
   `majorantQ`, `increment_bound`, and the tail fields for D1/KP.
3. Prove changing-cutoff Wilson tightness, projective consistency, and
   OS0/OS1/OS3/OS4/OS5 transport for E1.
4. Identify the same-E1 OS Hilbert space and finite transfer operators; prove
   Mosco/strong-resolvent recovery, vacuum projection continuity, and the
   positive vacuum-orthogonal gap for D2.
5. Define the same-E1 renormalized observable and prove the connected
   four-point lower bound `κ₄ > 0` for N1.
6. Wire those five inhabited source packages into the terminal theorem; keep
   `clayYangMillsPromoted = false` until then.


## Weak-coupling remainder extraction consumer (2027-01-02)

Added `LiteralSU3WeakCouplingRemainder.lean`.

The new shared-middle record is `LiteralSU3WeakCouplingStepSource`.  It
requires the exact same-object coefficient extraction inequality
`|remainder| ≤ Cstep * collarError` and an explicit weak-coupling bound
`collarError ≤ Cerror / beta`.  From those fields it proves
`|remainder| ≤ (Cstep*Cerror) / beta` with no new axiom.

`LiteralSU3WeakCouplingTrajectorySource.toRunningBetaData` then fills the
existing `LiteralSU3WilsonRunningBetaData.remainder_bound` field from a
family of those extracted steps, while preserving the beta recurrence and
same trajectory.

The exact unpaid physical lemma is now isolated: construct the coarse
plaquette coefficient extraction map from the normalized Wilson collar
expectation and prove its `Cstep` inequality.  The local `q < 1` theorem
alone does not provide that coefficient identity.  Infrared crossover,
all-scale KP, E1, D2, and N1 remain downstream source obligations.
