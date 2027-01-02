# Literal SU(3) finite-window residual boundary

## Source and formalization boundary

The Wilson action is calibrated to K. G. Wilson, “Confinement of Quarks,”
*Physical Review D* 10 (1974), 2445–2459, DOI
[10.1103/PhysRevD.10.2445](https://doi.org/10.1103/PhysRevD.10.2445), and K.
Osterwalder and E. Seiler, “Gauge Field Theories on a Lattice,” *Annals of
Physics* 110 (1978), 440–471, DOI
[10.1016/0003-4916(78)90039-8](https://doi.org/10.1016/0003-4916(78)90039-8).
The identities below are DASHI formal reconstruction statements about the
existing definitions; they are not claims imported from those papers.

## Fixed source object

For `L : ℕ` with `[NeZero L]`, define on the literal carrier
`FourDimensionalGroupLinks SU3Matrix L`:

```lean
A_L U := fourDimensionalClassAction L su3ClassCost U 1
```

Existing declarations establish the relevant types and definitions:

- `fourDimensionalClassAction` in
  `YangMills/FourDimensionalCompactGroupLinks.lean` is exactly `β` times the
  finite plaquette sum.
- `su3ClassCost` and `su3FiniteWilsonProbability` in
  `YangMills/LiteralSU3WilsonCrossingBridge.lean` define the normalized SU(3)
  cost and its literal Wilson tilted probability measure.
- `su3WilsonExpectation` and `su3NormalizedWilsonResidual` in
  `YangMills/LiteralSU3CollarSourceNativeStep.lean` define the expectation and
  absolute centered response used by the current source-native floor.

Unfolding `fourDimensionalClassAction` gives the same-object identity

```text
fourDimensionalClassAction L su3ClassCost U β = β * A_L U.
```

Therefore, for `β ≥ 0`, the current residual with observable `A_L` reduces
algebraically to

```text
su3NormalizedWilsonResidual (fun _ U => A_L U) L β
  = β * Var_{su3FiniteWilsonProbability L β}(A_L),
```

provided the variance is written as
`E[A_L^2] - E[A_L]^2`. The absolute value drops because variance is
nonnegative. This reduction introduces no new source observable, law, or
normalization. It does not itself establish a positive lower bound.

## Finite-window route and first unresolved obligation

For a finite lattice set `I` and a compact coupling interval
`[βlo, βhi]` with `0 < βlo ≤ βhi`, the proposed floor follows if, for every
`L ∈ I`:

1. `A_L` is continuous and nonconstant on the literal link carrier.
2. Every nonempty open set of that carrier has positive mass under the literal
   Wilson tilted measure at every `β ∈ [βlo, βhi]`.
3. The finite-volume variance is continuous in `β` on the interval.

Items 1 and 2 imply strictly positive variance at every point of the compact
finite parameter set. Item 3 then permits the compact minimum. The factor
`β ≥ βlo > 0` preserves strict positivity.

The first unresolved Lean obligation is item 1 with its exact carrier and
quantifiers: construct, for each requested `L`, two literal link
configurations on which the finite sum
`∑ p ∈ fourDimensionalPlaquetteSet L, su3ClassCost (fourDimensionalPlaquette U …)`
takes different values. No theorem among the inspected SU(3) collar, crossing,
Haar-ball, and spatial-box files supplies this action nonconstancy statement.
The existing one-link open-ball positivity theorem
`su3_torus_ball_haar_pos` is not a substitute: it only gives positivity for a
particular product neighborhood. A general open-set result still needs to be
derived from full support of product Haar and absolute continuity of the
positive Wilson tilt. The SU(2) theorem
`native_wilson_self_covariance_pos_of_ne` is relevant proof-pattern evidence,
but its SU(2) carrier and bounded-continuous-function interface do not prove
the SU(3) specialization.

The next implementation should first prove the literal action nonconstancy
lemma for the exact finite `L` range. If that fails for a requested `L`, the
finite-window route fails at that `L`; no positive floor should be wrapped
around a missing witness. The no-go theorem in
`LiteralSU3NormalizedResidualFloorNoGo.lean` only excludes a floor that reaches
zero coupling and does not decide this positive compact-window route.
