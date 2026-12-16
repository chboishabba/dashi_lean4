# Original Weierstrass E36 ramification — 2026-12-04

Scope: Weierstrass guide https://github.com/meta-introspector/vesper-studio/blob/main/examples/supersingular/weierstrass.md (meta-introspector/JMD attribution; not executed). Classical uniformization/CM identities are classical, not DASHI inventions. Agda companion #1570, historical #1260 and #1291 are separate consumers. Use current main native owner, not stale #73; no E32/BSD or Monster/VOA promotion.

## Source recovery and delivered cut

Main owns Integration/EisensteinJZeroCMEndomorphismExact.lean (quadratic point relation), EisensteinJZeroCMConcreteExact (original fraction-field E36), EisensteinCMOrderActionExact (ring action), EisensteinRamifiedThreeExact (norm and square). New Integration/EisensteinWeierstrassRamifiedExact.lean composes these owners into actual additive endomorphism lambda = 1-R and conjugate lambda = 1-R^2; source-written square, dual composition [3], even-power identity and kernel iff fixed. Also writes cleared affine numerators and inverse cubic; these are NOT a formally constructed algebraic curve morphism. No kernel run/CI.

For lambda=1-omega, x≠0, actual chord P-R(P) uses m=2y/(lambda*x); X=(x^3+4)/(lambda^2*x^2), Y=y*(x^3-8)/(lambda^3*x^3). Identities (1+omega)*lambda^2=3, 2lambda^2-lambda^3=3, lambda^6=-27. The map preserves the curve, pulls back dx/(2y) by lambda, and has kernel O,(0,±1) over characteristic zero. Nonzero group endomorphism over algebraic closure is a separable isogeny of degree 3 by classical elliptic geometry. On Q(omega)-rational points alone surjectivity, all geometric torsion or faithful CM embedding do NOT follow.

Reverse solve: x^3-lambda^2*X*x^2+4=0, recover y from lambda^3*x^3*Y/(x^3-8) when denominator nonzero. Exceptional Y=0, x^3=8 or infinity must be handled in geometric fibre construction. The kernel gives exactly three translates per geometric fibre; do not assume rational lifts. For E(C)=C/(c O), choose c such that g2=0,g3=-4; z maps to (wp(z),wp'(z)/2). Note sign convention: wp(omega*z)=omega*wp(z), wp' invariant. Multiplication by lambda commutes with phi.

## Exact next gates

W0 original main source recovery complete. W1 new point-endomorphism identities/numerator source written; kernel check and transitive axioms pending. W2 prove actual affine group law equals the rational map in Lean including infinity and x=0, certify exceptional inverse cases and geometric base extension. W3 formalize geometric isogeny degree and geometric fibre surjectivity/ker cardinality; build exact sequences 0 -> E[lambda] -> E[lambda^(n+1)] -> E[lambda^n] -> 0. W4 prove same-curve complex uniformization and quotient identification, or obtain geometric module basis independent of analytic uniformization; keep distinction explicit. W5 transport actual lambda-adic signed digits, carry and projections using Agda #1570/#1260, not digitwise F3 addition. W6 identify intrinsic Weil pairing on E[3^n] with oriented determinant and root of unity; odd lambda depth is not a full 3^n torsion module. W7 consumer integration: signed y / inverse orientation, exact orbit fibres, elliptic plot including infinity; no claim that scalar j or x determines the point. Keep external guide and E36 local arithmetic attribution. No unrelated filtration work.

Local regression: scripts/check_weierstrass_ramified_isogeny.py executed exact SymPy: 6 symbolic identities, 1296 points across 17 good split primes, checking actual chord group law, kernel, square and dual. Local git blob SHA 15f9792dc9485049854ea55a3e31a5c6702c6eaf. Tests do not certify Lean or the characteristic-zero algebraic closure. Proof leads dev, dev leads local run.

## W2 continuation — reverse all affine fibres, including signed exceptional lifts

Source-written on original owner in 7b9e8bf5b8ccc5a8edb8f3bd95c3cab100724ba2:
ramified_same_fibre_iff, ramified_kernel_some_iff, inverse_y_square_numerator,
inverse_y_recovers_curve, inverse_denominator_ne_zero, exceptional_inverse_factor,
exceptional_inverse_points, inverse_cubic_discriminant, exceptional_parameter.
These are proof scripts pending local Lean kernel acceptance. The actual group
point-to-coordinate forward weld is still required; no new curve surrogate.

Classical characteristic-zero derivation, with t=lambda^2 X:
f(x)=x^3-t*x^2+4, discriminant=16*t^3-432=-432*Y^2.
For Y != 0 every root is nonzero (constant term 4), and x^3-8 != 0:
the identity (lambda^3*x^3*Y)^2=(x^3+1)*(x^3-8)^2 excludes it.
Then y=lambda^3*x^3*Y/(x^3-8) satisfies the source curve and both
forward coordinate formulas. Over an algebraically closed characteristic-zero
field there are three distinct roots, each yielding exactly one point.
For Y=0, v=t/3 has v^3=1. Factor f=(x-2v)^2*(x+v).
The three distinct points are (-v,0),(2v,3),(2v,-3).
They all map to (X,0) by substitution, and exhaust the inverse:
the repeated x-coordinate is a genuine two-element signed fibre, not a
duplicated point. At infinity the inverse is O,(0,1),(0,-1).
Thus on geometric points every fibre has exactly three members. Over
the arithmetic field this does not imply surjectivity. The local regression
uses the actual chord addition law, not just the inverse expression.

W3 reverse-solve: over an algebraic closure of the original fraction field,
construct the same W and rotation using the existing generic owner,
prove point-level equality to the rational formula, and instantiate the
above split-root theorem. For the resulting surjective group endomorphism L,
each Q in ker L^n has a lift P with LP=Q, hence L^(n+1)P=0.
Kernel of this restricted map is ker L; fibres are its cosets by
ramified_same_fibre_iff. Induction gives cardinal 3^n and the exact sequence
0 -> ker L -> ker L^(n+1) -> ker L^n -> 0. Degree three and separability
as algebraic morphisms remain a separate proof layer; group-level
surjectivity/cardinality do not construct a scheme morphism.

W4/W5: use uniformization or a compatible geometric torsion generator
with L P_(n+1)=P_n and P_1 != O. A generator's annihilator is precisely
(lambda^n): if a=lambda^k u with k<n and u coprime to lambda, Bezout modulo
lambda^n makes u invertible on ker L^n, while L^k P_n != O.
Thus a -> [a]P_n is injective modulo lambda^n and bijective by the
cardinality. Transport signed-digit carry via the existing Agda #1570
codec; projection corresponds to L, inclusion to multiplication by lambda.
A coherent generator is a choice, not a canonical identification.
W6 actual Weil pairing normalization remains; do not infer pairing
from carrier counts. W7 exceptional fibre explicitly demonstrates sign
loss for x-only observation and recovery by y sign. No unrelated programme.

Local execution (timeout 90): scripts/check_weierstrass_inverse_fibres.py
PASS 4 symbolic identities, 17 split primes, 1296 target points, 51
exceptional affine targets, 432 inhabited rational fibres. The local
script git blob ce6dc68723585b3901791877a2b0a38757183e46; committed script
146e5d5a8b274edcdfa9acd6b044eba392db50d0. No Lean/lake available locally;
no CI requested. Classical identities and external guide retain prior
attribution; DASHI contribution is the owner composition and signed
consumer weld, not a new classical isogeny theorem.


## JMD Vesper Legendre / qualia companion

`Integration/JMDVesperFiniteGeometryExact.lean` source-writes the universal Legendre cross-factor identity, exact six-alternative inverse recognition, normalized-j equality equivalence on the nonsingular chart, circle subtraction and original qualia cleared-denominator curve transport. No geometric isogeny degree or Hasse criterion is manufactured. Companion Agda #1570 commit b3840754da5e1a90786d45c091afcb13f838a872 independently enumerates the source data, 14 graph projections and 1024 point-addition pairs. Both polynomial identities independently checked by local SymPy. Lean kernel pending, no CI. Original source JMD Vesper revision 820c230bc729a892d69abdd79eb7018f41dba361; standard Legendre/Vélu separately attributed. See the companion Vesper-specific roadmap for remaining gates.
