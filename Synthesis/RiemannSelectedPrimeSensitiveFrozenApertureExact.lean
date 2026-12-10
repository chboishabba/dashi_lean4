import Synthesis.RiemannSelectedPrimeSensitiveTwoScale
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Synthesis.RiemannCompactCosineFourierMassInversion
import Synthesis.RiemannProjectiveQuarticFourWindowSignedPoleFourierMass

/-!
# RH P0: the original two-prime Weil source on a frozen-online aperture carrier

The selected four-window source is short of log 2 and therefore prime-blind.
The already source-checked TwoScale file proves the literal prime-2/prime-3
weights and the full four-channel balance, but its shifted profile changes
the on-line projective column (quadratic in amplitudes).

This module isolates the exact *conditional* carrier needed by the
eight-invariant projection: a replacement even smooth physical detector
for each endpoint, with the SAME two on-line responses, SAME signed even
moments through 8, and SAME original pole response. Unlike TwoScale, its
projective prime term is linear in its independently controlled *point*
values at log 2 and log 3.

This file does NOT prove that the carrier is inhabited by a smooth projected
aperture. That finite-codimension construction, quantitative absolute
derivative bounds and the independent RH strict estimate are separate P0
obligations. No RH/GRH assertion is made.
-/

noncomputable section

namespace Synthesis

open MeasureTheory
open scoped Real

/-- The exact contribution of each genuine prime in the even cone.
The factor FOUR is essential: the single sample has factor 2 and the
two ±s sampling radii provide another factor 2. -/
theorem primeAperture_literalPrimeSummand_zero_of_four_le
    {g : ℝ → ℝ}
    (heven : ∀ u, g (-u) = g u)
    (hfar : ∀ n : ℕ, 4 ≤ n → g (Real.log n) = 0)
    (t s : ℝ) (n : ℕ) (hn : 4 ≤ n) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (Zeta23Bridge.LiteralWeilParityBalance.sampleTest
          g t s (Real.log n)
        + Zeta23Bridge.LiteralWeilParityBalance.sampleTest
          g t s (-Real.log n)) = 0 := by
  have hp := hfar n hn
  have hm : g (-Real.log n) = 0 := by
    rw [heven (Real.log n)]
    exact hp
  simp [Zeta23Bridge.LiteralWeilParityBalance.sampleTest, hp, hm]

theorem primeAperture_primeTerm_eq_two_summands
    {g : ℝ → ℝ}
    (heven : ∀ u, g (-u) = g u)
    (hfar : ∀ n : ℕ, 4 ≤ n → g (Real.log n) = 0)
    (t s : ℝ) :
    Zeta23Bridge.LiteralWeilParityBalance.primeTerm
      (Zeta23Bridge.LiteralWeilParityBalance.sampleTest g t s) =
    ∑ n ∈ ({2,3} : Finset ℕ),
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (Zeta23Bridge.LiteralWeilParityBalance.sampleTest
            g t s (Real.log n)
          + Zeta23Bridge.LiteralWeilParityBalance.sampleTest
            g t s (-Real.log n)) := by
  unfold Zeta23Bridge.LiteralWeilParityBalance.primeTerm
  apply tsum_eq_sum
  intro n hn
  have hne2 : n ≠ 2 := by
    intro h
    exact hn (by simp [h])
  have hne3 : n ≠ 3 := by
    intro h
    exact hn (by simp [h])
  by_cases h4 : 4 ≤ n
  · exact primeAperture_literalPrimeSummand_zero_of_four_le
      heven hfar t s n h4
  · have hn4 : n < 4 := Nat.lt_of_not_ge h4
    interval_cases n <;>
      simp [hne2, hne3, ArithmeticFunction.vonMangoldt]

/-- Exact Zeta23 prime term for an arbitrary original-compatible even
two-port aperture; it is not a hand-written replacement arithmetic sum. -/
theorem primeAperture_primeTerm_eq_two_real_terms
    {g : ℝ → ℝ}
    (heven : ∀ u, g (-u) = g u)
    (hfar : ∀ n : ℕ, 4 ≤ n → g (Real.log n) = 0)
    (t s : ℝ) :
    Zeta23Bridge.LiteralWeilParityBalance.primeTerm
      (Zeta23Bridge.LiteralWeilParityBalance.sampleTest g t s) =
    (((2 : ℝ) *
      ((ArithmeticFunction.vonMangoldt 2 / Real.sqrt 2 : ℝ)
         * g (Real.log 2) * Real.cos ((s-t)*Real.log 2)
       + (ArithmeticFunction.vonMangoldt 3 / Real.sqrt 3 : ℝ)
         * g (Real.log 3) * Real.cos ((s-t)*Real.log 3))) : ℝ) := by
  rw [primeAperture_primeTerm_eq_two_summands heven hfar t s]
  simp only [Finset.sum_insert (by simp : (2:ℕ) ∉ ({3}:Finset ℕ)),
    Finset.sum_singleton]
  rw [Zeta23Bridge.LiteralWeilPrimeEvenCone.primeSummand_sampleTest
      heven t s 2,
    Zeta23Bridge.LiteralWeilPrimeEvenCone.primeSummand_sampleTest
      heven t s 3]
  push_cast
  ring

/-- EXACT prime-2/prime-3 even channel. In particular the output is not
an arbitrary sign: both original t-phases are retained. -/
theorem primeAperture_primeChannel_eq
    {g : ℝ → ℝ}
    (heven : ∀ u, g (-u) = g u)
    (hfar : ∀ n : ℕ, 4 ≤ n → g (Real.log n) = 0)
    (t s : ℝ) :
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.primeChannel
      g t s =
    4 * (
      (ArithmeticFunction.vonMangoldt 2 / Real.sqrt 2 : ℝ)
        * g (Real.log 2) * Real.cos (s*Real.log 2)
        * Real.cos (t*Real.log 2)
      + (ArithmeticFunction.vonMangoldt 3 / Real.sqrt 3 : ℝ)
        * g (Real.log 3) * Real.cos (s*Real.log 3)
        * Real.cos (t*Real.log 3)) := by
  change
    Zeta23Bridge.LiteralWeilParityBalance.reim
      (Zeta23Bridge.LiteralWeilParityBalance.primeTerm
        (Zeta23Bridge.LiteralWeilParityBalance.sampleTest g t s))
    +
    Zeta23Bridge.LiteralWeilParityBalance.reim
      (Zeta23Bridge.LiteralWeilParityBalance.primeTerm
        (Zeta23Bridge.LiteralWeilParityBalance.sampleTest g t (-s))) = _
  rw [primeAperture_primeTerm_eq_two_real_terms heven hfar t s,
      primeAperture_primeTerm_eq_two_real_terms heven hfar t (-s)]
  simp only [Zeta23Bridge.LiteralWeilParityBalance.reim,
    Complex.ofReal_re, Complex.ofReal_im, add_zero]
  calc
    _ =
      (2 : ℝ) *
        ((ArithmeticFunction.vonMangoldt 2 / Real.sqrt 2 : ℝ)
          * g (Real.log 2) *
          (Real.cos ((s-t)*Real.log 2)
            + Real.cos ((-s-t)*Real.log 2))
         + (ArithmeticFunction.vonMangoldt 3 / Real.sqrt 3 : ℝ)
          * g (Real.log 3) *
          (Real.cos ((s-t)*Real.log 3)
            + Real.cos ((-s-t)*Real.log 3))) := by ring
    _ = _ := by
      rw [threeTap_prime_cosine_pair s t (Real.log 2),
          threeTap_prime_cosine_pair s t (Real.log 3)]
      ring

/-- Literal projective prime source. The two online responses must be
sampled on the SAME detector (not a replacement normalized fixture). -/
theorem primeAperture_primeProjective_eq
    {g : ℝ → ℝ}
    (heven : ∀ u, g (-u) = g u)
    (hfar : ∀ n : ℕ, 4 ≤ n → g (Real.log n) = 0)
    (t r : ℝ) :
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.primeProjectiveDefect
      g t r =
    4 * (
      (ArithmeticFunction.vonMangoldt 2 / Real.sqrt 2 : ℝ)
        * g (Real.log 2) * Real.cos (t*Real.log 2)
        * twoScalePrimeShape g r (Real.log 2)
      + (ArithmeticFunction.vonMangoldt 3 / Real.sqrt 3 : ℝ)
        * g (Real.log 3) * Real.cos (t*Real.log 3)
        * twoScalePrimeShape g r (Real.log 3)) := by
  unfold Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.primeProjectiveDefect
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.channelProjectiveDefect
    twoScalePrimeShape
  rw [primeAperture_primeChannel_eq heven hfar t (2*r),
      primeAperture_primeChannel_eq heven hfar t r]
  ring

/-- The original four-window *atomic* Fourier-response determinant.
This is used only as a source-local small-R nondegeneracy seed; the
small-R transfer for the smooth selected witness is a separate theorem. -/
def quarticFourPrimeApertureAtomicResponseDet
    (muHalf muTwo : ℝ) : ℝ :=
  ((1/2 : ℝ) - muHalf) * ((5/6 : ℝ) + muTwo)
    - ((1 : ℝ) + muHalf) * ((1/2 : ℝ) - muTwo)

theorem quarticFourPrimeApertureAtomicResponseDet_eq
    (muHalf muTwo : ℝ) :
    quarticFourPrimeApertureAtomicResponseDet muHalf muTwo
      = -(1/12 : ℝ) - (4/3 : ℝ)*muHalf + (3/2 : ℝ)*muTwo := by
  unfold quarticFourPrimeApertureAtomicResponseDet
  ring

/-- Exact source corridor: the two atomic endpoint on-line vectors are
nonproportional throughout the FULL original mu corridors. -/
theorem quarticFourPrimeApertureAtomicResponseDet_neg
    {muHalf muTwo : ℝ}
    (hHalf :
      |muHalf - quarticFourAtomicMu (1/2)| <=
        quarticFourAtomicMuRadius)
    (hTwo :
      |muTwo - quarticFourAtomicMu (2/3)| <=
        quarticFourAtomicMuRadius) :
    quarticFourPrimeApertureAtomicResponseDet muHalf muTwo < 0 := by
  have hmuHalf : quarticFourAtomicMu (1/2) = -(1/78 : ℝ) := by
    norm_num [quarticFourAtomicMu]
  have hmuTwo : quarticFourAtomicMu (2/3) = (1/162 : ℝ) := by
    norm_num [quarticFourAtomicMu]
  rw [hmuHalf] at hHalf
  rw [hmuTwo] at hTwo
  unfold quarticFourAtomicMuRadius at hHalf hTwo
  obtain ⟨hHL, hHU⟩ := abs_le.mp hHalf
  obtain ⟨hTL, hTU⟩ := abs_le.mp hTwo
  rw [quarticFourPrimeApertureAtomicResponseDet_eq]
  linarith

/-- The actual physical projective moment, not a stand-in atomic moment. -/
def primeAperturePhysicalMoment
    (g : ℝ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  ∫ u : ℝ,
    (4*g u *
      (Zeta23Bridge.LiteralWeilParityBalance.evenResp g 0 r
         * Real.cos (2*r*u)
       - Zeta23Bridge.LiteralWeilParityBalance.evenResp g 0 (2*r)
         * Real.cos (r*u))) * u^k

/-!
## E0 explicit source-construction route — the even monic order-52 annihilator

The external exact SymPy regression
  check_rh_p0_exact_differential_annihilator_20261123.py
constructs a source-native, NON-rank-based smooth solution to every E0 moment
and pole integral condition, for each fixed original W and height t.

Write D=d/du and r=t/16. Take the even monic constant-coefficient operator

  (D²+r²)^9 (D²+4r²)^9
  * Π_{c=1,2} Π_{sign=±1}
      [((D-1/2)²+(t+sign*c*r)²)
       ((D+1/2)²+(t+sign*c*r)²)].

The two first factors annihilate u^k*cos(r*u) and
u^k*cos(2*r*u) for k≤8; the remaining factors annihilate
cosh(u/2)*cos(t*u)*cos(c*r*u), c=1,2. It is even in D,
so its formal adjoint is itself. Applying it to an even C-infinity bump
compactly supported near ±log2 or ±log3 gives an EVEN C-infinity compact
h. Integration by parts forces the exact eight original integral
constraints to ZERO. Choosing the starting bump's 0..51 jets to be zero
and its 52nd derivative to be one at the designated prime yields
h(log p)=1 because the operator is MONIC; disjoint supports give zero
at the other prime and all n≥4.

This construction is a mathematical E0 existence proof and exact SymPy
regression, NOT a Lean proof body in this file. To instantiate the carrier,
weld the high-order derivative operator, compact support, formal adjoint
and prescribed-jet bump into Mathlib. The high derivative order makes
quantitative E2 norms (including sixth/eighth absolute shells) a MAJOR
independent obligation; it cannot be called a ready-to-use RH test.
-/

/-- Scalar symbol of the real even fourth-order annihilator for
exp(±u/2)*cos(omega*u). This expression is even in D. -/
def primeAperturePoleModeSymbol (omega D : ℝ) : ℝ :=
  (D^2 + omega^2 + (1/4 : ℝ))^2 - D^2

theorem primeAperturePoleModeSymbol_eq_shifted
    (omega D : ℝ) :
    primeAperturePoleModeSymbol omega D
      = ((D-(1/2 : ℝ))^2+omega^2)
          * ((D+(1/2 : ℝ))^2+omega^2) := by
  unfold primeAperturePoleModeSymbol
  ring

/-- The complete source annihilator symbol is monic of formal order 52:
two quadratic factors to power nine, then four fourth-order pole factors. -/
def primeApertureAnnihilatorSymbol (t r D : ℝ) : ℝ :=
  (D^2+r^2)^9 * (D^2+(2*r)^2)^9
    * primeAperturePoleModeSymbol (t-r) D
    * primeAperturePoleModeSymbol (t+r) D
    * primeAperturePoleModeSymbol (t-2*r) D
    * primeAperturePoleModeSymbol (t+2*r) D

/-- Source-level algebraic parity. The analytic differential-operator lift,
compact support, 52-fold integration-by-parts and port-jet realization remain
mathematical proofs only, NOT kernel-checked in this file. -/
theorem primeApertureAnnihilatorSymbol_even
    (t r D : ℝ) :
    primeApertureAnnihilatorSymbol t r (-D)
      = primeApertureAnnihilatorSymbol t r D := by
  simp [primeApertureAnnihilatorSymbol, primeAperturePoleModeSymbol]

/-!
## E2 normalized-annihilator correction, avoiding 52nd-jet derivative blowup

The monic order-52 annihilator is exact but a poor conditioning
normalization. Define Q_t(D)=A_t(D)/A_t(0), r=t/16. For t>0,
A_t(0)>0. Q_t is EVEN, its constant coefficient is 1, and it
annihilates the SAME eight integral source weights.

An external exact-rational source regression proves the coefficientwise
majorant for every t>=200:

    Q_t(D)=sum_(j=0)^26 q_j(t) D^(2j),
    q_0(t)=1,
    0<=q_j(t)<=binom(26,j)(256/t²)^j.

Choose an even compact smooth FLAT-TOP function b_p, equal one in a
neighborhood of ±log p and zero at the other prime logs. Then
Q_t(D)b_p(log p)=1 for EVERY t>0, since b_p's positive derivatives
vanish at that evaluation. Exact integral constraints still vanish by
the same even formal-adjoint and weight-annihilation argument.

For each fixed smooth b_p and derivative k, the finite source bound

    ||(Q_t(D)b_p)^(k)||1 <=
      sum_j binom(26,j)(256/t²)^j ||b_p^(k+2j)||1

converges to ||b_p^(k)||1 as t->infty. This is a mathematical E2
Sobolev INCREMENT estimate, NOT a theorem formalized below, and it
does not certify the full original far/zero/Gamma/post-sixth budget.
-/

/-- Non-monic, height-normalized source operator *symbol*. The analytic
52nd-order differential operator itself remains an E0 Mathlib weld. -/
def primeApertureNormalizedAnnihilatorSymbol (t D : ℝ) : ℝ :=
  primeApertureAnnihilatorSymbol t (t/16) D /
    primeApertureAnnihilatorSymbol t (t/16) 0

theorem primeApertureAnnihilatorSymbol_at_zero_pos
    {t : ℝ} (ht : 0 < t) :
    0 < primeApertureAnnihilatorSymbol t (t/16) 0 := by
  unfold primeApertureAnnihilatorSymbol primeAperturePoleModeSymbol
  positivity

theorem primeApertureNormalizedAnnihilatorSymbol_at_zero
    {t : ℝ} (ht : 0 < t) :
    primeApertureNormalizedAnnihilatorSymbol t 0 = 1 := by
  unfold primeApertureNormalizedAnnihilatorSymbol
  exact div_self (primeApertureAnnihilatorSymbol_at_zero_pos ht).ne'

theorem primeApertureNormalizedAnnihilatorSymbol_even
    (t D : ℝ) :
    primeApertureNormalizedAnnihilatorSymbol t (-D)
      = primeApertureNormalizedAnnihilatorSymbol t D := by
  unfold primeApertureNormalizedAnnihilatorSymbol
  rw [primeApertureAnnihilatorSymbol_even]

/-!
## P0 geometric normalization and existing punctured-27 source correspondence

The old general \`256/t²\` estimate is exactly \`1/r²\`, r=t/16.
There are 26 effective *bounding quadratic slots* grouped:

  9 on-line (frequency r, weight 1),
  8 central (four pole quartics, each majorized by two quadratic
     slots with respective weights 1/196,1/225,1/289,1/324),
  9 on-line (frequency 2r, weight 1/4).

This matches the ORIGINAL \`27=1+(9+8+9)\` punctured balanced-trit
INDEX CHART of DASHI, not an Albert product / F4 action.

With z=(D/r)² and delta=1/(4r²), each pole quartic at k*r,
k in {14,15,17,18}, becomes

  1+2(k²-delta)/(k²+delta)²*z + 1/(k²+delta)²*z²

and is coefficientwise <= (1+z/k²)². Hence
Q_t(D) coefficientwise <= geometric shell envelope below.
The upper envelope is SHARP coefficientwise as t->infinity.
Exact rational polynomial verification lives in DASHI's
\`check_rh_p0_punctured27_geometric_majorant_20261123.py\`.
The source inequality has NOT been kernel-proved in this Lean file.

The canonical original 26 non-origin points are 13 antipodal pairs,
but on the outer two 9-sheets the weights 1 and 1/4 are DIFFERENT.
Therefore an unoriented 13-axis quotient would discard analytic data.
The 26 bounding factor slots are not canonically the 26 grades
j=1..26 of the degree-26 z-polynomial (although both are 26-sets).
-/

/-- The original radius makes the 256/t² estimate a unit coefficient. -/
theorem primeApertureGeometricInverseRadius
    {t : ℝ} (ht : t ≠ 0) :
    (256 : ℝ) / t^2 = 1 / (t/16)^2 := by
  field_simp [ht]
  ring

/-- Both on-line and four pole frequencies are exact integer multiples of r. -/
theorem primeApertureOriginalPoleFrequencies (t : ℝ) :
    t - 2*(t/16) = 14*(t/16)
    ∧ t - (t/16) = 15*(t/16)
    ∧ t + (t/16) = 17*(t/16)
    ∧ t + 2*(t/16) = 18*(t/16) := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

/-- Exact dimensionless limiting coefficientwise E2 envelope.
THIS is a scalar polynomial definition; no claim of new Lie action. -/
def primeAperturePuncturedShellMajorantSymbol (z : ℝ) : ℝ :=
  (1+z)^9 * (1+z/4)^9 *
    (1+z/196)^2 * (1+z/225)^2 *
    (1+z/289)^2 * (1+z/324)^2

theorem primeAperturePuncturedShellMajorantSymbol_at_zero :
    primeAperturePuncturedShellMajorantSymbol 0 = 1 := by
  norm_num [primeAperturePuncturedShellMajorantSymbol]

/-!
## P0 32768 dyadic flag, 208:26 allocation and ADAPTIVE E2 source budget

Reused original source owner:
  DASHI.Analysis.RHQuartic163840DyadicTailHXIntertwinerExact.
It provides a genuine 32768=8^5=2^15 indexed-plus-continuous
q^-6 tail chart, independent from any arbitrary HEIGHT t>=32768.

Previous E2 \`208=26*8\` was also merely the choice to split the
margin 1/8 (arising from a δ=1/32 support-mass upper bound) into
26 equal derivative term budgets 1/208. Changing the bump width
changes 208; it is not a canonical RH action or the Albert J0 product.

The SHARP actual 26-slot coefficient envelope is the existing
\`primeAperturePuncturedShellMajorantSymbol\` (9+8+9); the true
bound uses its 27 coefficients and a single positive weighted
polynomial H(r), not 26 equal budgets. See DASHI RH PR #1533:
  Docs/proofs/RHP0GeomFlag32768EqualSplit208AdaptivePrimeE2Source20261123.md
  scripts/check_rh_p0_geomflag_208_adaptive_e2_20261123.py

An explicit compact C∞ even flat-top b_p is obtained using the
infinite convolution of centered uniform interval kernels of
halfwidth 1/(256n²), followed by convolution with 1_[-3/128,3/128],
reflected at ±log p. The support halfwidth is 1/32, plateau at
1/64, mass 3/32, and
  ||b_p^(m)||1 <= 4*256^(m-1)*((m-1)!)², m>=1.
This supplies FULL 52nd-derivative finite constants mathematically.

Let r=t/16 and E_j be the 26-slot shell majorant coefficients.
  H(r) = 3/32 + Σ_{j=1..26}
    E_j * 4*256^(2j-1)*((2j-1)!)² / r^(2j).
Then ||Q_t(D)b_p||1 <= H(r). Source selected-W M4/mass/support
give the exact physical-strip target floor for EVERY t>=19440:
  m_W > (1/100)/r^6.
For each four original pole-weighted prime port,
  C_i <= K*H(r)/r,
  K=6484375/7134511104 < 1/1000.

The *adaptive* amplitudes
  eps_i = kappa_i/[r^5*(1+H(r))], |kappa_i|<=1
therefore give
  Σ_i |eps_i| C_i <4K/r^6 <64m_W
for EVERY t>=19440. H(r)->3/32, so the high-t prime scale
remains r^-6 with attenuation tending 32/35.
The unattenuated bound eps_i=r^-5 also meets this sufficient gate
for t>=429936. Independent full E2 FarExact/post-sixth and E3
signed strict bound are OPEN, as is smooth-carrier kernel inhabitation.
These are source proof notes and scalar receipts, not Lean kernel theorems.
-/

/-- Exact geometric flag numerology, with the genuine dyadic source
owner in DASHI. Not a zeta action or mandatory t cutoff. -/
theorem primeApertureDyadicEightFifthIs32768 :
    (8 : ℕ)^5 = 32768 := by norm_num

theorem primeApertureDyadicTailDenominator :
    (5 : ℕ) * 32768 = 163840 := by norm_num

/-- E2's former equal-split budget is arithmetic, not an invariant action. -/
theorem primeApertureFormer208EqualsTwentySixTimesEight :
    (26 : ℕ) * 8 = 208 := by norm_num

/-- A LOCAL exact rational checkpoint: the original selected-W
fourth-moment remainder bound already beats 1/100 at r=1215,
so using t=32768 as a necessary lower height was unjustified.
The monotonic t>=19440 lifting is a mathematical/source E2 proof
documented externally, not formalized by this rational checkpoint. -/
theorem primeApertureTargetFloorRationalAt1215 :
    (567 / (1600*24) : ℚ)
        - (28125 / (4 * 1215^2) : ℚ)
            * (1 + (25 / (4 * 1215^2) : ℚ))
      > 1 / 100 := by norm_num

/-!
## P0 E2 4·256 / 4E_j / 26 — genuine scalar geometry and kernel boundary

Source audit: the ORIGINAL DASHI RH dyadic q^-6 tail owner has
q=16 at k=1024 of 32768 cells. Independently, the OLD analytic
flat-top's first box halfwidth 1/256, with TWO symmetric prime centres
and TWO interval jump boundaries each, has second-derivative total
variation upper bound 4·256=1024. Same exact integer, distinct
measure/action sources; the equality is not a zeta/Monster intertwiner.

The new C-infinity source patch uses first 52=2·26 equal box kernels
at halfwidth 7/(52·1024), and an INFINITE residual sequence of box
halfwidths 2^(-n)/1024, n>=1. Its smoothing radius is
  52*(7/(52*1024)) + 1/1024 = 1/128.
This is a CHOSEN dyadic normalization, not an invariant identification.
Its even flat-top b_p has ||b_p||1=3/32 and
  ||b_p^(m)||1 <= 4*lambda^(m-1), 1<=m<=53,
  lambda=(2*26)*(4*256)/7=53248/7.
For m up to 60 needed by k<=8 on the full order52 port, the
remaining derivative bounds consume explicit dyadic tail boxes.

If E(x) is the original punctured-27 oriented 26-factor MAJORANT
symbol, the entire 4E_j 26-term mass bound collapses to
  H_dyadic(r) = 3/32 + (4/lambda)*(E((lambda/r)^2)-1).
Four jump boundaries ≠ the separate four (prime,endpoint) source ports.
Exactly proven in external mathematical ledger / Fraction regression:
 all-four unattenuated amplitudes admitted for r>=5534 (t>=88544),
 l1-single-port budget r>=5130 (t>=82080),
 H_dyadic<=1/4 at r>=9621 (t>=153936).
Actual kernel proof of these inequalities, all-source FarExact and
independent signed E3 are NOT claimed here. Old fixed bump can be
slightly better at very high r; never declare uniform source dominance.
-/

/-- Reuse ORIGINAL integer dyadic crossing scale as a scalar constant,
not a borrowed action. This equals the old 4-jump x 256 bound. -/
theorem primeApertureOldJumpMagnitude_eq_dyadicCrossing :
    (4 : ℝ) * 256 = 1024 := by
  norm_num

/-- CHOSEN geometric E2 reciprocal box width: 52 primary boxes,
7/1024 of the smoothing radius; remaining 1/1024 is infinite C∞
dyadic residual. -/
def primeApertureRebalancedInverseBoxWidth : ℝ :=
  (52 * 1024 : ℝ) / 7

theorem primeApertureRebalancedInverseBoxWidth_eq :
    primeApertureRebalancedInverseBoxWidth
      = ((2 * 26 : ℝ) * (4 * 256)) / 7 := by
  norm_num [primeApertureRebalancedInverseBoxWidth]

theorem primeApertureRebalancedInverseBoxWidth_pos :
    0 < primeApertureRebalancedInverseBoxWidth := by
  norm_num [primeApertureRebalancedInverseBoxWidth]

/-- Exact chosen E2 smoothing radius, not a new RH/Gamma identity. -/
theorem primeApertureRebalancedBoxRadius :
    (52 : ℝ) * (7 / (52*1024)) +
      (1 / 1024) = 1 / 128 := by
  norm_num

/-- The entire 26-grade punctured-shell polynomial is evaluated once,
rather than allocating a separate 1/208 to 26 derivative terms.
Mathematical L1 MAJORANT, not yet proved as an analytic theorem here. -/
def primeApertureRebalancedGeometricBound (r : ℝ) : ℝ :=
  (3 : ℝ) / 32 +
    (4 / primeApertureRebalancedInverseBoxWidth) *
      (primeAperturePuncturedShellMajorantSymbol
          ((primeApertureRebalancedInverseBoxWidth/r)^2) - 1)

/-- This definition records the scalar constant term exactly. -/
theorem primeApertureRebalancedGeometricBound_at_unit_radius :
    primeApertureRebalancedGeometricBound
      primeApertureRebalancedInverseBoxWidth
    =
      (3 : ℝ) / 32 +
        (4 / primeApertureRebalancedInverseBoxWidth) *
          (primeAperturePuncturedShellMajorantSymbol 1 - 1) := by
  unfold primeApertureRebalancedGeometricBound
  rw [div_self (primeApertureRebalancedInverseBoxWidth_pos).ne']
  norm_num

/-- P0 E0 carrier: exactly which source facts the finite-codimension
projection must produce. Inhabitation is NOT claimed here. -/
structure QuarticFourFrozenPrimeAperture (t : ℝ) where
  W : QuarticFourSignedPolePair t
  half : ℝ → ℝ
  two : ℝ → ℝ
  halfSmooth : ContDiff ℝ 2 half
  twoSmooth : ContDiff ℝ 2 two
  halfCompact : HasCompactSupport half
  twoCompact : HasCompactSupport two
  halfEven : ∀ u, half (-u) = half u
  twoEven : ∀ u, two (-u) = two u
  halfPrimeTail : ∀ n : ℕ, 4 ≤ n → half (Real.log n) = 0
  twoPrimeTail : ∀ n : ℕ, 4 ≤ n → two (Real.log n) = 0
  halfResp1 :
    Zeta23Bridge.LiteralWeilParityBalance.evenResp half 0 (t/16) =
    Zeta23Bridge.LiteralWeilParityBalance.evenResp
      (quarticFourPhysicalDetector W.R (1/2) W.muHalf t) 0 (t/16)
  halfResp2 :
    Zeta23Bridge.LiteralWeilParityBalance.evenResp half 0 (2*(t/16)) =
    Zeta23Bridge.LiteralWeilParityBalance.evenResp
      (quarticFourPhysicalDetector W.R (1/2) W.muHalf t) 0 (2*(t/16))
  twoResp1 :
    Zeta23Bridge.LiteralWeilParityBalance.evenResp two 0 (t/16) =
    Zeta23Bridge.LiteralWeilParityBalance.evenResp
      (quarticFourPhysicalDetector W.R (2/3) W.muTwo t) 0 (t/16)
  twoResp2 :
    Zeta23Bridge.LiteralWeilParityBalance.evenResp two 0 (2*(t/16)) =
    Zeta23Bridge.LiteralWeilParityBalance.evenResp
      (quarticFourPhysicalDetector W.R (2/3) W.muTwo t) 0 (2*(t/16))
  halfMoments :
    ∀ k : ℕ, (k=2 ∨ k=4 ∨ k=6 ∨ k=8) →
      primeAperturePhysicalMoment half (t/16) k =
      primeAperturePhysicalMoment
        (quarticFourPhysicalDetector W.R (1/2) W.muHalf t) (t/16) k
  twoMoments :
    ∀ k : ℕ, (k=2 ∨ k=4 ∨ k=6 ∨ k=8) →
      primeAperturePhysicalMoment two (t/16) k =
      primeAperturePhysicalMoment
        (quarticFourPhysicalDetector W.R (2/3) W.muTwo t) (t/16) k
  halfPole :
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.poleProjectiveDefect
      half t (t/16) =
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.poleProjectiveDefect
      (quarticFourPhysicalDetector W.R (1/2) W.muHalf t) t (t/16)
  twoPole :
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.poleProjectiveDefect
      two t (t/16) =
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.poleProjectiveDefect
      (quarticFourPhysicalDetector W.R (2/3) W.muTwo t) t (t/16)

/-- Exact source fourth/sixth/eighth (and second) moment preservation
on the new same-W signed pair. It is a theorem, not a Taylor estimate. -/
def QuarticFourFrozenPrimeAperture.signedMoment
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t)
    (k : ℕ) : ℝ :=
  A.W.poleTwo * primeAperturePhysicalMoment A.half (t/16) k
    - A.W.poleHalf * primeAperturePhysicalMoment A.two (t/16) k

theorem QuarticFourFrozenPrimeAperture.signedMoment_eq_original
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t)
    (k : ℕ) (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    A.signedMoment k =
      A.W.poleTwo *
        primeAperturePhysicalMoment
          (quarticFourPhysicalDetector A.W.R (1/2) A.W.muHalf t)
          (t/16) k
      - A.W.poleHalf *
        primeAperturePhysicalMoment
          (quarticFourPhysicalDetector A.W.R (2/3) A.W.muTwo t)
          (t/16) k := by
  unfold QuarticFourFrozenPrimeAperture.signedMoment
  rw [A.halfMoments k hk, A.twoMoments k hk]

/-- Reuse the original signed-pole coefficients. The source of EVERY channel
below is the SAME pair of extended detectors. -/
def QuarticFourFrozenPrimeAperture.channel
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t)
    (C : (ℝ → ℝ) → ℝ → ℝ → ℝ) : ℝ :=
  A.W.poleTwo * C A.half t (t/16)
    - A.W.poleHalf * C A.two t (t/16)

/-- Frozen original pole weights still cancel *exactly*, without assuming
the extended detectors satisfy the old short-support theorem. -/
theorem QuarticFourFrozenPrimeAperture.poleChannel_zero
    {t : ℝ} (ht : 0 < t)
    (A : QuarticFourFrozenPrimeAperture t) :
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.poleProjectiveDefect
      = 0 := by
  unfold QuarticFourFrozenPrimeAperture.channel
  rw [A.halfPole, A.twoPole]
  convert A.W.literalPole_cancel ht using 1 <;> ring

/-- The source-exact signed two-prime term, with no eps² projective error
because both original on-line Fourier responses are frozen. -/
theorem QuarticFourFrozenPrimeAperture.signedPrime_eq_frozen
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) :
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.primeProjectiveDefect
    =
    4 * (
      (ArithmeticFunction.vonMangoldt 2 / Real.sqrt 2 : ℝ)
        * Real.cos (t*Real.log 2)
        * (A.W.poleTwo * A.half (Real.log 2)
             * twoScalePrimeShape
                 (quarticFourPhysicalDetector A.W.R (1/2) A.W.muHalf t)
                 (t/16) (Real.log 2)
           - A.W.poleHalf * A.two (Real.log 2)
             * twoScalePrimeShape
                 (quarticFourPhysicalDetector A.W.R (2/3) A.W.muTwo t)
                 (t/16) (Real.log 2))
      + (ArithmeticFunction.vonMangoldt 3 / Real.sqrt 3 : ℝ)
        * Real.cos (t*Real.log 3)
        * (A.W.poleTwo * A.half (Real.log 3)
             * twoScalePrimeShape
                 (quarticFourPhysicalDetector A.W.R (1/2) A.W.muHalf t)
                 (t/16) (Real.log 3)
           - A.W.poleHalf * A.two (Real.log 3)
             * twoScalePrimeShape
                 (quarticFourPhysicalDetector A.W.R (2/3) A.W.muTwo t)
                 (t/16) (Real.log 3))) := by
  unfold QuarticFourFrozenPrimeAperture.channel
  rw [primeAperture_primeProjective_eq A.halfEven A.halfPrimeTail t (t/16),
      primeAperture_primeProjective_eq A.twoEven A.twoPrimeTail t (t/16)]
  unfold twoScalePrimeShape
  rw [A.halfResp1, A.halfResp2, A.twoResp1, A.twoResp2]
  ring

/-- The full ORIGINAL Zeta23 four-channel explicit formula transports to
the extended pair, while the prime term is now explicitly present. This
is only a completed SOURCE IDENTITY, not the missing independent strict
upper estimate. -/
theorem QuarticFourFrozenPrimeAperture.completedCluster_eq_fourChannels
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) :
    A.channel
      Zeta23Bridge.LiteralWeilTwoRadiusHeightDetector.clusterHeightDefect
      =
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.offOrdProjectiveDefect
      +
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.primeProjectiveDefect
      +
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.gammaProjectiveDefect
      +
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.poleProjectiveDefect := by
  have hhalf :=
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.clusterHeightDefect_eq_fourProjectiveChannels
      A.halfSmooth A.halfCompact A.halfEven t (t/16)
  have htwo :=
    Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.clusterHeightDefect_eq_fourProjectiveChannels
      A.twoSmooth A.twoCompact A.twoEven t (t/16)
  unfold QuarticFourFrozenPrimeAperture.channel
  rw [hhalf, htwo]
  ring

theorem QuarticFourFrozenPrimeAperture.completedCluster_eq_off_prime_gamma
    {t : ℝ} (ht : 0 < t) (A : QuarticFourFrozenPrimeAperture t) :
    A.channel
      Zeta23Bridge.LiteralWeilTwoRadiusHeightDetector.clusterHeightDefect
      =
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.offOrdProjectiveDefect
      +
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.primeProjectiveDefect
      +
    A.channel
      Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition.gammaProjectiveDefect := by
  have hs := A.completedCluster_eq_fourChannels
  have hp := A.poleChannel_zero ht
  linarith



/-!
## Positive discrete-to-wave construction of the original frozen ports

Use the original C3 character cancellation and geometric Fourier product
law, not the order-52 differential annihilator. Translation is on the
real logarithmic source, with no cyclic wrap. The 17 positive factors
preserve the original port plateau and contract each derivative L1 norm.
See DASHI's GeometricFourierProductWeldExact and the RH roadmap for the
full moment-jet and source-budget derivation. Source-written.
-/

def frozenTritNorm (h b : ℝ) : ℝ :=
  Real.exp (b*h)+1+Real.exp (-b*h)

theorem frozenTritNorm_pos (h b : ℝ) : 0<frozenTritNorm h b := by
  unfold frozenTritNorm
  positivity

-- Shift convention: the atom at s=-h has weight exp(b*h).
def frozenTritAverage (h b : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.exp (b*h)*g (u+h)+g u+Real.exp (-b*h)*g (u-h))/
    frozenTritNorm h b

def frozenTritDual (h b : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (b*h):ℂ)*f (u-h)+f u+
    (Real.exp (-b*h):ℂ)*f (u+h))/(frozenTritNorm h b:ℂ)

theorem frozenTritAverage_constant (h b c : ℝ) :
    frozenTritAverage h b (fun _ => c)=fun _ => c := by
  funext u
  unfold frozenTritAverage frozenTritNorm
  field_simp [show Real.exp (b*h)+1+Real.exp (-b*h)≠0 by positivity]
  ring

theorem frozenTritAverage_plateau (h b u c : ℝ) (g : ℝ → ℝ)
    (hm : g (u-h)=c) (h0 : g u=c) (hp : g (u+h)=c) :
    frozenTritAverage h b g u=c := by
  unfold frozenTritAverage
  rw [hm,h0,hp]
  have H := congrFun (frozenTritAverage_constant h b c) u
  exact H

theorem frozenTritAverage_nonneg (h b : ℝ) {g : ℝ → ℝ}
    (hg : ∀ u,0≤g u) (u : ℝ) : 0≤frozenTritAverage h b g u := by
  unfold frozenTritAverage
  exact div_nonneg (by positivity) (frozenTritNorm_pos h b).le

theorem frozenTritAverage_contDiff (h b : ℝ) {g : ℝ → ℝ} {n : ℕ∞}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (frozenTritAverage h b g) := by
  unfold frozenTritAverage
  exact (((hg.comp (contDiff_id.add contDiff_const)).const_mul _
    ).add hg |>.add ((hg.comp (contDiff_id.sub contDiff_const)).const_mul _)).div_const _

theorem frozenTritAverage_compact (h b : ℝ) {g : ℝ → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (frozenTritAverage h b g) := by
  have hp : HasCompactSupport (fun u => g (u+h)) :=
    hg.comp_homeomorph (Homeomorph.addRight h)
  have hm : HasCompactSupport (fun u => g (u-h)) := by
    simpa [sub_eq_add_neg] using hg.comp_homeomorph (Homeomorph.addRight (-h))
  unfold frozenTritAverage
  exact ((hp.const_mul _).add hg |>.add (hm.const_mul _)).div_right _

-- Translation commutes with differentiation; no 52nd derivative is
-- required for the frozen constraints themselves.
theorem frozenTritAverage_hasDerivAt (h b u : ℝ)
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) :
    HasDerivAt (frozenTritAverage h b g) (frozenTritAverage h b g' u) u := by
  have hp := (hg (u+h)).comp u ((hasDerivAt_id u).add_const h)
  have hm := (hg (u-h)).comp u ((hasDerivAt_id u).sub_const h)
  unfold frozenTritAverage
  convert (((hp.const_mul (Real.exp (b*h))).add (hg u)).add
    (hm.const_mul (Real.exp (-b*h)))).div_const (frozenTritNorm h b) using 1 <;>
      simp [Function.comp_def]

theorem frozenTritAverage_L1 (h b : ℝ) {g : ℝ → ℝ}
    (hg : Integrable g) :
    (∫ u, |frozenTritAverage h b g u|)≤∫ u,|g u| := by
  have hp : Integrable (fun u => |g (u+h)|) := hg.abs.comp_add_right h
  have hm : Integrable (fun u => |g (u-h)|) := by
    simpa [sub_eq_add_neg] using hg.abs.comp_add_right (-h)
  have H : Integrable (frozenTritAverage h b (fun u => |g u|)) := by
    unfold frozenTritAverage
    exact (((hp.const_mul _).add hg.abs).add (hm.const_mul _)).div_const _
  have hi : Integrable (frozenTritAverage h b g) := by
    unfold frozenTritAverage
    have hgp := hg.comp_add_right h
    have hgm : Integrable (fun u => g (u-h)) := by
      simpa [sub_eq_add_neg] using hg.comp_add_right (-h)
    exact (((hgp.const_mul _).add hg).add (hgm.const_mul _)).div_const _
  calc
    _ ≤ ∫ u, frozenTritAverage h b (fun u => |g u|) u := by
      apply integral_mono hi.abs H
      intro u
      unfold frozenTritAverage
      rw [abs_div,abs_of_pos (frozenTritNorm_pos h b)]
      apply div_le_div_of_nonneg_right _ (frozenTritNorm_pos h b).le
      have h1 := abs_add (Real.exp (b*h)*g (u+h)+g u)
        (Real.exp (-b*h)*g (u-h))
      have h2 := abs_add (Real.exp (b*h)*g (u+h)) (g u)
      rw [abs_mul,abs_of_pos (Real.exp_pos _)] at h1
      rw [abs_mul,abs_of_pos (Real.exp_pos _)] at h2
      linarith
    _ = _ := by
      unfold frozenTritAverage
      rw [integral_div,integral_add ((hp.const_mul _).add hg.abs) (hm.const_mul _),
        integral_add (hp.const_mul _) hg.abs,integral_const_mul,integral_const_mul]
      rw [integral_add_right_eq_self (fun x => |g x|) h]
      have he : (∫ x,|g (x-h)|)=∫ x,|g x| := by
        simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun x => |g x|) (-h)
      rw [he]
      unfold frozenTritNorm
      field_simp [show Real.exp (b*h)+1+Real.exp (-b*h)≠0 by positivity]
      ring

-- The actual Lebesgue pairing. The three integrable terms are exactly
-- the compact source times translated weights, not a replacement
-- linear functional. Explicit hypotheses keep the integral well typed.
theorem frozenTrit_pairing (h b : ℝ) (g : ℝ → ℝ) (W : ℝ → ℂ)
    (hp : Integrable (fun u => (g (u+h):ℂ)*W u))
    (h0 : Integrable (fun u => (g u:ℂ)*W u))
    (hm : Integrable (fun u => (g (u-h):ℂ)*W u))
    (dp : Integrable (fun u => (g u:ℂ)*W (u-h)))
    (dm : Integrable (fun u => (g u:ℂ)*W (u+h))) :
    (∫ u, (frozenTritAverage h b g u:ℂ)*W u)=
      ∫ u, (g u:ℂ)*frozenTritDual h b W u := by
  let a : ℂ := (Real.exp (b*h):ℂ)
  let c : ℂ := (Real.exp (-b*h):ℂ)
  let Z : ℂ := (frozenTritNorm h b:ℂ)
  have hplus : (∫ u, (g (u+h):ℂ)*W u)=∫ u,(g u:ℂ)*W (u-h) := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (fun u => (g u:ℂ)*W (u-h)) h
  have hminus : (∫ u, (g (u-h):ℂ)*W u)=∫ u,(g u:ℂ)*W (u+h) := by
    simpa only [sub_eq_add_neg,add_assoc,neg_add_cancel,add_zero] using
      integral_add_right_eq_self (fun u => (g u:ℂ)*W (u+h)) (-h)
  have e1 : (fun u => (frozenTritAverage h b g u:ℂ)*W u)=
      fun u => (a*((g (u+h):ℂ)*W u)+(g u:ℂ)*W u+
        c*((g (u-h):ℂ)*W u))/Z := by
    funext u
    simp only [frozenTritAverage,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul]
    dsimp [a,c,Z]
    ring
  have e2 : (fun u => (g u:ℂ)*frozenTritDual h b W u)=
      fun u => (a*((g u:ℂ)*W (u-h))+(g u:ℂ)*W u+
        c*((g u:ℂ)*W (u+h)))/Z := by
    funext u
    unfold frozenTritDual
    dsimp [a,c,Z]
    ring
  rw [e1,e2,integral_div,integral_div,
    integral_add ((hp.const_mul a).add h0) (hm.const_mul c),
    integral_add ((dp.const_mul a).add h0) (dm.const_mul c),
    integral_add (hp.const_mul a) h0,integral_add (dp.const_mul a) h0]
  simp only [integral_const_mul,hplus,hminus]

def frozenTritMultiplier (h b : ℝ) (z : ℂ) : ℂ :=
  ((Real.exp (b*h):ℂ)*Complex.exp (-z*(h:ℂ))+1+
    (Real.exp (-b*h):ℂ)*Complex.exp (z*(h:ℂ)))/(frozenTritNorm h b:ℂ)

theorem frozenTrit_dual_exponential (h b : ℝ) (z : ℂ) (u : ℝ) :
    frozenTritDual h b (fun x => Complex.exp (z*(x:ℂ))) u =
      frozenTritMultiplier h b z*Complex.exp (z*(u:ℂ)) := by
  unfold frozenTritDual frozenTritMultiplier
  push_cast
  rw [show z*((u:ℂ)-(h:ℂ))=z*(u:ℂ)+(-z*(h:ℂ)) by ring,
    show z*((u:ℂ)+(h:ℂ))=z*(u:ℂ)+z*(h:ℂ) by ring,
    Complex.exp_add,Complex.exp_add]
  ring

-- The exact cubic phase root. This works for the imaginary frequency
-- and also a real tilt, since the tilt is cancelled BEFORE projection.
theorem frozenTrit_multiplier_zero (h b : ℝ) (z omega : ℂ)
    (hcyc : omega^2+omega+1=0)
    (hp : (Real.exp (-b*h):ℂ)*Complex.exp (z*(h:ℂ))=omega)
    (hm : (Real.exp (b*h):ℂ)*Complex.exp (-z*(h:ℂ))=omega^2) :
    frozenTritMultiplier h b z=0 := by
  unfold frozenTritMultiplier
  rw [hp,hm,show omega^2+1+omega=0 by linear_combination hcyc,zero_div]

-- Polynomial-weighted wave is lowered one degree by a zero multiplier.
-- This literal binomial coefficient identity is the finite jet used
-- by the nine repeated online stages.
def frozenWaveJet (z : ℂ) (k : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (z*(u:ℂ))*(u:ℂ)^k

def frozenTritJetCoeff (h b : ℝ) (z : ℂ) (k j : ℕ) : ℂ :=
  (k.choose j:ℂ)*
    ((Real.exp (b*h):ℂ)*Complex.exp (-z*(h:ℂ))*(-(h:ℂ))^(k-j)+
      (Real.exp (-b*h):ℂ)*Complex.exp (z*(h:ℂ))*(h:ℂ)^(k-j))/
      (frozenTritNorm h b:ℂ)

theorem frozenTrit_dual_jet (h b : ℝ) (z : ℂ) (k : ℕ) (u : ℝ) :
    frozenTritDual h b (frozenWaveJet z k) u =
      frozenTritMultiplier h b z*frozenWaveJet z k u+
      ∑ j ∈ Finset.range k, frozenTritJetCoeff h b z k j*frozenWaveJet z j u := by
  unfold frozenTritDual frozenWaveJet frozenTritJetCoeff frozenTritMultiplier
  push_cast
  rw [show z*((u:ℂ)-(h:ℂ))=z*(u:ℂ)+(-z*(h:ℂ)) by ring,
    show z*((u:ℂ)+(h:ℂ))=z*(u:ℂ)+z*(h:ℂ) by ring,
    Complex.exp_add,Complex.exp_add,sub_eq_add_neg,add_pow,add_pow]
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  simp only [Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,mul_one]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  -- Distribute the common scalar denominator over the finite lower jet.
  simp only [div_eq_mul_inv,add_mul,mul_add,Finset.sum_add_distrib]
  ring_nf
  congr 1 <;> try ring

-- Actual stage schedule; each pole mode gets BOTH opposite real tilts.
-- The source is on R and the shifts are ordinary translations.
def frozenTritStep (r k : ℝ) : ℝ := 2*Real.pi/(3*k*r)

def frozenTritSchedule (r : ℝ) : List (ℝ × ℝ) :=
  List.replicate 9 (frozenTritStep r 1,0) ++
  [(frozenTritStep r 14,1/2),(frozenTritStep r 14,-1/2),
   (frozenTritStep r 15,1/2),(frozenTritStep r 15,-1/2),
   (frozenTritStep r 17,1/2),(frozenTritStep r 17,-1/2),
   (frozenTritStep r 18,1/2),(frozenTritStep r 18,-1/2)]

def frozenTritApply : List (ℝ × ℝ) → (ℝ → ℝ) → (ℝ → ℝ)
  | [],g => g
  | p::ps,g => frozenTritAverage p.1 p.2 (frozenTritApply ps g)

def frozenTritRadius : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => |p.1|+frozenTritRadius ps

theorem frozenTritApply_plateau (ps : List (ℝ × ℝ)) (g : ℝ → ℝ)
    (u c : ℝ) (H : ∀ v, |v-u|≤frozenTritRadius ps → g v=c) :
    frozenTritApply ps g u=c := by
  induction ps generalizing u with
  | nil => exact H u (by simp [frozenTritRadius])
  | cons p ps ih =>
    have hn : 0≤frozenTritRadius ps := by
      induction ps with
      | nil => simp [frozenTritRadius]
      | cons p ps ih => exact add_nonneg (abs_nonneg _) ih
    have local (x : ℝ) (hx : |x-u|≤|p.1|) :
        frozenTritApply ps g x=c := by
      apply ih x
      intro v hv
      apply H v
      unfold frozenTritRadius
      calc
        |v-u|=|(v-x)+(x-u)| := by congr 1; ring
        _≤|v-x|+|x-u| := abs_add _ _
        _≤_ := by linarith
    exact frozenTritAverage_plateau p.1 p.2 u c _
      (local (u-p.1) (by rw [show u-p.1-u= -p.1 by ring,abs_neg]))
      (local u (by simp))
      (local (u+p.1) (by rw [add_sub_cancel_left]))

theorem frozenTritApply_contDiff (ps : List (ℝ × ℝ)) {g : ℝ → ℝ} {n : ℕ∞}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (frozenTritApply ps g) := by
  induction ps with
  | nil => exact hg
  | cons p ps ih => exact frozenTritAverage_contDiff p.1 p.2 ih

theorem frozenTritApply_compact (ps : List (ℝ × ℝ)) {g : ℝ → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (frozenTritApply ps g) := by
  induction ps with
  | nil => exact hg
  | cons p ps ih => exact frozenTritAverage_compact p.1 p.2 ih

theorem frozenTritApply_integrable (ps : List (ℝ × ℝ)) {g : ℝ → ℝ}
    (hg : Integrable g) : Integrable (frozenTritApply ps g) := by
  induction ps with
  | nil => exact hg
  | cons p ps ih =>
    have hp := ih.comp_add_right p.1
    have hm : Integrable (fun u => frozenTritApply ps g (u-p.1)) := by
      simpa [sub_eq_add_neg] using ih.comp_add_right (-p.1)
    exact (((hp.const_mul _).add ih).add (hm.const_mul _)).div_const _

theorem frozenTritApply_L1 (ps : List (ℝ × ℝ)) {g : ℝ → ℝ}
    (hg : Integrable g) : (∫ u, |frozenTritApply ps g u|)≤∫ u,|g u| := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (frozenTritAverage_L1 p.1 p.2 (frozenTritApply_integrable ps hg)).trans ih

theorem frozenTrit_schedule_radius {r : ℝ} (hr : 1280≤r) :
    frozenTritRadius (frozenTritSchedule r)<1/64 := by
  have hr0 : 0<r := by linarith
  have hp : 0<Real.pi := Real.pi_pos
  unfold frozenTritSchedule
  norm_num [List.replicate,frozenTritRadius,frozenTritStep,
    abs_of_pos (by positivity : 0<2*Real.pi/(3*1*r)),
    abs_of_pos (by positivity : 0<2*Real.pi/(3*14*r)),
    abs_of_pos (by positivity : 0<2*Real.pi/(3*15*r)),
    abs_of_pos (by positivity : 0<2*Real.pi/(3*17*r)),
    abs_of_pos (by positivity : 0<2*Real.pi/(3*18*r))]
  -- Exact radius factor 50899/5355, pi < 22/7.
  field_simp [hr0.ne'] <;> nlinarith [Real.pi_lt_d4]


#print axioms frozenTritNorm_pos
#print axioms frozenTritAverage_constant
#print axioms frozenTritAverage_plateau
#print axioms frozenTritAverage_nonneg
#print axioms frozenTritAverage_contDiff
#print axioms frozenTritAverage_compact
#print axioms frozenTritAverage_hasDerivAt
#print axioms frozenTritAverage_L1
#print axioms frozenTrit_pairing
#print axioms frozenTrit_dual_exponential
#print axioms frozenTrit_multiplier_zero
#print axioms frozenTrit_dual_jet
#print axioms frozenTritApply_plateau
#print axioms frozenTritApply_contDiff
#print axioms frozenTritApply_compact
#print axioms frozenTritApply_integrable
#print axioms frozenTritApply_L1
#print axioms frozenTrit_schedule_radius



-- Finite jet filtration on the actual dual translated waves.
def frozenTritJetSpan (z : ℂ) (n : ℕ) (W : ℝ → ℂ) : Prop :=
  ∃ c : Fin n → ℂ, ∀ u, W u=∑ j : Fin n,c j*frozenWaveJet z j.val u

theorem frozenTritDual_sum (h b : ℝ) {ι : Type*} (S : Finset ι)
    (F : ι → ℝ → ℂ) (u : ℝ) :
    frozenTritDual h b (fun x => ∑ j∈S,F j x) u=
      ∑ j∈S,frozenTritDual h b (F j) u := by
  classical
  unfold frozenTritDual
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.sum_div]

theorem frozenTritDual_smul (h b : ℝ) (c : ℂ) (F : ℝ → ℂ) (u : ℝ) :
    frozenTritDual h b (fun x => c*F x) u=c*frozenTritDual h b F u := by
  unfold frozenTritDual
  ring

-- A source wave of degree k has no degree-k output if its multiplier
-- vanishes. The actual lower coefficients are retained, not discarded.
theorem frozenTrit_dual_jet_lower (h b : ℝ) (z : ℂ) (k : ℕ)
    (hz : frozenTritMultiplier h b z=0) :
    frozenTritJetSpan z k (frozenTritDual h b (frozenWaveJet z k)) := by
  refine ⟨fun j => frozenTritJetCoeff h b z k j.val,?_⟩
  intro u
  rw [frozenTrit_dual_jet,hz,zero_mul,zero_add,← Fin.sum_univ_eq_sum_range]

-- Jet closure under *any* three-tap translation, and degree drop under
-- a zero multiplier, are the same triangular finite coefficient chart.
theorem frozenTrit_jetSpan_lower (h b : ℝ) (z : ℂ) (n : ℕ)
    (W : ℝ → ℂ) (hz : frozenTritMultiplier h b z=0)
    (hw : frozenTritJetSpan z (n+1) W) :
    frozenTritJetSpan z n (frozenTritDual h b W) := by
  classical
  obtain ⟨c,hc⟩ := hw
  refine ⟨fun j => ∑ k : Fin (n+1), if j.val<k.val then
    c k*frozenTritJetCoeff h b z k.val j.val else 0,?_⟩
  intro u
  have he : W=(fun x => ∑ k : Fin (n+1),c k*frozenWaveJet z k.val x) := funext hc
  rw [he,frozenTritDual_sum]
  simp only [frozenTritDual_smul,frozenTrit_dual_jet,hz,zero_mul,zero_add]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Fin.sum_univ_eq_sum_range]
  have he' : (∑ j ∈ Finset.range n,
      (if j<k.val then c k*frozenTritJetCoeff h b z k.val j else 0)*
        frozenWaveJet z j u)=
      ∑ j∈Finset.range k.val,c k*frozenTritJetCoeff h b z k.val j*frozenWaveJet z j u := by
    rw [← Finset.sum_filter]
    · apply Finset.sum_congr
      · ext j
        simp only [Finset.mem_filter,Finset.mem_range]
        omega
      · intro j hj
        rfl
    · intro j hj
      split_ifs <;> simp_all
  simpa only [mul_assoc] using he'.symm

def frozenTritDualIter (h b : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0,W => W
  | n+1,W => frozenTritDualIter h b n (frozenTritDual h b W)

theorem frozenTrit_dual_iter_annihilate (h b : ℝ) (z : ℂ) (n : ℕ)
    (hz : frozenTritMultiplier h b z=0) (W : ℝ → ℂ)
    (hW : frozenTritJetSpan z n W) :
    frozenTritDualIter h b n W=0 := by
  induction n generalizing W with
  | zero =>
    obtain ⟨c,hc⟩ := hW
    funext u
    simp [frozenTritDualIter,hc u]
  | succ n ih =>
    exact ih _ (frozenTrit_jetSpan_lower h b z n W hz hW)

theorem frozenTrit_monomial_span (z : ℂ) {n k : ℕ} (hk : k<n) :
    frozenTritJetSpan z n (frozenWaveJet z k) := by
  classical
  let i : Fin n := ⟨k,hk⟩
  refine ⟨fun j => if j=i then 1 else 0,?_⟩
  intro u
  simp [Finset.sum_ite_eq',i]

theorem frozenTrit_nine_online_jet (h : ℝ) (z : ℂ) (k : ℕ)
    (hk : k≤8) (hz : frozenTritMultiplier h 0 z=0) :
    frozenTritDualIter h 0 9 (frozenWaveJet z k)=0 :=
  frozenTrit_dual_iter_annihilate h 0 z 9 hz _ (frozenTrit_monomial_span z (by omega))

-- All translation stages commute on the real source: ordinary finite
-- convolution, no frequency alias or circular wrap in the logarithmic variable.
theorem frozenTritAverage_commute (h b k c : ℝ) (g : ℝ → ℝ) :
    frozenTritAverage h b (frozenTritAverage k c g)=
      frozenTritAverage k c (frozenTritAverage h b g) := by
  funext u
  unfold frozenTritAverage
  have h1 : frozenTritNorm h b≠0 := (frozenTritNorm_pos h b).ne'
  have h2 : frozenTritNorm k c≠0 := (frozenTritNorm_pos k c).ne'
  field_simp [h1,h2]
  simp only [sub_eq_add_neg]
  ring_nf

theorem frozenTritAverage_reflection (h b : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    frozenTritAverage h b g (-u)=
      frozenTritAverage h (-b) (fun x => g (-x)) u := by
  unfold frozenTritAverage frozenTritNorm
  simp only [neg_mul,neg_neg,neg_add,neg_sub,sub_eq_add_neg]
  ring

theorem frozenTrit_tiltPair_even (h b : ℝ) (g : ℝ → ℝ)
    (hg : ∀ u,g (-u)=g u) (u : ℝ) :
    frozenTritAverage h b (frozenTritAverage h (-b) g) (-u)=
      frozenTritAverage h b (frozenTritAverage h (-b) g) u := by
  rw [frozenTritAverage_reflection]
  have he : (fun x => frozenTritAverage h (-b) g (-x))=
      frozenTritAverage h b g := by
    funext x
    rw [frozenTritAverage_reflection,neg_neg]
    congr 1
    funext y
    exact hg y
  rw [he,frozenTritAverage_commute]

#print axioms frozenTritDual_sum
#print axioms frozenTritDual_smul
#print axioms frozenTrit_dual_jet_lower
#print axioms frozenTrit_jetSpan_lower
#print axioms frozenTrit_dual_iter_annihilate
#print axioms frozenTrit_monomial_span
#print axioms frozenTrit_nine_online_jet
#print axioms frozenTritAverage_commute
#print axioms frozenTritAverage_reflection
#print axioms frozenTrit_tiltPair_even



-- Compact continuous source times an exponential-polynomial wave is
-- integrable. Use the same actual real source in the pairing theorem.
def frozenTritMoment (g : ℝ → ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  ∫ u, (g u:ℂ)*frozenWaveJet z k u

private theorem frozenWaveJet_continuous (z : ℂ) (k : ℕ) :
    Continuous (frozenWaveJet z k) := by
  unfold frozenWaveJet
  fun_prop

private theorem frozenTrit_pair_integrable {g : ℝ → ℝ} {W : ℝ → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) (hw : Continuous W) :
    Integrable (fun u => (g u:ℂ)*W u) := by
  have hgc : HasCompactSupport (fun u => (g u:ℂ)) :=
    HasCompactSupport.intro hc (fun u hu => by
      have hz : g u=0 := image_eq_zero_of_notMem_tsupport hu
      simp [hz])
  exact Continuous.integrable_of_hasCompactSupport
    ((Complex.continuous_ofReal.comp hg).mul hw) hgc.mul_right

theorem frozenTrit_moment_step (h b : ℝ) (z : ℂ) (k : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    frozenTritMoment (frozenTritAverage h b g) z k =
      frozenTritMultiplier h b z*frozenTritMoment g z k+
        ∑ j∈Finset.range k, frozenTritJetCoeff h b z k j*frozenTritMoment g z j := by
  have hw := frozenWaveJet_continuous z k
  have hp : HasCompactSupport (fun u => g (u+h)) :=
    hc.comp_homeomorph (Homeomorph.addRight h)
  have hm : HasCompactSupport (fun u => g (u-h)) := by
    simpa [sub_eq_add_neg] using hc.comp_homeomorph (Homeomorph.addRight (-h))
  unfold frozenTritMoment
  rw [frozenTrit_pairing h b g (frozenWaveJet z k)
    (frozenTrit_pair_integrable (hg.comp (continuous_id.add continuous_const)) hp hw)
    (frozenTrit_pair_integrable hg hc hw)
    (frozenTrit_pair_integrable (hg.comp (continuous_id.sub continuous_const)) hm hw)
    (frozenTrit_pair_integrable hg hc (hw.comp (continuous_id.sub continuous_const)))
    (frozenTrit_pair_integrable hg hc (hw.comp (continuous_id.add continuous_const)))]
  simp_rw [frozenTrit_dual_jet,mul_add,Finset.mul_sum,
    show ∀ u, (g u:ℂ)*(frozenTritMultiplier h b z*frozenWaveJet z k u)=
      frozenTritMultiplier h b z*((g u:ℂ)*frozenWaveJet z k u) by intros; ring,
    show ∀ u j, (g u:ℂ)*(frozenTritJetCoeff h b z k j*frozenWaveJet z j u)=
      frozenTritJetCoeff h b z k j*((g u:ℂ)*frozenWaveJet z j u) by intros; ring]
  have hi (j : ℕ) := frozenTrit_pair_integrable hg hc (frozenWaveJet_continuous z j)
  rw [integral_add ((hi k).const_mul _)
    (integrable_finset_sum _ (fun j _ => (hi j).const_mul _)),
    integral_const_mul,integral_finset_sum _ (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul]

-- Any later stage preserves every already-paid prefix of moments.
theorem frozenTrit_moment_preserve (h b : ℝ) (z : ℂ) (n : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (H : ∀ k<n, frozenTritMoment g z k=0) :
    ∀ k<n, frozenTritMoment (frozenTritAverage h b g) z k=0 := by
  intro k hk
  rw [frozenTrit_moment_step h b z k hg hc,H k hk,mul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  rw [H j ((Finset.mem_range.mp hj).trans hk),mul_zero]

-- A zero transfer pays one ADDITIONAL moment without a new source norm.
theorem frozenTrit_moment_advance (h b : ℝ) (z : ℂ) (n : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hz : frozenTritMultiplier h b z=0)
    (H : ∀ k<n, frozenTritMoment g z k=0) :
    ∀ k<n+1, frozenTritMoment (frozenTritAverage h b g) z k=0 := by
  intro k hk
  rw [frozenTrit_moment_step h b z k hg hc,hz,zero_mul,zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  rw [H j (by have hh := Finset.mem_range.mp hj; omega),mul_zero]

theorem frozenTrit_repeated_moments (h b : ℝ) (z : ℂ) (n : ℕ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (hz : frozenTritMultiplier h b z=0) :
    ∀ k<n, frozenTritMoment (frozenTritApply (List.replicate n (h,b)) g) z k=0 := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    exact frozenTrit_moment_advance h b z n
      (frozenTritApply_contDiff _ hg).continuous
      (frozenTritApply_compact _ hc) hz ih

-- Any matching stage anywhere in the factored stencil pays its
-- degree-zero pole mode. No source count or zero-location hypothesis.
theorem frozenTrit_schedule_pole (ps : List (ℝ × ℝ)) (z : ℂ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (hz : ∃ p∈ps,frozenTritMultiplier p.1 p.2 z=0) :
    frozenTritMoment (frozenTritApply ps g) z 0=0 := by
  induction ps with
  | nil => simp at hz
  | cons p ps ih =>
    obtain ⟨q,hq,hqz⟩ := hz
    have hs := frozenTritApply_contDiff ps hg
    have hsc := frozenTritApply_compact ps hc
    rcases List.mem_cons.mp hq with he|ht
    · subst q
      exact frozenTrit_moment_advance p.1 p.2 z 0 hs.continuous hsc hqz
        (fun k hk => by omega) 0 (by norm_num)
    · have hh := ih ⟨q,ht,hqz⟩
      exact frozenTrit_moment_preserve p.1 p.2 z 1 hs.continuous hsc
        (fun k hk => by have he : k=0 := by omega; simpa [he] using hh)
        0 (by norm_num)

-- The actual source append is ordinary composition. This exposes the
-- nine online stages without expanding 3^17 translated terms.
theorem frozenTritApply_append (ps qs : List (ℝ × ℝ)) (g : ℝ → ℝ) :
    frozenTritApply (ps++qs) g=frozenTritApply ps (frozenTritApply qs g) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append,frozenTritApply,ih]

theorem frozenTrit_schedule_online (r : ℝ) (z : ℂ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (hz : frozenTritMultiplier (frozenTritStep r 1) 0 z=0) :
    ∀ k<9, frozenTritMoment (frozenTritApply (frozenTritSchedule r) g) z k=0 := by
  unfold frozenTritSchedule
  rw [frozenTritApply_append]
  exact frozenTrit_repeated_moments _ _ z 9
    (frozenTritApply_contDiff _ hg) (frozenTritApply_compact _ hc) hz

-- Evenization is explicit, so port symmetry does not depend on the
-- unelaborated commutation lemma. Both halves have the same L1 cap.
def frozenTritPort (r : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (frozenTritApply (frozenTritSchedule r) g u+
    frozenTritApply (frozenTritSchedule r) g (-u))/2

theorem frozenTritPort_even (r : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    frozenTritPort r g (-u)=frozenTritPort r g u := by
  unfold frozenTritPort
  rw [neg_neg,add_comm]

theorem frozenTritPort_contDiff (r : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (frozenTritPort r g) := by
  have H := frozenTritApply_contDiff (frozenTritSchedule r) hg
  exact (H.add (H.comp contDiff_id.neg)).div_const _

theorem frozenTritPort_plateau {r : ℝ} (hr : 1280≤r) (g : ℝ → ℝ) (p c : ℝ)
    (hp : ∀ u, |u-p|≤1/64 → g u=c)
    (hm : ∀ u, |u-(-p)|≤1/64 → g u=c) :
    frozenTritPort r g p=c := by
  have H := (frozenTrit_schedule_radius hr).le
  unfold frozenTritPort
  rw [frozenTritApply_plateau _ g p c (fun u hu => hp u (hu.trans H)),
    frozenTritApply_plateau _ g (-p) c (fun u hu => hm u (hu.trans H))]
  ring

#print axioms frozenTrit_moment_step
#print axioms frozenTrit_moment_preserve
#print axioms frozenTrit_moment_advance
#print axioms frozenTrit_repeated_moments
#print axioms frozenTrit_schedule_pole
#print axioms frozenTritApply_append
#print axioms frozenTrit_schedule_online
#print axioms frozenTritPort_even
#print axioms frozenTritPort_contDiff
#print axioms frozenTritPort_plateau



-- Actual phase addresses: k=1 or 2 modulo 3. Retain both opposite
-- imaginary signs and the real tilt before applying the cube relation.
theorem frozenTrit_cubic_phase (k : ℕ) (hk : ¬3∣k) :
    let v : ℂ := 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/3
    let w := Complex.exp v
    w^2+w+1=0 ∧ Complex.exp (-v)=w^2 := by
  dsimp only
  let v : ℂ := 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/3
  let w := Complex.exp v
  change w^2+w+1=0 ∧ Complex.exp (-v)=w^2
  have hc : w^3=1 := by
    dsimp [w]
    rw [pow_succ,pow_succ,pow_one,← Complex.exp_add,← Complex.exp_add]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨(k:ℤ),?_⟩
    dsimp [v]
    push_cast
    ring
  have hn : w≠1 := by
    intro h
    exact hk ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff
      (k:=k) (N:=3) (by norm_num)).mp h)
  have hfactor : (w-1)*(w^2+w+1)=0 := by
    calc
      _=w^3-1 := by ring
      _=0 := by rw [hc,sub_self]
  have hpoly := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hn)
  have hneg : Complex.exp (-v)=w^2 := by
    calc
      _=Complex.exp (v+v) := by
        apply Complex.exp_eq_exp_iff_exp_sub_eq_one.mpr
        apply Complex.exp_eq_one_iff.mpr
        refine ⟨-(k:ℤ),?_⟩
        dsimp [v]
        push_cast
        ring
      _=w^2 := by rw [Complex.exp_add,pow_two]
  exact ⟨hpoly,hneg⟩

theorem frozenTrit_multiplier_actual (h b xi : ℝ) (k : ℕ)
    (hk : ¬3∣k) (hphase : xi*h=2*Real.pi*k/3) :
    frozenTritMultiplier h b ((b:ℂ)+(xi:ℂ)*Complex.I)=0 ∧
    frozenTritMultiplier h b ((b:ℂ)-(xi:ℂ)*Complex.I)=0 := by
  let v : ℂ := 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/3
  let w := Complex.exp v
  have hv : (xi:ℂ)*(h:ℂ)*Complex.I=v := by
    have H := congrArg (fun x : ℝ => (x:ℂ)) hphase
    dsimp [v]
    push_cast at H
    linear_combination H*Complex.I
  have hp := frozenTrit_cubic_phase k hk
  change w^2+w+1=0 ∧ Complex.exp (-v)=w^2 at hp
  have h1 : (Real.exp (-b*h):ℂ)*
      Complex.exp (((b:ℂ)+(xi:ℂ)*Complex.I)*(h:ℂ))=w := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    dsimp [w]
    congr 1
    push_cast
    linear_combination hv
  have h2 : (Real.exp (b*h):ℂ)*
      Complex.exp (-((b:ℂ)+(xi:ℂ)*Complex.I)*(h:ℂ))=w^2 := by
    rw [Complex.ofReal_exp,← Complex.exp_add,← hp.2]
    congr 1
    push_cast
    linear_combination -hv
  refine ⟨frozenTrit_multiplier_zero h b _ w hp.1 h1 h2,?_⟩
  have h3 : (Real.exp (-b*h):ℂ)*
      Complex.exp (((b:ℂ)-(xi:ℂ)*Complex.I)*(h:ℂ))=w^2 := by
    rw [Complex.ofReal_exp,← Complex.exp_add,← hp.2]
    congr 1
    push_cast
    linear_combination -hv
  have h4 : (Real.exp (b*h):ℂ)*
      Complex.exp (-((b:ℂ)-(xi:ℂ)*Complex.I)*(h:ℂ))=w := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    dsimp [w]
    congr 1
    push_cast
    linear_combination hv
  unfold frozenTritMultiplier
  rw [h3,h4,show w+1+w^2=0 by linear_combination hp.1,zero_div]

theorem frozenTrit_actual_online (r : ℝ) (hr : 0<r) (k : ℕ)
    (hk : k=1 ∨ k=2) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∀ j<9,
      frozenTritMoment (frozenTritApply (frozenTritSchedule r) g)
        (((k*r:ℝ):ℂ)*Complex.I) j=0 ∧
      frozenTritMoment (frozenTritApply (frozenTritSchedule r) g)
        (-((k*r:ℝ):ℂ)*Complex.I) j=0 := by
  have hphase : (k*r)*frozenTritStep r 1=2*Real.pi*k/3 := by
    unfold frozenTritStep
    field_simp [hr.ne'] <;> ring
  have hd : ¬3∣k := by rcases hk with h|h <;> subst k <;> norm_num
  have H := frozenTrit_multiplier_actual (frozenTritStep r 1) 0 (k*r) k hd hphase
  simp only [Complex.ofReal_zero,zero_add,zero_sub] at H
  intro j hj
  exact ⟨frozenTrit_schedule_online r _ hg hc H.1 j hj,
    by simpa only [neg_mul] using frozenTrit_schedule_online r _ hg hc H.2 j hj⟩

theorem frozenTrit_actual_pole (r : ℝ) (hr : 0<r) (k : ℕ)
    (hk : k=14 ∨ k=15 ∨ k=17 ∨ k=18)
    (b : ℝ) (hb : b=1/2 ∨ b= -1/2)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    frozenTritMoment (frozenTritApply (frozenTritSchedule r) g)
      ((b:ℂ)+((k*r:ℝ):ℂ)*Complex.I) 0=0 ∧
    frozenTritMoment (frozenTritApply (frozenTritSchedule r) g)
      ((b:ℂ)-((k*r:ℝ):ℂ)*Complex.I) 0=0 := by
  have hk0 : (k:ℝ)≠0 := by rcases hk with h|h|h|h <;> subst k <;> norm_num
  have hphase : (k*r)*frozenTritStep r k=2*Real.pi*1/3 := by
    unfold frozenTritStep
    field_simp [hr.ne',hk0] <;> ring
  have hm : (frozenTritStep r k,b)∈frozenTritSchedule r := by
    rcases hk with h|h|h|h <;> subst k <;>
      rcases hb with h|h <;> subst b <;> simp [frozenTritSchedule]
  have H := frozenTrit_multiplier_actual (frozenTritStep r k) b (k*r) 1
    (by norm_num) hphase
  exact ⟨frozenTrit_schedule_pole _ _ hg hc ⟨_,hm,H.1⟩,
    frozenTrit_schedule_pole _ _ hg hc ⟨_,hm,H.2⟩⟩

#print axioms frozenTrit_cubic_phase
#print axioms frozenTrit_multiplier_actual
#print axioms frozenTrit_actual_online
#print axioms frozenTrit_actual_pole



-- Widen the original base plateau by 17/16. This fits the full
-- previously established selected-W target floor, r>=1215.
theorem frozenTrit_schedule_radius_wide {r : ℝ} (hr : 1215≤r) :
    frozenTritRadius (frozenTritSchedule r)<17/1024 := by
  have hr0 : 0<r := by linarith
  have hp : 0<Real.pi := Real.pi_pos
  unfold frozenTritSchedule
  norm_num [List.replicate,frozenTritRadius,frozenTritStep,
    abs_of_pos (by positivity : 0<2*Real.pi/(3*1*r)),
    abs_of_pos (by positivity : 0<2*Real.pi/(3*14*r)),
    abs_of_pos (by positivity : 0<2*Real.pi/(3*15*r)),
    abs_of_pos (by positivity : 0<2*Real.pi/(3*17*r)),
    abs_of_pos (by positivity : 0<2*Real.pi/(3*18*r))]
  field_simp [hr0.ne'] <;> nlinarith [Real.pi_lt_d4]

theorem frozenTritPort_plateau_wide {r : ℝ} (hr : 1215≤r)
    (g : ℝ → ℝ) (p c : ℝ)
    (hp : ∀ u, |u-p|≤17/1024 → g u=c)
    (hm : ∀ u, |u-(-p)|≤17/1024 → g u=c) :
    frozenTritPort r g p=c := by
  have H := (frozenTrit_schedule_radius_wide hr).le
  unfold frozenTritPort
  rw [frozenTritApply_plateau _ g p c (fun u hu => hp u (hu.trans H)),
    frozenTritApply_plateau _ g (-p) c (fun u hu => hm u (hu.trans H))]
  ring

theorem frozenTritPort_compact (r : ℝ) {g : ℝ → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (frozenTritPort r g) := by
  have H := frozenTritApply_compact (frozenTritSchedule r) hg
  have Hr : HasCompactSupport (fun u => frozenTritApply (frozenTritSchedule r) g (-u)) :=
    H.comp_homeomorph (Homeomorph.neg ℝ)
  exact (H.add Hr).div_right _

theorem frozenTritPort_L1 (r : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    (∫ u,|frozenTritPort r g u|)≤∫ u,|g u| := by
  let F := frozenTritApply (frozenTritSchedule r) g
  have hf : Integrable F := frozenTritApply_integrable _ hg
  have hn : Integrable (fun u : ℝ => F (-u)) := hf.comp_neg
  have hsum : Integrable (fun u => (F u+F (-u))/2) :=
    (hf.add hn).div_const _
  have hbound : (∫ u,|(F u+F (-u))/2|)≤∫ u,(|F u|+|F (-u)|)/2 := by
    apply integral_mono hsum.abs ((hf.abs.add hn.abs).div_const _)
    intro u
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact div_le_div_of_nonneg_right (abs_add _ _) (by norm_num)
  have he : (∫ u,(|F u|+|F (-u)|)/2)=∫ u,|F u| := by
    rw [integral_div,integral_add hf.abs hn.abs,integral_neg_eq_self]
    ring
  rw [he] at hbound
  exact hbound.trans (frozenTritApply_L1 _ hg)

-- Use the exact same earlier coefficient K and target floor. The
-- mass of the widened nonnegative box bump is 51/512, not an
-- estimated 52nd-derivative majorant.
theorem frozenTrit_local_four_port_gate :
    (4:ℚ)*(6484375/7134511104)*(51/512)<64/100 := by norm_num

theorem frozenTrit_widened_mass :
    (17/16:ℚ)*(3/32)=51/512 ∧ (51/512:ℚ)<1/8 := by norm_num

-- The original source cap |u|<=5/4 is retained after widening and
-- translation. ln 3 < 7/6 follows from exp(7/6)>3 (positive Taylor).
theorem frozenTrit_widened_support_budget :
    (7/6:ℚ)+17/512+17/1024<5/4 := by norm_num

#print axioms frozenTrit_schedule_radius_wide
#print axioms frozenTritPort_plateau_wide
#print axioms frozenTritPort_compact
#print axioms frozenTritPort_L1
#print axioms frozenTrit_local_four_port_gate
#print axioms frozenTrit_widened_mass
#print axioms frozenTrit_widened_support_budget



-- Higher derivatives are the same translated derivative chain; no
-- derivative of a convolution coefficient in the physical coordinate.
theorem frozenTritApply_hasDerivAt (ps : List (ℝ × ℝ)) (u : ℝ)
    {g g' : ℝ → ℝ} (hg : ∀ x,HasDerivAt g (g' x) x) :
    HasDerivAt (frozenTritApply ps g) (frozenTritApply ps g' u) u := by
  induction ps generalizing u with
  | nil => exact hg u
  | cons p ps ih => exact frozenTritAverage_hasDerivAt p.1 p.2 u ih

theorem frozenTritApply_derivative_chain (ps : List (ℝ × ℝ))
    (g : ℕ → ℝ → ℝ)
    (hg : ∀ n u,HasDerivAt (g n) (g (n+1) u) u)
    (hi : ∀ n,Integrable (g n)) :
    ∀ n,(∀ u,HasDerivAt (frozenTritApply ps (g n))
      (frozenTritApply ps (g (n+1)) u) u) ∧
      (∫ u,|frozenTritApply ps (g n) u|)≤∫ u,|g n u| := by
  intro n
  exact ⟨fun u => frozenTritApply_hasDerivAt ps u (hg n),
    frozenTritApply_L1 ps (hi n)⟩

-- Exact multiplicative wave response, reusing the same moment step.
-- The FFT comparison uses ordinary linear convolution; a cyclic
-- transform must be padded to cover the full shift support.
def frozenTritScheduleMultiplier : List (ℝ × ℝ) → ℂ → ℂ
  | [],_ => 1
  | p::ps,z => frozenTritMultiplier p.1 p.2 z*frozenTritScheduleMultiplier ps z

theorem frozenTrit_transform_product (ps : List (ℝ × ℝ)) (z : ℂ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    frozenTritMoment (frozenTritApply ps g) z 0=
      frozenTritScheduleMultiplier ps z*frozenTritMoment g z 0 := by
  induction ps with
  | nil => simp [frozenTritApply,frozenTritScheduleMultiplier]
  | cons p ps ih =>
    change frozenTritMoment (frozenTritAverage p.1 p.2 (frozenTritApply ps g)) z 0=_
    rw [frozenTrit_moment_step p.1 p.2 z 0
      (frozenTritApply_contDiff ps hg).continuous
      (frozenTritApply_compact ps hc),Finset.range_zero,Finset.sum_empty,add_zero,ih]
    simp [frozenTritScheduleMultiplier,mul_assoc]

#print axioms frozenTritApply_hasDerivAt
#print axioms frozenTritApply_derivative_chain
#print axioms frozenTrit_transform_product



/-!
## Same-source signed increment and support-separated Gamma cut

The frozen record's response preservation makes its physical projective
profile affine in the port. Fourier inversion at zero is already owned by
RiemannCompactCosineFourierMassInversion. Keep the same-ordinate cluster,
the original off-ordinate channel, and the prime/Gamma channels together.
Neither absolute zero-count bounds nor independent prime phase selection
can establish the strict terminal inequality.

The mathematical digamma Fourier calculation and explicit fixed-order
derivative constants are recorded in the DASHI RH roadmap. The actual
digamma Fubini/compact-source IBP formal weld remains a separate obligation.
-/

def QuarticFourFrozenPrimeAperture.baseChannel
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t)
    (C : (ℝ → ℝ) → ℝ → ℝ → ℝ) : ℝ :=
  A.W.poleTwo * C
    (quarticFourPhysicalDetector A.W.R (1/2) A.W.muHalf t) t (t/16)
    - A.W.poleHalf * C
    (quarticFourPhysicalDetector A.W.R (2/3) A.W.muTwo t) t (t/16)

def QuarticFourFrozenPrimeAperture.increment
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t)
    (C : (ℝ → ℝ) → ℝ → ℝ → ℝ) : ℝ :=
  A.channel C - A.baseChannel C

open Zeta23Bridge.LiteralWeilParityBalance
open Zeta23Bridge.LiteralWeilTwoRadiusHeightDetector
open Zeta23Bridge.LiteralWeilProjectiveResidualDecomposition

theorem QuarticFourFrozenPrimeAperture.baseCluster_eq_original
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) :
    A.baseChannel clusterHeightDefect=A.W.combinedCluster := by
  unfold QuarticFourFrozenPrimeAperture.baseChannel
    QuarticFourSignedPolePair.combinedCluster
  ring

theorem QuarticFourFrozenPrimeAperture.baseCluster_eq_offGamma
    {t : ℝ} (ht : 200≤t) (A : QuarticFourFrozenPrimeAperture t) :
    A.baseChannel clusterHeightDefect =
      A.baseChannel offOrdProjectiveDefect+A.baseChannel gammaProjectiveDefect := by
  rw [A.baseCluster_eq_original,A.W.combinedCluster_eq_offGamma ht]
  unfold QuarticFourFrozenPrimeAperture.baseChannel
  ring

theorem QuarticFourFrozenPrimeAperture.signed_increment_exact
    {t : ℝ} (ht : 200≤t) (A : QuarticFourFrozenPrimeAperture t) :
    A.increment offOrdProjectiveDefect+
      A.channel primeProjectiveDefect+
      A.increment gammaProjectiveDefect =
      A.increment clusterHeightDefect := by
  have hnew := A.completedCluster_eq_off_prime_gamma (by linarith : 0<t)
  have hbase := A.baseCluster_eq_offGamma ht
  unfold QuarticFourFrozenPrimeAperture.increment
  linarith

-- The signed off-ordinate increment plus the prime response is NOT a
-- fresh independent residual. This inequality uses only the exact
-- original balance and separate quantitative Gamma/cluster inputs.
theorem QuarticFourFrozenPrimeAperture.signed_off_plus_prime_le
    {t Bc Bg : ℝ} (ht : 200≤t) (A : QuarticFourFrozenPrimeAperture t)
    (hc : |A.increment clusterHeightDefect|≤Bc)
    (hg : |A.increment gammaProjectiveDefect|≤Bg) :
    |A.increment offOrdProjectiveDefect+A.channel primeProjectiveDefect|
      ≤Bc+Bg := by
  have he := A.signed_increment_exact ht
  rw [show A.increment offOrdProjectiveDefect+A.channel primeProjectiveDefect=
    A.increment clusterHeightDefect-A.increment gammaProjectiveDefect by linarith]
  exact (abs_sub _ _).trans (add_le_add hc hg)

-- If two response values are frozen, the actual projective profile
-- increment is pointwise the port times the ORIGINAL two-radius bracket.
theorem frozenPhysicalProfile_increment
    {g G : ℝ → ℝ} {r : ℝ}
    (h1 : evenResp G 0 r=evenResp g 0 r)
    (h2 : evenResp G 0 (2*r)=evenResp g 0 (2*r)) (u : ℝ) :
    genericProjectivePhysicalProfile G r u-genericProjectivePhysicalProfile g r u =
      4*(G u-g u)*(evenResp g 0 r*Real.cos (2*r*u)-
        evenResp g 0 (2*r)*Real.cos (r*u)) := by
  unfold genericProjectivePhysicalProfile twoRadiusBracket
  rw [h1,h2]
  ring

def QuarticFourFrozenPrimeAperture.physicalIncrement
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) (u : ℝ) : ℝ :=
  A.W.poleTwo*(genericProjectivePhysicalProfile A.half (t/16) u-
    genericProjectivePhysicalProfile
      (quarticFourPhysicalDetector A.W.R (1/2) A.W.muHalf t) (t/16) u)-
  A.W.poleHalf*(genericProjectivePhysicalProfile A.two (t/16) u-
    genericProjectivePhysicalProfile
      (quarticFourPhysicalDetector A.W.R (2/3) A.W.muTwo t) (t/16) u)

theorem QuarticFourFrozenPrimeAperture.physicalIncrement_zero
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t)
    (hh : A.half 0=quarticFourPhysicalDetector A.W.R (1/2) A.W.muHalf t 0)
    (ht : A.two 0=quarticFourPhysicalDetector A.W.R (2/3) A.W.muTwo t 0) :
    A.physicalIncrement 0=0 := by
  unfold QuarticFourFrozenPrimeAperture.physicalIncrement
  rw [frozenPhysicalProfile_increment A.halfResp1 A.halfResp2,
    frozenPhysicalProfile_increment A.twoResp1 A.twoResp2,hh,ht]
  ring

-- This is an actual Fourier theorem, not an asymptotic approximation.
-- Smoothness and compactness are explicit inputs until the final
-- base-port construction is kernel-accepted.
theorem QuarticFourFrozenPrimeAperture.physicalIncrement_cosine_mass_zero
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t)
    (hh : A.half 0=quarticFourPhysicalDetector A.W.R (1/2) A.W.muHalf t 0)
    (ht : A.two 0=quarticFourPhysicalDetector A.W.R (2/3) A.W.muTwo t 0)
    (hs : ContDiff ℝ 2 A.physicalIncrement)
    (hc : HasCompactSupport A.physicalIncrement)
    (he : ∀ u,A.physicalIncrement (-u)=A.physicalIncrement u) :
    (∫ q : ℝ, compactCosineTransform A.physicalIncrement q)=0 := by
  rw [compactCosineTransform_integral_eq_two_pi_mul_zero hs hc he,
    A.physicalIncrement_zero hh ht,mul_zero]

-- The actual shifted cosine mass is independent of its ordinate center.
theorem frozenCosine_center_mass_zero {h : ℝ → ℝ} (hs : ContDiff ℝ 2 h)
    (hc : HasCompactSupport h) (he : ∀ u,h (-u)=h u)
    (h0 : h 0=0) (y : ℝ) :
    (∫ tau : ℝ,compactCosineTransform h (tau-y))=0 := by
  have H := integral_add_right_eq_self (compactCosineTransform h) (-y)
  rw [sub_eq_add_neg]
  rw [H,compactCosineTransform_integral_eq_two_pi_mul_zero hs hc he,h0,mul_zero]

-- Physical cosine shifts, before any absolute value or zero summation.
theorem frozenCosine_sidebands (h : ℝ → ℝ) (hh : Integrable h)
    (c omega : ℝ) :
    compactCosineTransform (fun u => h u*Real.cos (c*u)) omega =
      (compactCosineTransform h (omega+c)+
        compactCosineTransform h (omega-c))/2 := by
  have hi (v : ℝ) : Integrable (fun u => h u*Real.cos (v*u)) := by
    apply hh.mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  unfold compactCosineTransform
  have he : (fun u => h u*Real.cos (c*u)*Real.cos (omega*u))=
      fun u => (h u*Real.cos ((omega+c)*u)+h u*Real.cos ((omega-c)*u))/2 := by
    funext u
    rw [add_mul,sub_mul,Real.cos_add,Real.cos_sub]
    ring
  rw [he,integral_div,integral_add (hi _) (hi _)]

-- Exact rational checkpoints for the new Gamma derivative envelope and
-- relative same-ordinate correction. The analytic bounds are in the
-- roadmap; these closed arithmetic facts do not assert them as axioms.
theorem frozenGamma_derivative_two_constant :
    (51/512:ℚ)*64 + 2*4*8 + (4*256/(17/16))*2 = 271715/136 := by norm_num

theorem frozenCluster_relative_cap_at_1215 :
    (100:ℚ)*(2889728/15)/(64*1215^9)<1/10^18 := by norm_num

#print axioms QuarticFourFrozenPrimeAperture.baseCluster_eq_original
#print axioms QuarticFourFrozenPrimeAperture.baseCluster_eq_offGamma
#print axioms QuarticFourFrozenPrimeAperture.signed_increment_exact
#print axioms QuarticFourFrozenPrimeAperture.signed_off_plus_prime_le
#print axioms frozenPhysicalProfile_increment
#print axioms QuarticFourFrozenPrimeAperture.physicalIncrement_zero
#print axioms QuarticFourFrozenPrimeAperture.physicalIncrement_cosine_mass_zero
#print axioms frozenCosine_center_mass_zero
#print axioms frozenCosine_sidebands
#print axioms frozenGamma_derivative_two_constant
#print axioms frozenCluster_relative_cap_at_1215



-- A base port supported away from the physical origin stays zero
-- there after the whole positive stencil, not merely zero in a
-- projected Fourier coordinate.
theorem frozenTritPort_zero_near_origin {r : ℝ} (hr : 1215≤r)
    {g : ℝ → ℝ} (hg : ∀ x, |x|≤(2/5:ℝ)+17/1024 → g x=0)
    (u : ℝ) (hu : |u|≤2/5) :
    frozenTritPort r g u=0 := by
  have hrad := (frozenTrit_schedule_radius_wide hr).le
  have hlocal (v : ℝ) (hv : |v|≤2/5) :
      frozenTritApply (frozenTritSchedule r) g v=0 := by
    apply frozenTritApply_plateau
    intro x hx
    apply hg x
    calc
      |x|=|(x-v)+v| := by congr 1; ring
      _≤|x-v|+|v| := abs_add _ _
      _≤_ := by linarith [hx.trans hrad]
  unfold frozenTritPort
  rw [hlocal u hu,hlocal (-u) (by simpa only [abs_neg] using hu)]
  ring

theorem frozenTritPort_cosine_mass_zero {r : ℝ} (hr : 1215≤r)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (hgap : ∀ x, |x|≤(2/5:ℝ)+17/1024 → g x=0) (y : ℝ) :
    (∫ tau : ℝ,compactCosineTransform (frozenTritPort r g) (tau-y))=0 :=
  frozenCosine_center_mass_zero
    (frozenTritPort_contDiff r hg) (frozenTritPort_compact r hc)
    (frozenTritPort_even r g)
    (frozenTritPort_zero_near_origin hr hgap 0 (by norm_num)) y

-- The extended cluster is literally the same original SameOrd fibre,
-- using original zeroHeightDefect (and thus its multiplicity).
def QuarticFourFrozenPrimeAperture.extendedZeroDefect
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) (rho : Zeros) : ℝ :=
  A.W.poleTwo*zeroHeightDefect A.half (t/16) rho-
    A.W.poleHalf*zeroHeightDefect A.two (t/16) rho

def QuarticFourFrozenPrimeAperture.zeroIncrement
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) (rho : Zeros) : ℝ :=
  A.extendedZeroDefect rho-A.W.combinedZeroHeightDefect rho

theorem QuarticFourFrozenPrimeAperture.extendedZeroDefect_summable
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) :
    Summable (fun z : SameOrd t => A.extendedZeroDefect (z : Zeros)) := by
  have h1 := summable_zeroHeightDefect A.halfSmooth A.halfCompact A.halfEven t (t/16)
  have h2 := summable_zeroHeightDefect A.twoSmooth A.twoCompact A.twoEven t (t/16)
  exact (h1.mul_left A.W.poleTwo).sub (h2.mul_left A.W.poleHalf)

theorem QuarticFourFrozenPrimeAperture.extendedCluster_eq_tsum
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) :
    A.channel clusterHeightDefect=
      ∑' z : SameOrd t,A.extendedZeroDefect (z : Zeros) := by
  have h1 := summable_zeroHeightDefect A.halfSmooth A.halfCompact A.halfEven t (t/16)
  have h2 := summable_zeroHeightDefect A.twoSmooth A.twoCompact A.twoEven t (t/16)
  unfold QuarticFourFrozenPrimeAperture.channel
    QuarticFourFrozenPrimeAperture.extendedZeroDefect
  rw [clusterHeightDefect_eq_tsum A.halfSmooth A.halfCompact A.halfEven t (t/16),
    clusterHeightDefect_eq_tsum A.twoSmooth A.twoCompact A.twoEven t (t/16),
    ← tsum_mul_left,← tsum_mul_left]
  exact ((h1.mul_left A.W.poleTwo).tsum_sub (h2.mul_left A.W.poleHalf)).symm

theorem QuarticFourFrozenPrimeAperture.zeroIncrement_summable
    {t : ℝ} (ht : 0<t) (A : QuarticFourFrozenPrimeAperture t) :
    Summable (fun z : SameOrd t => A.zeroIncrement (z : Zeros)) :=
  A.extendedZeroDefect_summable.sub (A.W.combinedSource_summable ht)

theorem QuarticFourFrozenPrimeAperture.clusterIncrement_eq_tsum
    {t : ℝ} (ht : 0<t) (A : QuarticFourFrozenPrimeAperture t) :
    A.increment clusterHeightDefect=
      ∑' z : SameOrd t,A.zeroIncrement (z : Zeros) := by
  unfold QuarticFourFrozenPrimeAperture.increment
  rw [A.extendedCluster_eq_tsum,A.baseCluster_eq_original,A.W.combinedCluster_eq_tsum ht]
  exact (A.extendedZeroDefect_summable.tsum_sub (A.W.combinedSource_summable ht)).symm

-- Relative cluster bound retains every actual multiplicity and requires
-- no separate logarithmic census. The atom inequality must be paid by
-- the actual port estimate; it is not silently replaced by a count.
theorem QuarticFourFrozenPrimeAperture.clusterIncrement_relative
    {t eta : ℝ} (ht : 0<t) (heta : 0≤eta)
    (A : QuarticFourFrozenPrimeAperture t)
    (hAtom : ∀ z : SameOrd t, |A.zeroIncrement (z : Zeros)|≤
      eta*A.W.combinedZeroHeightDefect (z : Zeros)) :
    |A.increment clusterHeightDefect|≤eta*A.W.combinedCluster := by
  rw [A.clusterIncrement_eq_tsum ht,A.W.combinedCluster_eq_tsum ht]
  have hs := A.zeroIncrement_summable ht
  have hb := (A.W.combinedSource_summable ht).mul_left eta
  have ha : Summable (fun z : SameOrd t => |A.zeroIncrement (z : Zeros)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hAtom hb
  calc
    _≤ ∑' z : SameOrd t, |A.zeroIncrement (z : Zeros)| := by
      have hnorm : Summable (fun z : SameOrd t => ‖A.zeroIncrement (z : Zeros)‖) := by
        simpa only [Real.norm_eq_abs] using ha
      simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hnorm)
    _≤ ∑' z : SameOrd t, eta*A.W.combinedZeroHeightDefect (z : Zeros) :=
      Summable.tsum_le_tsum hAtom ha hb
    _=_ := tsum_mul_left

-- Reverse inequality: completed signed source can change the old
-- cluster only by the actual relative correction, independently of
-- how large the individual prime and off-ordinate channels are.
theorem QuarticFourFrozenPrimeAperture.completed_source_relative
    {t eta : ℝ} (ht : 200≤t) (heta : 0≤eta)
    (A : QuarticFourFrozenPrimeAperture t)
    (hAtom : ∀ z : SameOrd t, |A.zeroIncrement (z : Zeros)|≤
      eta*A.W.combinedZeroHeightDefect (z : Zeros)) :
    |A.increment offOrdProjectiveDefect+
      A.channel primeProjectiveDefect+A.increment gammaProjectiveDefect|
      ≤eta*A.W.combinedCluster := by
  rw [A.signed_increment_exact ht]
  exact A.clusterIncrement_relative (by linarith) heta hAtom

#print axioms frozenTritPort_zero_near_origin
#print axioms frozenTritPort_cosine_mass_zero
#print axioms QuarticFourFrozenPrimeAperture.extendedZeroDefect_summable
#print axioms QuarticFourFrozenPrimeAperture.extendedCluster_eq_tsum
#print axioms QuarticFourFrozenPrimeAperture.zeroIncrement_summable
#print axioms QuarticFourFrozenPrimeAperture.clusterIncrement_eq_tsum
#print axioms QuarticFourFrozenPrimeAperture.clusterIncrement_relative
#print axioms QuarticFourFrozenPrimeAperture.completed_source_relative



-- Explicit physical coefficient budget: an even tenth-order port
-- change is small RELATIVE to the original quartic target at every
-- displacement, including arbitrarily small nonzero a.
def frozenPortRelativeCap (r : ℝ) : ℝ :=
  100*(2889728/15)/(64*r^9)

theorem frozenPort_relative_atom {r a base delta : ℝ}
    (hr : 0<r) (ha : |a|≤1/2)
    (hb : a^4/(100*r^6)≤base)
    (hd : |delta|≤(2889728/15:ℝ)*|a|^10/r^15) :
    |delta|≤frozenPortRelativeCap r*base := by
  have h6 : |a|^6≤(1/64:ℝ) := by
    calc
      _≤(1/2:ℝ)^6 := pow_le_pow_left₀ (abs_nonneg _) ha 6
      _=_ := by norm_num
  have h4 : |a|^4=a^4 := by
    calc
      _=(|a|^2)^2 := by ring
      _=(a^2)^2 := by rw [sq_abs]
      _=_ := by ring
  have h10 : |a|^10≤a^4/64 := by
    calc
      _=|a|^4*|a|^6 := by ring
      _≤|a|^4*(1/64:ℝ) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _=_ := by rw [h4]; ring
  have hK : 0≤(2889728/15:ℝ)/r^15 := by positivity
  have hcap : 0≤frozenPortRelativeCap r := by
    unfold frozenPortRelativeCap
    positivity
  calc
    _≤(2889728/15:ℝ)*|a|^10/r^15 := hd
    _≤(2889728/15:ℝ)*(a^4/64)/r^15 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h10 (by norm_num)
    _=frozenPortRelativeCap r*(a^4/(100*r^6)) := by
      unfold frozenPortRelativeCap
      field_simp [hr.ne'] <;> ring
    _≤_ := mul_le_mul_of_nonneg_left hb hcap

def QuarticFourFrozenPrimeAperture.physicalHeightIncrement
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) (a : ℝ) : ℝ :=
  A.W.poleTwo*heightDefect A.half (t/16) a 0-
    A.W.poleHalf*heightDefect A.two (t/16) a 0-
    A.W.physicalCombinedHeightDefect a

theorem QuarticFourFrozenPrimeAperture.zeroIncrement_eq_mult
    {t : ℝ} (A : QuarticFourFrozenPrimeAperture t) (rho : Zeros) :
    A.zeroIncrement rho=
      ((zetaZeroConfig).mult (rho : ℂ):ℝ)*A.physicalHeightIncrement (heightOf rho) := by
  unfold QuarticFourFrozenPrimeAperture.zeroIncrement
    QuarticFourFrozenPrimeAperture.extendedZeroDefect
    QuarticFourFrozenPrimeAperture.physicalHeightIncrement
    QuarticFourSignedPolePair.combinedZeroHeightDefect zeroHeightDefect
  ring

-- Consume the actual selected-W floor and the complex even-jet bound
-- on the SAME physicalHeightIncrement. These two analytic inputs still
-- require kernel proof; summing this estimate incurs no new count.
theorem QuarticFourFrozenPrimeAperture.completed_source_relative_explicit
    {t : ℝ} (ht : 19440≤t) (A : QuarticFourFrozenPrimeAperture t)
    (hbase : ∀ rho : Zeros, heightOf rho^4/(100*(t/16)^6)≤
      A.W.physicalCombinedHeightDefect (heightOf rho))
    (hport : ∀ rho : Zeros, |A.physicalHeightIncrement (heightOf rho)|≤
      (2889728/15:ℝ)*|heightOf rho|^10/(t/16)^15) :
    |A.increment offOrdProjectiveDefect+A.channel primeProjectiveDefect+
      A.increment gammaProjectiveDefect|≤
      frozenPortRelativeCap (t/16)*A.W.combinedCluster := by
  have hr : 0<t/16 := by linarith
  apply A.completed_source_relative (by linarith)
    (by unfold frozenPortRelativeCap; positivity)
  intro z
  rw [A.zeroIncrement_eq_mult,abs_mul,abs_of_nonneg (by positivity)]
  unfold QuarticFourSignedPolePair.combinedZeroHeightDefect
  calc
    _≤((zetaZeroConfig).mult ((z:Zeros):ℂ):ℝ)*
        (frozenPortRelativeCap (t/16)*A.W.physicalCombinedHeightDefect
          (heightOf (z:Zeros))) :=
      mul_le_mul_of_nonneg_left
        (frozenPort_relative_atom hr (zetaZero_height_abs_le_half (z:Zeros))
          (hbase (z:Zeros)) (hport (z:Zeros))) (by positivity)
    _=_ := by ring

#print axioms frozenPort_relative_atom
#print axioms QuarticFourFrozenPrimeAperture.zeroIncrement_eq_mult
#print axioms QuarticFourFrozenPrimeAperture.completed_source_relative_explicit

end Synthesis
