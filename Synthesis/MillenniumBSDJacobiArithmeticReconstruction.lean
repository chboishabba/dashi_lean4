import Synthesis.MillenniumBSDJacobiEta32Reduction
import Synthesis.MillenniumBSDGlobalCoefficientReconstruction
import Synthesis.MillenniumBSDCMSplitPrimeCanonicalWitness
import Synthesis.MillenniumBSDCMInertCharacterSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# CM Jacobi coefficient local-to-global reconstruction

The q-series seam should not ask for arbitrary coefficient equality as an
opaque theorem.  The Jacobi convolution is itself a global arithmetic
coefficient system.  Equality with the elliptic L-function follows once that
system has the same compatible local data:

* coprime multiplicativity;
* the same odd-prime coefficient;
* the same good-prime second-order recurrence;
* the same additive p=2 prime-power coefficients.

Unique factorization then reconstructs every global coefficient.

This file pays the reconstruction compiler.  The remaining CM-theta
mathematics is precisely to prove those local/compatibility properties for the
explicit Jacobi convolution.
-/

namespace Synthesis.Millennium.BSD

open ArithmeticFunction PowerSeries

/-- The finite Jacobi convolution already produced by the two q-product
factors, packaged as a named coefficient function. -/
noncomputable def cmJacobiArithmeticCoefficient (N : ℕ) : ℂ :=
  ∑ ij in Finset.Nat.antidiagonal N,
    cmJacobiOddCoeff ij.1 * cmJacobiEvenCoeff ij.2

@[simp] theorem cmJacobiArithmeticCoefficient_zero :
    cmJacobiArithmeticCoefficient 0 = 0 := by
  simp [cmJacobiArithmeticCoefficient, cmJacobiOddCoeff, cmJacobiEvenCoeff]

theorem cmJacobiArithmeticCoefficient_eq_productCoeff (N : ℕ) :
    cmJacobiArithmeticCoefficient N =
      (cmJacobiOddSeries * cmJacobiEvenSeries).coeff N := by
  rw [cmJacobiProduct_coeff]
  rfl

/-- The Jacobi theta coefficient sequence as an arithmetic function. -/
noncomputable def cmJacobiArithmeticFunction : ArithmeticFunction ℂ where
  toFun := cmJacobiArithmeticCoefficient
  map_zero' := cmJacobiArithmeticCoefficient_zero

@[simp] theorem cmJacobiArithmeticFunction_apply (N : ℕ) :
    cmJacobiArithmeticFunction N = cmJacobiArithmeticCoefficient N := rfl

/-- The already-constructed elliptic coefficients, viewed on the same complex
arithmetic-function carrier. -/
noncomputable def cmEllipticComplexArithmeticFunction : ArithmeticFunction ℂ where
  toFun := cmEllipticCoefficientComplex
  map_zero' := by
    simp [cmEllipticCoefficientComplex, cmAllNCoefficient_zero]

@[simp] theorem cmEllipticComplexArithmeticFunction_apply (N : ℕ) :
    cmEllipticComplexArithmeticFunction N = cmEllipticCoefficientComplex N := rfl

theorem cmEllipticComplexArithmeticFunction_isMultiplicative :
    cmEllipticComplexArithmeticFunction.IsMultiplicative := by
  constructor
  · simp [cmEllipticComplexArithmeticFunction, cmEllipticCoefficientComplex,
      cmAllNCoefficient_one]
  · intro m n hmn
    simp only [cmEllipticComplexArithmeticFunction_apply,
      cmEllipticCoefficientComplex]
    rw [cmAllNCoefficient_coprime_mul hmn]
    push_cast
    rfl

/-- J3a: the CM/Jacobi coefficient system glues coprime local pieces
multiplicatively. -/
def JacobiArithmeticMultiplicativity : Prop :=
  cmJacobiArithmeticFunction.IsMultiplicative

/-- J3b: at each odd prime, the first Jacobi local coefficient is the actual
elliptic Frobenius coefficient.  The split-prime sign theorem and inert-prime
vanishing are the already-paid data expected to discharge this producer. -/
def JacobiOddPrimeAgreement : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    cmJacobiArithmeticFunction p =
      ((@frobeniusCoefficient p ⟨hp⟩ : ℤ) : ℂ)

/-- The only nontrivial prime-value owner after paying inert-prime support. -/
def JacobiSplitPrimeAgreement : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 1),
    cmJacobiArithmeticFunction p =
      ((@frobeniusCoefficient p ⟨hp⟩ : ℤ) : ℂ)

theorem cmJacobiOddCoeff_ne_zero_exists_square
    {N : ℕ} (h : cmJacobiOddCoeff N ≠ 0) :
    ∃ r : ℕ, (2 * r + 1) ^ 2 = N := by
  by_contra hnone
  push_neg at hnone
  apply h
  unfold cmJacobiOddCoeff
  apply Finset.sum_eq_zero
  intro r hr
  simp [hnone r]

theorem cmJacobiEvenCoeff_ne_zero_exists_square
    {N : ℕ} (hN0 : N ≠ 0) (h : cmJacobiEvenCoeff N ≠ 0) :
    ∃ s : ℕ, 0 < s ∧ 4 * s ^ 2 = N := by
  by_contra hnone
  push_neg at hnone
  apply h
  unfold cmJacobiEvenCoeff
  rw [if_neg hN0, zero_add]
  apply Finset.sum_eq_zero
  intro s hs
  by_cases hs0 : 0 < s
  · have hsq : 4 * s ^ 2 ≠ N := hnone s hs0
    simp [hs0, hsq]
  · simp [hs0]

theorem cmJacobiOddCoeff_canonicalSquare (r : ℕ) :
    cmJacobiOddCoeff ((2 * r + 1) ^ 2) =
      ((-1 : ℂ) ^ r) * (2 * r + 1) := by
  unfold cmJacobiOddCoeff
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' hr' hne
    have hsq : (2 * r' + 1) ^ 2 ≠ (2 * r + 1) ^ 2 := by
      intro h
      have hbase : 2 * r' + 1 = 2 * r + 1 :=
        Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h
      exact hne (by omega)
    simp [hsq]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range]
    nlinarith

theorem cmJacobiEvenCoeff_canonicalSquare
    {s : ℕ} (hs : 0 < s) :
    cmJacobiEvenCoeff (4 * s ^ 2) =
      2 * ((-1 : ℂ) ^ s) := by
  unfold cmJacobiEvenCoeff
  have hN0 : 4 * s ^ 2 ≠ 0 := by positivity
  rw [if_neg hN0, zero_add, Finset.sum_eq_single s]
  · simp [hs]
  · intro s' hs' hne
    have hsq : 4 * s' ^ 2 ≠ 4 * s ^ 2 := by
      intro h
      have h' : s' ^ 2 = s ^ 2 := by omega
      have : s' = s :=
        Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h'
      exact hne this
    simp [hsq]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range]
    nlinarith

theorem splitPrimeCanonicalCompanion_pos
    {p r s : ℕ} (hp : p.Prime)
    (hrep : p = (2 * r + 1) ^ 2 + 4 * s ^ 2) :
    0 < s := by
  by_contra hs
  have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
  apply hp.not_isSquare
  refine ⟨2 * r + 1, ?_⟩
  simpa [hs0, pow_two] using hrep

/-- At a split prime the finite Jacobi convolution has exactly one surviving
odd-square/even-square representation, namely the canonical one. -/
theorem cmJacobiArithmeticCoefficient_splitPrime
    {p r s : ℕ} (hp : p.Prime)
    (hrep : p = (2 * r + 1) ^ 2 + 4 * s ^ 2) :
    cmJacobiArithmeticCoefficient p =
      (2 : ℂ) * ((-1 : ℂ) ^ (r + s)) * (2 * r + 1) := by
  let I : ℕ := (2 * r + 1) ^ 2
  let J : ℕ := 4 * s ^ 2
  have hs : 0 < s := splitPrimeCanonicalCompanion_pos hp hrep
  have hmem : (I, J) ∈ Finset.Nat.antidiagonal p := by
    rw [Finset.mem_antidiagonal]
    simpa [I, J] using hrep.symm
  unfold cmJacobiArithmeticCoefficient
  rw [Finset.sum_eq_single_of_mem (I, J) hmem]
  · rw [cmJacobiOddCoeff_canonicalSquare r,
      cmJacobiEvenCoeff_canonicalSquare hs]
    dsimp [I, J]
    rw [pow_add]
    ring
  · rintro ⟨i,j⟩ hij hne
    simp only [Prod.fst, Prod.snd]
    by_cases hi0 : cmJacobiOddCoeff i = 0
    · simp [hi0]
    by_cases hj0 : cmJacobiEvenCoeff j = 0
    · simp [hj0]
    obtain ⟨r', hr'⟩ := cmJacobiOddCoeff_ne_zero_exists_square hi0
    have hjne : j ≠ 0 := by
      intro hj
      subst j
      have hip : i = p := by
        simpa using Finset.mem_antidiagonal.mp hij
      apply hp.not_isSquare
      refine ⟨2 * r' + 1, ?_⟩
      simpa [hip, pow_two] using hr'.symm
    obtain ⟨s', hs'pos, hs'⟩ :=
      cmJacobiEvenCoeff_ne_zero_exists_square hjne hj0
    have hsum : i + j = p := Finset.mem_antidiagonal.mp hij
    have hrep' : p = (2 * r' + 1) ^ 2 + 4 * s' ^ 2 := by
      omega
    have hrs := splitPrimeCanonicalCoordinates_unique hp hrep hrep'
    rcases hrs with ⟨rfl, rfl⟩
    apply hne
    ext <;> simp [I, J, hr', hs']

/-- The split-prime Jacobi coefficient is already the signed elliptic trace. -/
theorem jacobi_splitPrimeAgreement_paid :
    JacobiSplitPrimeAgreement := by
  intro p hp hmod
  obtain ⟨w⟩ := splitPrimeCanonicalWitness_of_mod_four_eq_one hp hmod
  rw [cmJacobiArithmeticFunction_apply,
    cmJacobiArithmeticCoefficient_splitPrime hp w.normExact]
  letI : Fact p.Prime := ⟨hp⟩
  rw [split_frobenius_signed hp w.normExact hmod]
  push_cast
  ring

/-- J3c: the Jacobi prime-power coefficients obey the same degree-two Euler
recurrence as the elliptic coefficients at every odd prime. -/
def JacobiOddPrimePowerRecurrence : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → ∀ k : ℕ,
    cmJacobiArithmeticFunction (p ^ (k + 2)) =
      ((@frobeniusCoefficient p ⟨hp⟩ : ℤ) : ℂ) *
          cmJacobiArithmeticFunction (p ^ (k + 1))
        - (p : ℂ) * cmJacobiArithmeticFunction (p ^ k)

theorem cmJacobiOddCoeff_eq_zero_of_even
    {N : ℕ} (hN : Even N) :
    cmJacobiOddCoeff N = 0 := by
  unfold cmJacobiOddCoeff
  apply Finset.sum_eq_zero
  intro r hr
  split_ifs with hsq
  · have hodd : Odd ((2 * r + 1) ^ 2) :=
      (odd_two_mul_add_one r).pow
    have hoddN : Odd N := by simpa [hsq] using hodd
    rcases hN with ⟨a, ha⟩
    rcases hoddN with ⟨b, hb⟩
    omega
  · rfl

theorem cmJacobiEvenCoeff_eq_zero_of_odd
    {N : ℕ} (hN : Odd N) :
    cmJacobiEvenCoeff N = 0 := by
  unfold cmJacobiEvenCoeff
  have hN0 : N ≠ 0 := by
    intro h
    subst N
    simpa using hN
  rw [if_neg hN0, zero_add]
  apply Finset.sum_eq_zero
  intro s hs
  split_ifs with hterm
  · rcases hterm with ⟨hspos, hsq⟩
    have heven : Even (4 * s ^ 2) := by
      exact ⟨2 * s ^ 2, by ring⟩
    have hevenN : Even N := by simpa [hsq] using heven
    rcases hevenN with ⟨a, ha⟩
    rcases hN with ⟨b, hb⟩
    omega
  · rfl

theorem cmJacobiArithmeticCoefficient_eq_zero_of_even
    {N : ℕ} (hN : Even N) :
    cmJacobiArithmeticCoefficient N = 0 := by
  unfold cmJacobiArithmeticCoefficient
  apply Finset.sum_eq_zero
  intro ij hij
  rcases ij with ⟨i,j⟩
  have hijsum : i + j = N := by
    simpa using Finset.mem_antidiagonal.mp hij
  rcases Nat.even_or_odd i with hi | hi
  · rw [cmJacobiOddCoeff_eq_zero_of_even hi, zero_mul]
  · have hj : Odd j := by
      rcases hN with ⟨n, hn⟩
      rcases hi with ⟨a, ha⟩
      refine ⟨n - a - 1, ?_⟩
      omega
    rw [cmJacobiEvenCoeff_eq_zero_of_odd hj, mul_zero]

theorem cmJacobiOddCoeff_eq_zero_of_mod_four_ne_one
    {N : ℕ} (hN : N % 4 ≠ 1) :
    cmJacobiOddCoeff N = 0 := by
  unfold cmJacobiOddCoeff
  apply Finset.sum_eq_zero
  intro r hr
  split_ifs with hsq
  · have hsquare : (2 * r + 1) ^ 2 % 4 = 1 := by
      have hid : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
      rw [hid]
      omega
    exact (hN (by simpa [hsq] using hsquare)).elim
  · rfl

theorem cmJacobiEvenCoeff_eq_zero_of_mod_four_ne_zero
    {N : ℕ} (hN : N % 4 ≠ 0) :
    cmJacobiEvenCoeff N = 0 := by
  unfold cmJacobiEvenCoeff
  have hN0 : N ≠ 0 := by
    intro h
    subst N
    exact hN (by norm_num)
  rw [if_neg hN0, zero_add]
  apply Finset.sum_eq_zero
  intro s hs
  split_ifs with hterm
  · rcases hterm with ⟨hspos, hsq⟩
    apply (hN ?_).elim
    rw [← hsq]
    omega
  · rfl

/-- The full Jacobi convolution is supported on the CM residue class
N ≡ 1 (mod 4). -/
theorem cmJacobiArithmeticCoefficient_eq_zero_of_mod_four_ne_one
    {N : ℕ} (hN : N % 4 ≠ 1) :
    cmJacobiArithmeticCoefficient N = 0 := by
  unfold cmJacobiArithmeticCoefficient
  apply Finset.sum_eq_zero
  intro ij hij
  rcases ij with ⟨i,j⟩
  have hijsum : i + j = N := by
    simpa using Finset.mem_antidiagonal.mp hij
  by_cases hi : i % 4 = 1
  · by_cases hj : j % 4 = 0
    · exfalso
      apply hN
      rw [← hijsum, Nat.add_mod, hi, hj]
      norm_num
    · rw [cmJacobiEvenCoeff_eq_zero_of_mod_four_ne_zero hj, mul_zero]
  · rw [cmJacobiOddCoeff_eq_zero_of_mod_four_ne_one hi, zero_mul]

theorem jacobi_inertPrimeAgreement_paid
    {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    cmJacobiArithmeticFunction p =
      ((@frobeniusCoefficient p ⟨hp⟩ : ℤ) : ℂ) := by
  have hj : cmJacobiArithmeticFunction p = 0 := by
    exact cmJacobiArithmeticCoefficient_eq_zero_of_mod_four_ne_one (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  have he : frobeniusCoefficient p = 0 :=
    inert_frobeniusCoefficient_eq_zero hmod
  rw [hj, he]
  norm_num

theorem jacobiOddPrimeAgreement_of_split
    (hsplit : JacobiSplitPrimeAgreement) :
    JacobiOddPrimeAgreement := by
  intro p hp hp2
  rcases (Nat.odd_mod_four_iff.mp
      (hp.eq_two_or_odd.resolve_left hp2)) with h1 | h3
  · exact hsplit p hp h1
  · exact jacobi_inertPrimeAgreement_paid hp h3

@[simp] theorem cmJacobiArithmeticFunction_one :
    cmJacobiArithmeticFunction 1 = 1 := by
  simp [cmJacobiArithmeticFunction, cmJacobiArithmeticCoefficient,
    cmJacobiOddCoeff, cmJacobiEvenCoeff]

/-- J3d: the Jacobi system has the already-known additive local behavior at
the bad prime 2. -/
def JacobiTwoPowerAgreement : Prop :=
  ∀ k : ℕ,
    cmJacobiArithmeticFunction (2 ^ k) =
      if k = 0 then 1 else 0

theorem jacobiTwoPowerAgreement_paid :
    JacobiTwoPowerAgreement := by
  intro k
  rcases k with _ | k
  · simp
  · rw [if_neg (Nat.succ_ne_zero k)]
    have heven : Even (2 ^ (k + 1)) := by
      refine ⟨2 ^ k, ?_⟩
      simp [pow_succ, two_mul]
    exact cmJacobiArithmeticCoefficient_eq_zero_of_even heven


/-! Inert local Euler factor on the actual Jacobi convolution.
The norm argument uses the existing nonsquare-of-minus-one theorem;
there is no supplied prime-power coefficient law. Attribution: classical
Gaussian norm factorization, DASHI explicit Jacobi coordinate transport. -/

theorem inert_norm_dvd_both {p a b : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (h : p ∣ a ^ 2 + b ^ 2) :
    p ∣ a ∧ p ∣ b := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 := by
    exact_mod_cast ((ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).2 h)
  have hb : (b : ZMod p) = 0 := by
    by_contra hne
    apply inert_neg_one_nonsquare (p := p) hmod
    refine ⟨(a : ZMod p) / (b : ZMod p), ?_⟩
    have ha : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := by
      exact eq_neg_of_add_eq_zero_left hz
    rw [← pow_two, div_pow, ha, neg_div, div_self (pow_ne_zero _ hne)]
  have ha : (a : ZMod p) = 0 := by
    rw [hb, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hz
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz
  exact ⟨(ZMod.natCast_eq_zero_iff a p).1 ha,
    (ZMod.natCast_eq_zero_iff b p).1 hb⟩

/-- For inert p, a norm p^(2k) has only the two axis representations.
The recursive inverse divides BOTH coordinates, so no norm-only
identification loses the sign/orientation data. -/
theorem inert_even_power_norm_axes {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (k : ℕ) (a b : ℕ)
    (h : a ^ 2 + b ^ 2 = p ^ (2 * k)) :
    (a = p ^ k ∧ b = 0) ∨ (a = 0 ∧ b = p ^ k) := by
  induction k generalizing a b with
  | zero =>
    simp only [mul_zero, pow_zero] at h
    have ha : a ≤ 1 := by nlinarith
    have hb : b ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases b <;> norm_num at h ⊢
  | succ k ih =>
    have hpow : p ^ (2 * (k + 1)) = p ^ 2 * p ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
    have hd : p ∣ a ^ 2 + b ^ 2 := by
      rw [h, hpow, pow_two, mul_assoc]
      exact dvd_mul_right p _
    obtain ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ := inert_norm_dvd_both hp hmod hd
    have heq : p ^ 2 * (a' ^ 2 + b' ^ 2) = p ^ 2 * p ^ (2 * k) := by
      calc
        p ^ 2 * (a' ^ 2 + b' ^ 2) = a ^ 2 + b ^ 2 := by rw [ha,hb]; ring
        _ = p ^ 2 * p ^ (2 * k) := h.trans hpow
    have hsmall := mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) heq
    rcases ih a' b' hsmall with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · left
      simp [ha,hb,ha',hb',pow_succ,mul_comm]
    · right
      simp [ha,hb,ha',hb',pow_succ,mul_comm]

theorem inert_pow_mod_four {p : ℕ} (hmod : p % 4 = 3) (k : ℕ) :
    p ^ k % 4 = if Even k then 1 else 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hmod]
    rcases Nat.even_or_odd k with he | ho
    · have hnot : ¬ Even (k + 1) := by
        rcases he with ⟨a,ha⟩
        rintro ⟨b,hb⟩
        omega
      simp [he,hnot]
    · have hnot : ¬ Even k := by
        rcases ho with ⟨a,ha⟩
        rintro ⟨b,hb⟩
        omega
      have hs : Even (k + 1) := by
        rcases ho with ⟨a,ha⟩
        exact ⟨a+1, by omega⟩
      simp [hnot,hs]

theorem inert_odd_power_jacobi_zero {p : ℕ}
    (hmod : p % 4 = 3) (k : ℕ) :
    cmJacobiArithmeticFunction (p ^ (2*k+1)) = 0 := by
  apply cmJacobiArithmeticCoefficient_eq_zero_of_mod_four_ne_one
  rw [inert_pow_mod_four hmod]
  have hnot : ¬ Even (2*k+1) := by rintro ⟨a,ha⟩; omega
  simp [hnot]

/-- The unique surviving pair of Jacobi indices is (p^(2k),0).
Its signed odd coordinate is the exact coefficient (-p)^k. -/
theorem inert_even_power_jacobi {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (k : ℕ) :
    cmJacobiArithmeticFunction (p ^ (2*k)) = (-(p : ℂ)) ^ k := by
  let N := p ^ (2*k)
  have hmodk := inert_pow_mod_four hmod k
  have hodd : Odd (p ^ k) := by
    rcases Nat.even_or_odd k with he | ho
    · have h : p ^ k % 4 = 1 := by simpa [he] using hmodk
      exact ⟨p^k/2, by omega⟩
    · have hnot : ¬ Even k := by
        rcases ho with ⟨a,ha⟩
        rintro ⟨b,hb⟩
        omega
      have h : p ^ k % 4 = 3 := by simpa [hnot] using hmodk
      exact ⟨p^k/2, by omega⟩
  obtain ⟨r,hr⟩ := hodd
  have hcoord : p^k = 2*r+1 := by omega
  have hN : N = (2*r+1)^2 := by
    dsimp [N]
    rw [show 2*k = k*2 by omega,pow_mul,hcoord]
  change cmJacobiArithmeticCoefficient N = _
  unfold cmJacobiArithmeticCoefficient
  have hmem : (N,0) ∈ Finset.Nat.antidiagonal N := by simp
  rw [Finset.sum_eq_single_of_mem (N,0) hmem]
  · simp only [Prod.fst,Prod.snd]
    have hz : cmJacobiEvenCoeff 0 = 1 := by simp [cmJacobiEvenCoeff]
    rw [hz,mul_one,hN,cmJacobiOddCoeff_canonicalSquare]
    have hparity : Even r ↔ Even k := by
      constructor
      · intro he
        by_contra hk
        rw [if_neg hk,hcoord] at hmodk
        rcases he with ⟨a,ha⟩
        omega
      · intro hk
        rw [if_pos hk,hcoord] at hmodk
        exact ⟨r/2, by omega⟩
    have hsign : (-1 : ℂ)^r = (-1 : ℂ)^k := neg_one_pow_congr hparity
    have hc : (p : ℂ)^k = (2*r+1 : ℂ) := by exact_mod_cast hcoord
    rw [hsign, ← hc]
    rw [show -(p : ℂ) = (-1 : ℂ)*p by ring,mul_pow]
  · rintro ⟨i,j⟩ hij hne
    simp only [Prod.fst,Prod.snd]
    by_cases hi : cmJacobiOddCoeff i = 0
    · simp [hi]
    by_cases hj : cmJacobiEvenCoeff j = 0
    · simp [hj]
    by_cases hj0 : j = 0
    · subst j
      have hiN : i = N := by simpa using Finset.mem_antidiagonal.mp hij
      exact (hne (by simp [hiN])).elim
    obtain ⟨u,hu⟩ := cmJacobiOddCoeff_ne_zero_exists_square hi
    obtain ⟨v,hv,hv2⟩ := cmJacobiEvenCoeff_ne_zero_exists_square hj0 hj
    have hsum : i+j=N := Finset.mem_antidiagonal.mp hij
    have hnorm : (2*u+1)^2 + (2*v)^2 = p^(2*k) := by
      change i+j = p^(2*k) at hsum
      rw [← hu,← hv2] at hsum
      convert hsum using 1 <;> ring
    rcases inert_even_power_norm_axes hp hmod k (2*u+1) (2*v) hnorm with haxis | haxis
    · omega
    · omega

theorem jacobi_inertPrimePowerRecurrence_paid {p : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 3) (k : ℕ) :
    cmJacobiArithmeticFunction (p ^ (k+2)) =
      ((@frobeniusCoefficient p ⟨hp⟩ : ℤ) : ℂ) *
        cmJacobiArithmeticFunction (p ^ (k+1)) -
        (p : ℂ) * cmJacobiArithmeticFunction (p ^ k) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [inert_frobeniusCoefficient_eq_zero hmod]
  simp only [Int.cast_zero,zero_mul,zero_sub]
  rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
  · have hk : k = 2*j := by omega
    rw [hk,show 2*j+2=2*(j+1) by omega,
      inert_even_power_jacobi hp hmod (j+1),inert_even_power_jacobi hp hmod j,pow_succ]
    ring
  · have hk : k = 2*j+1 := by omega
    rw [hk,show 2*j+1+2=2*(j+1)+1 by omega,
      inert_odd_power_jacobi_zero hmod (j+1),inert_odd_power_jacobi_zero hmod j]
    simp

/-- Internal four-field record consumed by the generic reconstruction compiler. -/
structure JacobiLocalReconstructionData : Prop where
  multiplicative : JacobiArithmeticMultiplicativity
  oddPrime : JacobiOddPrimeAgreement
  oddPrimePowerRecurrence : JacobiOddPrimePowerRecurrence
  twoPower : JacobiTwoPowerAgreement

/-- Prize-facing J3 input after paying all prime values internally.
Only the two genuinely global CM-theta compatibility laws remain:
multiplicativity and the good-prime second-order recurrence. -/
structure JacobiCMReconstructionData : Prop where
  multiplicative : JacobiArithmeticMultiplicativity
  oddPrimePowerRecurrence : JacobiOddPrimePowerRecurrence

theorem JacobiCMReconstructionData.oddPrime
    (_h : JacobiCMReconstructionData) :
    JacobiOddPrimeAgreement :=
  jacobiOddPrimeAgreement_of_split jacobi_splitPrimeAgreement_paid

theorem JacobiCMReconstructionData.toLocalData
    (h : JacobiCMReconstructionData) :
    JacobiLocalReconstructionData where
  multiplicative := h.multiplicative
  oddPrime := h.oddPrime
  oddPrimePowerRecurrence := h.oddPrimePowerRecurrence
  twoPower := jacobiTwoPowerAgreement_paid

/-- Local equality at every prime power follows from prime agreement plus the
shared recurrence; p=2 is dispatched separately. -/
theorem cmJacobi_primePower_eq_elliptic
    (h : JacobiLocalReconstructionData)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cmJacobiArithmeticFunction (p ^ k) =
      cmEllipticComplexArithmeticFunction (p ^ k) := by
  by_cases hp2 : p = 2
  · subst p
    rw [cmEllipticComplexArithmeticFunction_apply,
      cmEllipticCoefficientComplex, cmAllNCoefficient_twoPower]
    exact h.twoPower k
  · letI : Fact p.Prime := ⟨hp⟩
    rw [cmEllipticComplexArithmeticFunction_apply,
      cmEllipticCoefficientComplex, cmAllNCoefficient_odd_primePower hp2]
    induction k using Nat.twoStepInduction with
    | zero =>
        simpa using h.multiplicative.1
    | one =>
        simpa [explicitPrimePowerCoefficient_one] using h.oddPrime p hp hp2
    | more n h0 h1 =>
        rw [explicitPrimePowerCoefficient_recurrence]
        rw [h.oddPrimePowerRecurrence p hp hp2 n, h1, h0]
        push_cast
        rfl

/-- Unique factorization is the local-to-global reconstruction compiler:
matching every prime-power local piece of two multiplicative arithmetic
functions forces equality at every positive integer. -/
theorem cmJacobiArithmeticFunction_eq_elliptic_of_localData
    (h : JacobiLocalReconstructionData)
    {N : ℕ} (hN : 0 < N) :
    cmJacobiArithmeticFunction N =
      cmEllipticComplexArithmeticFunction N := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  rw [h.multiplicative.multiplicative_factorization
      cmJacobiArithmeticFunction hN0]
  rw [cmEllipticComplexArithmeticFunction_isMultiplicative.multiplicative_factorization
      cmEllipticComplexArithmeticFunction hN0]
  apply Finsupp.prod_congr
  intro p hpSupport
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors
    (Nat.mem_primeFactors.mpr
      ⟨hN0, Nat.dvd_of_factorization_pos
        (Finsupp.mem_support_iff.mp hpSupport)⟩)
  exact cmJacobi_primePower_eq_elliptic h hpPrime (N.factorization p)

/-- The former arbitrary-N arithmetic producer is therefore compiled from the
local CM data alone. -/
theorem jacobiRepresentationMatchesElliptic_of_localData
    (h : JacobiLocalReconstructionData) :
    JacobiRepresentationMatchesElliptic := by
  intro N hN
  change cmJacobiArithmeticCoefficient N = cmEllipticCoefficientComplex N
  simpa using cmJacobiArithmeticFunction_eq_elliptic_of_localData h hN

/-- Final J3 compiler from the three substantive CM-theta producers. -/
theorem jacobiRepresentationMatchesElliptic_of_cmData
    (h : JacobiCMReconstructionData) :
    JacobiRepresentationMatchesElliptic :=
  jacobiRepresentationMatchesElliptic_of_localData h.toLocalData

/-- Machine-readable statement of the recut analytic arithmetic boundary. -/
structure JacobiArithmeticBoundaryStatus where
  localToGlobalCompilerPaid : Bool
  ellipticPrimeDataPaid : Bool
  ellipticPrimePowerRecurrencePaid : Bool
  jacobiMultiplicativityPaid : Bool
  jacobiInertPrimeAgreementPaid : Bool
  jacobiSplitPrimeAgreementPaid : Bool
  jacobiPrimePowerRecurrencePaid : Bool
  jacobiTwoPowerAgreementPaid : Bool
  deriving DecidableEq, Repr

def jacobiArithmeticBoundaryStatus : JacobiArithmeticBoundaryStatus :=
  ⟨true, true, true, false, true, true, false, true⟩

/-! Signed primary Gaussian coordinates, on the actual Jacobi sign.
The normalization is x odd, y even, x+y = 1 mod 4. It is multiplicatively
closed; conjugation preserves it. This is the orientation weld needed before
Gaussian unique factorization can be used on the Jacobi convolution.
Classical CM Hecke character normalization; DASHI explicit signed coordinates.
-/

def JacobiPrimaryCoordinate (x y : ℤ) : Prop :=
  (∃ s : ℤ, y = 2*s) ∧ (∃ t : ℤ, x+y = 4*t+1)

theorem jacobiPrimary_mul {x y u v : ℤ}
    (h : JacobiPrimaryCoordinate x y)
    (g : JacobiPrimaryCoordinate u v) :
    JacobiPrimaryCoordinate (x*u-y*v) (x*v+y*u) := by
  rcases h with ⟨⟨s,hs⟩,⟨t,ht⟩⟩
  rcases g with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  constructor
  · refine ⟨x*a+s*u, ?_⟩
    rw [hs,ha]
    ring
  · refine ⟨4*t*b+t+b-2*s*a, ?_⟩
    calc
      x*u-y*v+(x*v+y*u) = (x+y)*(u+v)-2*y*v := by ring
      _ = _ := by rw [ht,hb,hs,ha]; ring

theorem jacobiPrimary_conj {x y : ℤ}
    (h : JacobiPrimaryCoordinate x y) :
    JacobiPrimaryCoordinate x (-y) := by
  rcases h with ⟨⟨s,hs⟩,⟨t,ht⟩⟩
  constructor
  · exact ⟨-s, by rw [hs]; ring⟩
  · refine ⟨t-s, ?_⟩
    linarith

theorem jacobiPrimary_neg_excluded {x y : ℤ}
    (h : JacobiPrimaryCoordinate x y) :
    ¬ JacobiPrimaryCoordinate (-x) (-y) := by
  rintro ⟨_,⟨t,ht⟩⟩
  obtain ⟨s,hs⟩ := h.2
  omega

theorem jacobiGaussianNorm_mul (x y u v : ℤ) :
    (x*u-y*v)^2+(x*v+y*u)^2 = (x^2+y^2)*(u^2+v^2) := by ring

private theorem jacobiSign_even (k : ℕ) (h : Even k) :
    (-1 : ℤ)^k = 1 := by
  obtain ⟨j,hj⟩ := h
  rw [show k = 2*j by omega,pow_mul]
  norm_num

private theorem jacobiSign_odd (k : ℕ) (h : Odd k) :
    (-1 : ℤ)^k = -1 := by
  obtain ⟨j,hj⟩ := h
  rw [show k = 2*j+1 by omega,pow_succ,pow_mul]
  norm_num

/-- The sign in the actual odd/even Jacobi convolution is precisely the
primary Gaussian representative, not a sign assigned after norm factoring. -/
theorem jacobiSignedCoordinates_primary (r s : ℕ) :
    JacobiPrimaryCoordinate
      ((-1 : ℤ)^(r+s)*(2*(r : ℤ)+1))
      ((-1 : ℤ)^(r+s)*(2*(s : ℤ))) := by
  rcases Nat.even_or_odd (r+s) with he | ho
  · rw [jacobiSign_even _ he]
    obtain ⟨j,hj⟩ := he
    have hj' : (r : ℤ)+(s : ℤ)=2*(j : ℤ) := by exact_mod_cast (show r+s=2*j by omega)
    constructor
    · exact ⟨(s : ℤ), by ring⟩
    · exact ⟨(j : ℤ), by linarith⟩
  · rw [jacobiSign_odd _ ho]
    obtain ⟨j,hj⟩ := ho
    have hj' : (r : ℤ)+(s : ℤ)=2*(j : ℤ)+1 := by exact_mod_cast (show r+s=2*j+1 by omega)
    constructor
    · exact ⟨-(s : ℤ), by ring⟩
    · exact ⟨-(j : ℤ)-1, by linarith⟩

/-- Nonzero companion: the two conjugate primary elements give exactly
one nonzero term of the original Jacobi antidiagonal convolution. -/
theorem jacobiConjugatePair_actualWeight (r : ℕ) {s : ℕ} (hs : 0 < s) :
    cmJacobiOddCoeff ((2*r+1)^2) * cmJacobiEvenCoeff (4*s^2) =
      2 * ((-1 : ℂ)^(r+s)) * (2*r+1) := by
  rw [cmJacobiOddCoeff_canonicalSquare, cmJacobiEvenCoeff_canonicalSquare hs, pow_add]
  ring

/-- Zero imaginary coordinate is a singleton, not two conjugates. -/
theorem jacobiAxis_actualWeight (r : ℕ) :
    cmJacobiOddCoeff ((2*r+1)^2) * cmJacobiEvenCoeff 0 =
      ((-1 : ℂ)^r) * (2*r+1) := by
  have hz : cmJacobiEvenCoeff 0 = 1 := by simp [cmJacobiEvenCoeff]
  rw [cmJacobiOddCoeff_canonicalSquare,hz,mul_one]

/-- Only split-prime higher powers remain in the local Euler recurrence.
The actual inert theorem above is consumed, not exposed as an extra premise. -/
def JacobiSplitPrimePowerRecurrence : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p % 4 = 1 → ∀ k : ℕ,
    cmJacobiArithmeticFunction (p ^ (k+2)) =
      ((@frobeniusCoefficient p ⟨hp⟩ : ℤ) : ℂ) *
        cmJacobiArithmeticFunction (p ^ (k+1)) -
      (p : ℂ) * cmJacobiArithmeticFunction (p ^ k)

theorem jacobiOddPrimePowerRecurrence_of_split
    (hsplit : JacobiSplitPrimePowerRecurrence) :
    JacobiOddPrimePowerRecurrence := by
  intro p hp hp2 k
  rcases (Nat.odd_mod_four_iff.mp
      (hp.eq_two_or_odd.resolve_left hp2)) with h1 | h3
  · exact hsplit p hp h1 k
  · exact jacobi_inertPrimePowerRecurrence_paid hp h3 k

theorem jacobiRepresentationMatchesElliptic_of_split_and_mul
    (hmul : JacobiArithmeticMultiplicativity)
    (hsplit : JacobiSplitPrimePowerRecurrence) :
    JacobiRepresentationMatchesElliptic :=
  jacobiRepresentationMatchesElliptic_of_cmData
    ⟨hmul, jacobiOddPrimePowerRecurrence_of_split hsplit⟩

/-! Exact split-prime division on primary integer coordinates.
Reuse the previous split-prime uniqueness proof's Lagrange cross-product
argument, but drop the equal-norm restriction: p only divides the target norm.
No Gaussian-UFD oracle, no supplied factorization law. Classical Gaussian
division / two-square identity; DASHI signed Jacobi carrier.
-/

theorem jacobiPrimary_factor_right {a b u v : ℤ}
    (h : JacobiPrimaryCoordinate a b)
    (g : JacobiPrimaryCoordinate (a*u-b*v) (a*v+b*u)) :
    JacobiPrimaryCoordinate u v := by
  rcases h with ⟨⟨s,hs⟩,⟨t,ht⟩⟩
  rcases g with ⟨⟨z,hz⟩,⟨q,hq⟩⟩
  have haNotEven : ¬ Even a := by
    rintro ⟨w,hw⟩
    omega
  have hav : Even (a*v) := by
    refine ⟨z-s*u, ?_⟩
    calc
      a*v = (a*v+b*u)-b*u := by ring
      _ = (z-s*u)+(z-s*u) := by rw [hz,hs]; ring
  rw [Int.even_mul] at hav
  have hv : Even v := hav.resolve_left haNotEven
  constructor
  · obtain ⟨w,hw⟩ := hv
    exact ⟨w,by omega⟩
  · refine ⟨q-t*(u+v)+s*v, ?_⟩
    have he : a*u-b*v+(a*v+b*u) =
        (a+b)*(u+v)-2*b*v := by ring
    calc
      u+v = (a*u-b*v+(a*v+b*u))-(4*t*(u+v)-4*s*v) := by
        rw [he,ht,hs]
        ring
      _ = _ := by rw [hq]; ring

theorem jacobiPrimary_real_not_prime_dvd {p : ℕ} (hp : p.Prime)
    {a b : ℤ} (h : JacobiPrimaryCoordinate a b)
    (hnorm : a^2+b^2=(p : ℤ)) : ¬ (p : ℤ) ∣ a := by
  have ha : a ≠ 0 := by
    intro ha
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
    omega
  rintro ⟨k,hk⟩
  have hk0 : k ≠ 0 := by
    intro hzero
    apply ha
    simp [hk,hzero]
  have hk2 : (1 : ℤ) ≤ k^2 := by
    rcases lt_or_gt_of_ne hk0 with hn | hp'
    · have hle : k ≤ -1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -k-1 by omega) (show 0 ≤ -k+1 by omega)]
    · have hge : 1 ≤ k := by omega
      nlinarith [mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ k+1 by omega)]
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hbound : (p : ℤ)^2 ≤ a^2 := by
    rw [hk,mul_pow]
    simpa using mul_le_mul_of_nonneg_left hk2 (sq_nonneg (p : ℤ))
  nlinarith [sq_nonneg b]

/-- Actual inverse of multiplication by a primary norm-p coordinate.
The signed cross divisibility supplies both integral coordinates of the
quotient, and the quotient is automatically primary. -/
theorem jacobiPrimary_divide_of_cross {p : ℕ} (hp : p.Prime)
    {a b x y : ℤ} (hab : JacobiPrimaryCoordinate a b)
    (hxy : JacobiPrimaryCoordinate x y)
    (hnorm : a^2+b^2=(p : ℤ))
    (hcross : (p : ℤ) ∣ y*a-x*b) :
    ∃ u v : ℤ, JacobiPrimaryCoordinate u v ∧
      x=a*u-b*v ∧ y=a*v+b*u := by
  have hpInt : Prime (p : ℤ) := (Nat.prime_iff_prime_int).mp hp
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨v,hv⟩ := hcross
  have hd : (p : ℤ) ∣ a*(x*a+y*b) := by
    refine ⟨x+b*v, ?_⟩
    calc
      a*(x*a+y*b) = x*(a^2+b^2)+b*(y*a-x*b) := by ring
      _ = _ := by rw [hnorm,hv]; ring
  obtain ⟨u,hu⟩ := (hpInt.dvd_mul.mp hd).resolve_left
    (jacobiPrimary_real_not_prime_dvd hp hab hnorm)
  have hx : x=a*u-b*v := by
    apply mul_left_cancel₀ hpne
    calc
      (p : ℤ)*x = (a^2+b^2)*x := by rw [hnorm]
      _ = a*(x*a+y*b)-b*(y*a-x*b) := by ring
      _ = _ := by rw [hu,hv]; ring
  have hy : y=a*v+b*u := by
    apply mul_left_cancel₀ hpne
    calc
      (p : ℤ)*y = (a^2+b^2)*y := by rw [hnorm]
      _ = a*(y*a-x*b)+b*(x*a+y*b) := by ring
      _ = _ := by rw [hu,hv]; ring
  refine ⟨u,v,jacobiPrimary_factor_right hab ?_,hx,hy⟩
  rw [← hx,← hy]
  exact hxy

/-- Split prime divides any primary norm: at least one conjugate factor
divides the original signed coordinates. This is the actual recursive
prime-power descent, not a norm-only factorization hypothesis. -/
theorem jacobiPrimary_split_descent {p : ℕ} (hp : p.Prime)
    {a b x y : ℤ} (hab : JacobiPrimaryCoordinate a b)
    (hxy : JacobiPrimaryCoordinate x y)
    (hnorm : a^2+b^2=(p : ℤ))
    (hdvd : (p : ℤ) ∣ x^2+y^2) :
    (∃ u v : ℤ, JacobiPrimaryCoordinate u v ∧
      x=a*u-b*v ∧ y=a*v+b*u) ∨
    (∃ u v : ℤ, JacobiPrimaryCoordinate u v ∧
      x=a*u+b*v ∧ y=a*v-b*u) := by
  obtain ⟨n,hn⟩ := hdvd
  have hprod : (p : ℤ) ∣ (y*a-x*b)*(y*a+x*b) := by
    refine ⟨a^2*n-x^2, ?_⟩
    calc
      (y*a-x*b)*(y*a+x*b) =
        a^2*(x^2+y^2)-x^2*(a^2+b^2) := by ring
      _ = _ := by rw [hn,hnorm]; ring
  have hpInt : Prime (p : ℤ) := (Nat.prime_iff_prime_int).mp hp
  rcases hpInt.dvd_mul.mp hprod with hl | hr
  · exact Or.inl (jacobiPrimary_divide_of_cross hp hab hxy hnorm hl)
  · have hnorm' : a^2+(-b)^2=(p : ℤ) := by simpa using hnorm
    have hr' : (p : ℤ) ∣ y*a-x*(-b) := by
      convert hr using 1 <;> ring
    obtain ⟨u,v,hprimary,hx,hy⟩ :=
      jacobiPrimary_divide_of_cross hp (jacobiPrimary_conj hab) hxy hnorm' hr'
    exact Or.inr ⟨u,v,hprimary,by linarith,by linarith⟩

theorem jacobiPrimary_factor_unique {a b u v s t : ℤ}
    (hnorm : a^2+b^2 ≠ 0)
    (hx : a*u-b*v=a*s-b*t) (hy : a*v+b*u=a*t+b*s) :
    u=s ∧ v=t := by
  constructor
  · apply mul_left_cancel₀ hnorm
    calc
      (a^2+b^2)*u = a*(a*u-b*v)+b*(a*v+b*u) := by ring
      _ = _ := by rw [hx,hy]; ring
  · apply mul_left_cancel₀ hnorm
    calc
      (a^2+b^2)*v = a*(a*v+b*u)-b*(a*u-b*v) := by ring
      _ = _ := by rw [hx,hy]; ring

/-- Norm of the actual descended quotient; no approximation or discarded
sign is involved. -/
theorem jacobiPrimary_division_norm {p : ℕ} (hp : p.Prime)
    {a b x y u v n : ℤ} (hab : a^2+b^2=(p : ℤ))
    (hxy : x^2+y^2=(p : ℤ)*n)
    (hx : x=a*u-b*v) (hy : y=a*v+b*u) :
    u^2+v^2=n := by
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply mul_left_cancel₀ hpne
  calc
    (p : ℤ)*(u^2+v^2) = (a^2+b^2)*(u^2+v^2) := by rw [hab]
    _ = (a*u-b*v)^2+(a*v+b*u)^2 := (jacobiGaussianNorm_mul a b u v).symm
    _ = _ := by rw [← hx,← hy,hxy]

/-! Split-prime fibre union and overlap: the two branches are NOT
disjoint at higher powers. Their common fibre is exactly the rational
prime multiple. This is the geometric origin of the negative Euler term.
-/

def JacobiPrimaryNormFibre (n : ℤ) : Set (ℤ × ℤ) :=
  {z | JacobiPrimaryCoordinate z.1 z.2 ∧ z.1^2+z.2^2=n}

def jacobiGaussianMul (a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (a*z.1-b*z.2,a*z.2+b*z.1)

theorem jacobiGaussianMul_mem_fibre {a b n m : ℤ}
    (hab : JacobiPrimaryCoordinate a b) (hnorm : a^2+b^2=m)
    {z : ℤ × ℤ} (hz : z ∈ JacobiPrimaryNormFibre n) :
    jacobiGaussianMul a b z ∈ JacobiPrimaryNormFibre (m*n) := by
  change JacobiPrimaryCoordinate z.1 z.2 ∧ z.1^2+z.2^2=n at hz
  change JacobiPrimaryCoordinate (a*z.1-b*z.2) (a*z.2+b*z.1) ∧
    (a*z.1-b*z.2)^2+(a*z.2+b*z.1)^2=m*n
  exact ⟨jacobiPrimary_mul hab hz.1,by rw [jacobiGaussianNorm_mul,hnorm,hz.2]⟩

/-- The actual higher norm fibre is the union of the two conjugate
images. This is a set equality on signed integer pairs, not a cardinality
assertion or a supplied Euler recurrence. -/
theorem jacobiPrimary_split_fibre_union {p : ℕ} (hp : p.Prime)
    {a b : ℤ} (hab : JacobiPrimaryCoordinate a b)
    (hnorm : a^2+b^2=(p : ℤ)) (n : ℤ) :
    JacobiPrimaryNormFibre ((p : ℤ)*n) =
      (jacobiGaussianMul a b '' JacobiPrimaryNormFibre n) ∪
      (jacobiGaussianMul a (-b) '' JacobiPrimaryNormFibre n) := by
  ext z
  rcases z with ⟨x,y⟩
  constructor
  · intro hz
    change JacobiPrimaryCoordinate x y ∧ x^2+y^2=(p : ℤ)*n at hz
    rcases jacobiPrimary_split_descent hp hab hz.1 hnorm ⟨n,hz.2⟩ with hl | hr
    · obtain ⟨u,v,hprim,hx,hy⟩ := hl
      left
      refine ⟨(u,v),⟨hprim,jacobiPrimary_division_norm hp hnorm hz.2 hx hy⟩,?_⟩
      exact Prod.ext hx.symm hy.symm
    · obtain ⟨u,v,hprim,hx,hy⟩ := hr
      right
      have hnorm' : a^2+(-b)^2=(p : ℤ) := by simpa using hnorm
      have hx' : x=a*u-(-b)*v := by linarith
      have hy' : y=a*v+(-b)*u := by linarith
      refine ⟨(u,v),⟨hprim,jacobiPrimary_division_norm hp hnorm' hz.2 hx' hy'⟩,?_⟩
      exact Prod.ext hx'.symm hy'.symm
  · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
    · exact jacobiGaussianMul_mem_fibre hab hnorm hz
    · exact jacobiGaussianMul_mem_fibre (jacobiPrimary_conj hab)
        (by simpa using hnorm) hz

theorem jacobiGaussianMul_injective {a b : ℤ} (h : a^2+b^2 ≠ 0) :
    Function.Injective (jacobiGaussianMul a b) := by
  rintro ⟨u,v⟩ ⟨s,t⟩ heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  change a*u-b*v=a*s-b*t at hx
  change a*v+b*u=a*t+b*s at hy
  obtain ⟨hu,hv⟩ := jacobiPrimary_factor_unique h hx hy
  exact Prod.ext hu hv

/-- If both conjugate divisors occur, the original two coordinates are
divisible by p. In particular the two branches cannot be counted twice
without the rational-prime overlap correction. -/
theorem jacobiPrimary_both_factors_dvd {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) {a b x y u v s t : ℤ}
    (hab : JacobiPrimaryCoordinate a b) (hnorm : a^2+b^2=(p : ℤ))
    (hx : x=a*u-b*v) (hy : y=a*v+b*u)
    (hx' : x=a*s+b*t) (hy' : y=a*t-b*s) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hpInt : Prime (p : ℤ) := (Nat.prime_iff_prime_int).mp hp
  have hnotA := jacobiPrimary_real_not_prime_dvd hp hab hnorm
  have hnot2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h'
    omega
  have hdot : x*a+y*b=(p : ℤ)*u := by
    calc
      x*a+y*b=(a^2+b^2)*u := by rw [hx,hy]; ring
      _ = _ := by rw [hnorm]
  have hdot' : x*a-y*b=(p : ℤ)*s := by
    calc
      x*a-y*b=(a^2+b^2)*s := by rw [hx',hy']; ring
      _ = _ := by rw [hnorm]
  have hcross : y*a-x*b=(p : ℤ)*v := by
    calc
      y*a-x*b=(a^2+b^2)*v := by rw [hx,hy]; ring
      _ = _ := by rw [hnorm]
  have hcross' : y*a+x*b=(p : ℤ)*t := by
    calc
      y*a+x*b=(a^2+b^2)*t := by rw [hx',hy']; ring
      _ = _ := by rw [hnorm]
  have hdx : (p : ℤ) ∣ 2*(a*x) := ⟨u+s,by linarith⟩
  have hdy : (p : ℤ) ∣ 2*(a*y) := ⟨v+t,by linarith⟩
  exact ⟨(hpInt.dvd_mul.mp ((hpInt.dvd_mul.mp hdx).resolve_left hnot2)).resolve_left hnotA,
    (hpInt.dvd_mul.mp ((hpInt.dvd_mul.mp hdy).resolve_left hnot2)).resolve_left hnotA⟩

theorem jacobiPrimary_rational_split_prime {p : ℕ} (hmod : p % 4 = 1) :
    JacobiPrimaryCoordinate (p : ℤ) 0 := by
  constructor
  · exact ⟨0,by ring⟩
  · refine ⟨(p/4 : ℕ),?_⟩
    have h : p=4*(p/4)+1 := by omega
    exact_mod_cast h

/-- Actual intersection of the two conjugate images at norm p²n:
multiplication by the rational split prime on the norm-n fibre. -/
theorem jacobiPrimary_split_fibre_overlap {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hmod : p % 4 = 1)
    {a b : ℤ} (hab : JacobiPrimaryCoordinate a b)
    (hnorm : a^2+b^2=(p : ℤ)) (n : ℤ) :
    (jacobiGaussianMul a b '' JacobiPrimaryNormFibre ((p : ℤ)*n)) ∩
    (jacobiGaussianMul a (-b) '' JacobiPrimaryNormFibre ((p : ℤ)*n)) =
    jacobiGaussianMul (p : ℤ) 0 '' JacobiPrimaryNormFibre n := by
  ext z
  constructor
  · rintro ⟨⟨⟨u,v⟩,huv,he⟩,⟨⟨s,t⟩,hst,he'⟩⟩
    rcases z with ⟨x,y⟩
    have hx : x=a*u-b*v := (congrArg Prod.fst he).symm
    have hy : y=a*v+b*u := (congrArg Prod.snd he).symm
    have hx' : x=a*s+b*t := by
      have h := (congrArg Prod.fst he').symm
      change x=a*s-(-b)*t at h
      linarith
    have hy' : y=a*t-b*s := by
      have h := (congrArg Prod.snd he').symm
      change y=a*t+(-b)*s at h
      linarith
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ :=
      jacobiPrimary_both_factors_dvd hp hp2 hab hnorm hx hy hx' hy'
    have hz : (x,y) ∈ JacobiPrimaryNormFibre ((p : ℤ)*((p : ℤ)*n)) := by
      rw [← he]
      exact jacobiGaussianMul_mem_fibre hab hnorm huv
    change JacobiPrimaryCoordinate x y ∧ x^2+y^2=(p : ℤ)*((p : ℤ)*n) at hz
    have hprim : JacobiPrimaryCoordinate c d := by
      apply jacobiPrimary_factor_right (jacobiPrimary_rational_split_prime hmod)
      simpa [← hc,← hd] using hz.1
    have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hsmall : c^2+d^2=n := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hpne)
      calc
        (p : ℤ)^2*(c^2+d^2)=x^2+y^2 := by rw [hc,hd]; ring
        _ = _ := by rw [hz.2]; ring
    refine ⟨(c,d),⟨hprim,hsmall⟩,?_⟩
    apply Prod.ext <;> simp [jacobiGaussianMul,hc,hd]
  · rintro ⟨⟨u,v⟩,huv,rfl⟩
    have hnorm' : a^2+(-b)^2=(p : ℤ) := by simpa using hnorm
    constructor
    · refine ⟨jacobiGaussianMul a (-b) (u,v),
        jacobiGaussianMul_mem_fibre (jacobiPrimary_conj hab) hnorm' huv,?_⟩
      apply Prod.ext
      · simp only [jacobiGaussianMul,Prod.fst,Prod.snd]
        linear_combination u * hnorm
      · simp only [jacobiGaussianMul,Prod.fst,Prod.snd]
        linear_combination v * hnorm
    · refine ⟨jacobiGaussianMul a b (u,v),
        jacobiGaussianMul_mem_fibre hab hnorm huv,?_⟩
      apply Prod.ext
      · simp only [jacobiGaussianMul,Prod.fst,Prod.snd]
        linear_combination u * hnorm
      · simp only [jacobiGaussianMul,Prod.fst,Prod.snd]
        linear_combination v * hnorm

/-! Sum the exact union/overlap geometry. Finite bounds are consequences
of the norm, not an independently truncated Gaussian model. -/

private theorem int_le_self_square (x : ℤ) : x ≤ x^2 := by
  by_cases hx : x ≤ 0
  · nlinarith [sq_nonneg x]
  · have h : 1 ≤ x := by omega
    nlinarith [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x-1 by omega)]

noncomputable def jacobiPrimaryFibreFinset (n : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-n) n).product (Finset.Icc (-n) n)).filter
    (fun z => JacobiPrimaryCoordinate z.1 z.2 ∧ z.1^2+z.2^2=n)

theorem mem_jacobiPrimaryFibreFinset (n : ℤ) (z : ℤ × ℤ) :
    z ∈ jacobiPrimaryFibreFinset n ↔ z ∈ JacobiPrimaryNormFibre n := by
  classical
  rcases z with ⟨x,y⟩
  unfold jacobiPrimaryFibreFinset
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Prod.fst,Prod.snd]
  change ((-n ≤ x ∧ x ≤ n) ∧ (-n ≤ y ∧ y ≤ n)) ∧
    (JacobiPrimaryCoordinate x y ∧ x^2+y^2=n) ↔
    JacobiPrimaryCoordinate x y ∧ x^2+y^2=n
  constructor
  · exact And.right
  · intro h
    have hx := int_le_self_square x
    have hnx := int_le_self_square (-x)
    have hy := int_le_self_square y
    have hny := int_le_self_square (-y)
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,h⟩ <;>
      nlinarith [h.2,sq_nonneg x,sq_nonneg y]

noncomputable def jacobiGaussianValue (z : ℤ × ℤ) : ℂ :=
  (z.1 : ℂ)+(z.2 : ℂ)*Complex.I

theorem jacobiGaussianValue_mul (a b : ℤ) (z : ℤ × ℤ) :
    jacobiGaussianValue (jacobiGaussianMul a b z) =
      jacobiGaussianValue (a,b)*jacobiGaussianValue z := by
  rcases z with ⟨u,v⟩
  simp only [jacobiGaussianValue,jacobiGaussianMul,Prod.fst,Prod.snd,
    Int.cast_sub,Int.cast_add,Int.cast_mul]
  calc
    (a : ℂ)*u-(b : ℂ)*v+((a : ℂ)*v+(b : ℂ)*u)*Complex.I =
      ((a : ℂ)+(b : ℂ)*Complex.I)*((u : ℂ)+(v : ℂ)*Complex.I) -
        (b : ℂ)*(v : ℂ)*(Complex.I^2+1) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

noncomputable def jacobiPrimaryFibreSum (n : ℤ) : ℂ :=
  ∑ z in jacobiPrimaryFibreFinset n, jacobiGaussianValue z

theorem jacobiPrimaryFibreSum_image {a b : ℤ} (h : a^2+b^2 ≠ 0) (n : ℤ) :
    (∑ z in (jacobiPrimaryFibreFinset n).image (jacobiGaussianMul a b),
      jacobiGaussianValue z) =
      jacobiGaussianValue (a,b)*jacobiPrimaryFibreSum n := by
  classical
  rw [Finset.sum_image]
  · unfold jacobiPrimaryFibreSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    exact jacobiGaussianValue_mul a b z
  · intro x hx y hy he
    exact jacobiGaussianMul_injective h he

theorem jacobiPrimary_split_finset_union {p : ℕ} (hp : p.Prime)
    {a b : ℤ} (hab : JacobiPrimaryCoordinate a b)
    (hnorm : a^2+b^2=(p : ℤ)) (n : ℤ) :
    jacobiPrimaryFibreFinset ((p : ℤ)*n) =
      ((jacobiPrimaryFibreFinset n).image (jacobiGaussianMul a b)) ∪
      ((jacobiPrimaryFibreFinset n).image (jacobiGaussianMul a (-b))) := by
  classical
  ext z
  rw [mem_jacobiPrimaryFibreFinset,jacobiPrimary_split_fibre_union hp hab hnorm n]
  simp only [Set.mem_union,Set.mem_image,Finset.mem_union,Finset.mem_image,
    mem_jacobiPrimaryFibreFinset]

theorem jacobiPrimary_split_finset_overlap {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hmod : p % 4 = 1)
    {a b : ℤ} (hab : JacobiPrimaryCoordinate a b)
    (hnorm : a^2+b^2=(p : ℤ)) (n : ℤ) :
    ((jacobiPrimaryFibreFinset ((p : ℤ)*n)).image (jacobiGaussianMul a b)) ∩
    ((jacobiPrimaryFibreFinset ((p : ℤ)*n)).image (jacobiGaussianMul a (-b))) =
      (jacobiPrimaryFibreFinset n).image (jacobiGaussianMul (p : ℤ) 0) := by
  classical
  ext z
  simp only [Finset.mem_inter,Finset.mem_image,mem_jacobiPrimaryFibreFinset]
  change z ∈ ((jacobiGaussianMul a b '' JacobiPrimaryNormFibre ((p : ℤ)*n)) ∩
    (jacobiGaussianMul a (-b) '' JacobiPrimaryNormFibre ((p : ℤ)*n))) ↔
    z ∈ (jacobiGaussianMul (p : ℤ) 0 '' JacobiPrimaryNormFibre n)
  rw [jacobiPrimary_split_fibre_overlap hp hp2 hmod hab hnorm n]

/-- Exact Euler law on the complete signed norm-fibre sum, by inclusion-
exclusion. The -p term is the genuine shared fibre, not a fitted coefficient.
Still to identify this complete sum with the original Jacobi antidiagonal
sum (axis singleton and conjugate pair weights are already paid). -/
theorem jacobiPrimaryFibreSum_split_recurrence {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hmod : p % 4 = 1)
    {a b : ℤ} (hab : JacobiPrimaryCoordinate a b)
    (hnorm : a^2+b^2=(p : ℤ)) (n : ℤ) :
    jacobiPrimaryFibreSum ((p : ℤ)*((p : ℤ)*n)) =
      (2*(a : ℂ))*jacobiPrimaryFibreSum ((p : ℤ)*n) -
      (p : ℂ)*jacobiPrimaryFibreSum n := by
  classical
  let A := (jacobiPrimaryFibreFinset ((p : ℤ)*n)).image (jacobiGaussianMul a b)
  let B := (jacobiPrimaryFibreFinset ((p : ℤ)*n)).image (jacobiGaussianMul a (-b))
  have hA : a^2+b^2 ≠ 0 := by rw [hnorm]; exact_mod_cast hp.ne_zero
  have hB : a^2+(-b)^2 ≠ 0 := by simpa using hA
  have hP : (p : ℤ)^2+0^2 ≠ 0 := by
    simp [hp.ne_zero]
  have h := Finset.sum_union_inter (s := A) (t := B) (f := jacobiGaussianValue)
  change (∑ z in A ∪ B, jacobiGaussianValue z) +
    (∑ z in A ∩ B, jacobiGaussianValue z) =
    (∑ z in A, jacobiGaussianValue z)+(∑ z in B, jacobiGaussianValue z) at h
  dsimp [A,B] at h
  rw [← jacobiPrimary_split_finset_union hp hab hnorm ((p : ℤ)*n),
      jacobiPrimary_split_finset_overlap hp hp2 hmod hab hnorm n,
      jacobiPrimaryFibreSum_image hA, jacobiPrimaryFibreSum_image hB,
      jacobiPrimaryFibreSum_image hP] at h
  change jacobiPrimaryFibreSum ((p : ℤ)*((p : ℤ)*n)) +
    jacobiGaussianValue ((p : ℤ),0)*jacobiPrimaryFibreSum n =
    jacobiGaussianValue (a,b)*jacobiPrimaryFibreSum ((p : ℤ)*n) +
    jacobiGaussianValue (a,-b)*jacobiPrimaryFibreSum ((p : ℤ)*n) at h
  simp only [jacobiGaussianValue,Prod.fst,Prod.snd,Int.cast_natCast,
    Int.cast_zero,Int.cast_neg,zero_mul,add_zero] at h
  linear_combination h


/-! Complete square readout of the original primary Gaussian fibre.
The source weights and finite Euler inclusion-exclusion above are reused.
The readout retains the conjugate pair and the genuine axis singleton.
Classical CM theta coefficient comparison; explicit signed chart is DASHI's
implementation, not a claim of original authorship of CM theory. -/

def jacobiSquareReadout (z : ℤ × ℤ) : ℕ × ℕ :=
  ((z.1^2).toNat, (z.2^2).toNat)

private theorem jacobiSquareReadout_cast (z : ℤ × ℤ) :
    ((jacobiSquareReadout z).1 : ℤ) = z.1^2 ∧
    ((jacobiSquareReadout z).2 : ℤ) = z.2^2 := by
  exact ⟨Int.toNat_of_nonneg (sq_nonneg _), Int.toNat_of_nonneg (sq_nonneg _)⟩

/-- Each primary point has one odd square and one even square, including
the zero companion. No coefficient support is discarded. -/
theorem jacobiPrimary_square_support {x y : ℤ}
    (h : JacobiPrimaryCoordinate x y) :
    ∃ r s : ℕ, x^2 = (2*(r : ℤ)+1)^2 ∧ y^2 = 4*(s : ℤ)^2 := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have hx : x = 2*(2*v-u)+1 := by omega
  let r := (if 0 ≤ x then 2*v-u else -(2*v-u)-1).toNat
  let s := (if 0 ≤ u then u else -u).toNat
  have hr : x = 2*(r : ℤ)+1 ∨ x = -(2*(r : ℤ)+1) := by
    dsimp [r]
    split <;> omega
  have hs : y = 2*(s : ℤ) ∨ y = -(2*(s : ℤ)) := by
    dsimp [s]
    split <;> omega
  refine ⟨r,s,?_,?_⟩
  · rcases hr with e | e <;> rw [e] <;> ring
  · rcases hs with e | e <;> rw [e] <;> ring

def jacobiSignedPoint (r s : ℕ) : ℤ × ℤ :=
  (((-1 : ℤ)^(r+s))*(2*(r : ℤ)+1),
    ((-1 : ℤ)^(r+s))*(2*(s : ℤ)))

def jacobiConjugatePoint (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1,-z.2)

private theorem jacobiSignedPoint_squares (r s : ℕ) :
    (jacobiSignedPoint r s).1^2 = (2*(r : ℤ)+1)^2 ∧
    (jacobiSignedPoint r s).2^2 = 4*(s : ℤ)^2 := by
  rcases Nat.even_or_odd (r+s) with h | h
  · simp [jacobiSignedPoint,jacobiSign_even _ h] <;> ring
  · simp [jacobiSignedPoint,jacobiSign_odd _ h] <;> ring

private theorem jacobiInt_sq_eq {x y : ℤ} (h : x^2=y^2) :
    x=y ∨ x= -y := by
  have hz : (x-y)*(x+y)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Reverse square readout: primary normalization fixes the real sign;
the only residual is the conjugate, and its fixed axis is retained. -/
theorem jacobiPrimary_square_inverse {x y : ℤ} {r s : ℕ}
    (h : JacobiPrimaryCoordinate x y)
    (hx : x^2=(2*(r : ℤ)+1)^2)
    (hy : y^2=4*(s : ℤ)^2) :
    (x,y)=jacobiSignedPoint r s ∨
      (x,y)=jacobiConjugatePoint (jacobiSignedPoint r s) := by
  let z := jacobiSignedPoint r s
  have hz : JacobiPrimaryCoordinate z.1 z.2 :=
    jacobiSignedCoordinates_primary r s
  have hzc := jacobiPrimary_conj hz
  have hs := jacobiSignedPoint_squares r s
  have hxx : x=z.1 ∨ x= -z.1 := jacobiInt_sq_eq (hx.trans hs.1.symm)
  have hyy : y=z.2 ∨ y= -z.2 := jacobiInt_sq_eq (hy.trans hs.2.symm)
  rcases hxx with hxx | hxx <;> rcases hyy with hyy | hyy
  · left
    exact Prod.ext hxx hyy
  · right
    exact Prod.ext hxx hyy
  · exfalso
    apply jacobiPrimary_neg_excluded hzc
    rw [hxx,hyy] at h
    simpa using h
  · exfalso
    apply jacobiPrimary_neg_excluded hz
    rw [hxx,hyy] at h
    exact h

noncomputable def jacobiSquareSlice (N : ℕ) (ij : ℕ × ℕ) :
    Finset (ℤ × ℤ) :=
  (jacobiPrimaryFibreFinset (N : ℤ)).filter (fun z => jacobiSquareReadout z=ij)

private theorem jacobiSquareReadout_signed (r s : ℕ) :
    jacobiSquareReadout (jacobiSignedPoint r s) = ((2*r+1)^2,4*s^2) := by
  have h := jacobiSquareReadout_cast (jacobiSignedPoint r s)
  have hs := jacobiSignedPoint_squares r s
  apply Prod.ext
  · exact_mod_cast h.1.trans hs.1
  · exact_mod_cast h.2.trans hs.2

private theorem jacobiSquareReadout_conj (z : ℤ × ℤ) :
    jacobiSquareReadout (jacobiConjugatePoint z)=jacobiSquareReadout z := by
  rcases z with ⟨x,y⟩
  simp [jacobiSquareReadout,jacobiConjugatePoint]

/-- Exact image of each original antidiagonal square pair. A two-element
Finset degenerates to a singleton precisely on the axis. -/
theorem jacobiSquareSlice_exact {N r s : ℕ}
    (hN : (2*r+1)^2+4*s^2=N) :
    jacobiSquareSlice N ((2*r+1)^2,4*s^2) =
      {jacobiSignedPoint r s, jacobiConjugatePoint (jacobiSignedPoint r s)} := by
  classical
  let z := jacobiSignedPoint r s
  have hp : JacobiPrimaryCoordinate z.1 z.2 := jacobiSignedCoordinates_primary r s
  have hs := jacobiSignedPoint_squares r s
  have hn : z.1^2+z.2^2=(N : ℤ) := by
    rw [hs.1,hs.2]
    exact_mod_cast hN
  ext w
  simp only [jacobiSquareSlice,Finset.mem_filter,mem_jacobiPrimaryFibreFinset,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hw,hr⟩
    have hc := jacobiSquareReadout_cast w
    have hx : w.1^2=(2*(r : ℤ)+1)^2 := by
      rw [hr] at hc
      exact_mod_cast hc.1.symm
    have hy : w.2^2=4*(s : ℤ)^2 := by
      rw [hr] at hc
      exact_mod_cast hc.2.symm
    exact jacobiPrimary_square_inverse hw.1 hx hy
  · rintro (rfl | rfl)
    · exact ⟨⟨hp,hn⟩,jacobiSquareReadout_signed r s⟩
    · refine ⟨⟨jacobiPrimary_conj hp,?_⟩,?_⟩
      · simpa [jacobiConjugatePoint] using hn
      · rw [jacobiSquareReadout_conj,jacobiSquareReadout_signed]

private theorem jacobiSignedPoint_cast_real (r s : ℕ) :
    ((jacobiSignedPoint r s).1 : ℂ) =
      ((-1 : ℂ)^(r+s))*(2*r+1) := by
  simp only [jacobiSignedPoint,Prod.fst]
  push_cast <;> ring

/-- Both branches sum to the original Jacobi weight, with no spurious
factor of two for a conjugation-fixed point. -/
theorem jacobiSquareSlice_actualWeight {N r s : ℕ}
    (hN : (2*r+1)^2+4*s^2=N) :
    (∑ w in jacobiSquareSlice N ((2*r+1)^2,4*s^2), jacobiGaussianValue w) =
      cmJacobiOddCoeff ((2*r+1)^2)*cmJacobiEvenCoeff (4*s^2) := by
  classical
  rw [jacobiSquareSlice_exact hN]
  by_cases hs : s=0
  · subst s
    have hz : jacobiConjugatePoint (jacobiSignedPoint r 0)=jacobiSignedPoint r 0 := by
      simp [jacobiConjugatePoint,jacobiSignedPoint]
    rw [hz,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton]
    rw [show 4*(0 : ℕ)^2=0 by norm_num,jacobiAxis_actualWeight]
    have h := jacobiSignedPoint_cast_real r 0
    simpa [jacobiGaussianValue,jacobiSignedPoint] using h
  · have hs' : 0<s := Nat.pos_of_ne_zero hs
    let z := jacobiSignedPoint r s
    have hz : z ≠ jacobiConjugatePoint z := by
      intro he
      have he' := congrArg Prod.snd he
      change z.2 = -z.2 at he'
      have hsq := (jacobiSignedPoint_squares r s).2
      have hsInt : 0 < (s : ℤ) := by exact_mod_cast hs'
      have hz0 : z.2=0 := by omega
      change z.2^2=4*(s : ℤ)^2 at hsq
      rw [hz0] at hsq
      nlinarith
    rw [Finset.sum_insert (by simpa using hz),Finset.sum_singleton,
      jacobiConjugatePair_actualWeight r hs']
    have hr := jacobiSignedPoint_cast_real r s
    change (z.1 : ℂ)+(z.2 : ℂ)*Complex.I+
      ((z.1 : ℂ)+((-z.2 : ℤ) : ℂ)*Complex.I) = _
    push_cast
    rw [hr]
    ring

/-- Every non-square antidiagonal slice vanishes on BOTH sides, and every
square slice is reconstructed by the existing signed weights. -/
theorem jacobiSquareSlice_eq_original {N : ℕ} {ij : ℕ × ℕ}
    (hij : ij ∈ Finset.Nat.antidiagonal N) :
    (∑ w in jacobiSquareSlice N ij, jacobiGaussianValue w) =
      cmJacobiOddCoeff ij.1 * cmJacobiEvenCoeff ij.2 := by
  classical
  rcases ij with ⟨i,j⟩
  have hN : i+j=N := Finset.mem_antidiagonal.mp hij
  by_cases hrep : ∃ r s : ℕ, (2*r+1)^2=i ∧ 4*s^2=j
  · obtain ⟨r,s,hr,hs⟩ := hrep
    subst i
    subst j
    exact jacobiSquareSlice_actualWeight hN
  · have hEmpty : jacobiSquareSlice N (i,j)=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro w hw
      simp only [jacobiSquareSlice,Finset.mem_filter,mem_jacobiPrimaryFibreFinset] at hw
      obtain ⟨r,s,hr,hs⟩ := jacobiPrimary_square_support hw.1.1
      have hc := jacobiSquareReadout_cast w
      rw [hw.2] at hc
      exact hrep ⟨r,s,by exact_mod_cast hr.symm.trans hc.1.symm,
        by exact_mod_cast hs.symm.trans hc.2.symm⟩
    rw [hEmpty,Finset.sum_empty]
    by_contra hne
    have ho : cmJacobiOddCoeff i ≠ 0 := by
      intro h
      apply hne
      simp [h]
    have he : cmJacobiEvenCoeff j ≠ 0 := by
      intro h
      apply hne
      simp [h]
    obtain ⟨r,hr⟩ := cmJacobiOddCoeff_ne_zero_exists_square ho
    by_cases hj : j=0
    · exact hrep ⟨r,0,hr,by simp [hj]⟩
    · obtain ⟨s,_,hs⟩ := cmJacobiEvenCoeff_ne_zero_exists_square hj he
      exact hrep ⟨r,s,hr,hs⟩

/-- Whole finite sum correspondence, not merely a prime-value fit. -/
theorem jacobiPrimaryFibreSum_eq_arithmeticCoefficient (N : ℕ) :
    jacobiPrimaryFibreSum (N : ℤ) = cmJacobiArithmeticCoefficient N := by
  classical
  have hmaps : ∀ z ∈ jacobiPrimaryFibreFinset (N : ℤ),
      jacobiSquareReadout z ∈ Finset.Nat.antidiagonal N := by
    intro z hz
    have hn := (mem_jacobiPrimaryFibreFinset _ _).mp hz
    have hc := jacobiSquareReadout_cast z
    rw [Finset.mem_antidiagonal]
    exact_mod_cast (show ((jacobiSquareReadout z).1 : ℤ) +
      ((jacobiSquareReadout z).2 : ℤ)=(N : ℤ) by rw [hc.1,hc.2]; exact hn.2)
  unfold jacobiPrimaryFibreSum cmJacobiArithmeticCoefficient
  calc
    _ = ∑ ij in Finset.Nat.antidiagonal N,
        ∑ z in jacobiSquareSlice N ij, jacobiGaussianValue z := by
      unfold jacobiSquareSlice
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps jacobiGaussianValue
    _ = _ := Finset.sum_congr rfl (fun ij hij => jacobiSquareSlice_eq_original hij)



/-- The whole-fibre correspondence compiles the previously conditional
split-prime recurrence into the original arithmetic-function consumer. -/
theorem jacobiSplitPrimePowerRecurrence_paid :
    JacobiSplitPrimePowerRecurrence := by
  intro p hp hmod k
  obtain ⟨w⟩ := splitPrimeCanonicalWitness_of_mod_four_eq_one hp hmod
  let z := jacobiSignedPoint w.r w.s
  have hprim : JacobiPrimaryCoordinate z.1 z.2 :=
    jacobiSignedCoordinates_primary w.r w.s
  have hsq := jacobiSignedPoint_squares w.r w.s
  have hnorm : z.1^2+z.2^2=(p : ℤ) := by
    rw [hsq.1,hsq.2]
    exact_mod_cast w.normExact.symm
  have hp2 : 2<p := by
    have := hp.two_le
    omega
  have hrec := jacobiPrimaryFibreSum_split_recurrence hp hp2 hmod hprim hnorm
    ((p^k : ℕ) : ℤ)
  have hpow1 : ((p : ℤ)*((p^k : ℕ) : ℤ))=((p^(k+1) : ℕ) : ℤ) := by
    push_cast
    rw [pow_succ]
    ring
  have hpow2 : ((p : ℤ)*((p : ℤ)*((p^k : ℕ) : ℤ)))=((p^(k+2) : ℕ) : ℤ) := by
    rw [hpow1]
    push_cast
    rw [pow_succ]
    ring
  rw [hpow2,hpow1,
    jacobiPrimaryFibreSum_eq_arithmeticCoefficient (p^(k+2)),
    jacobiPrimaryFibreSum_eq_arithmeticCoefficient (p^(k+1)),
    jacobiPrimaryFibreSum_eq_arithmeticCoefficient (p^k)] at hrec
  have hprime := jacobi_splitPrimeAgreement_paid p hp hmod
  rw [cmJacobiArithmeticFunction_apply,
    cmJacobiArithmeticCoefficient_splitPrime hp w.normExact] at hprime
  have hcoef : (2*(z.1 : ℂ)) = ((@frobeniusCoefficient p ⟨hp⟩ : ℤ) : ℂ) := by
    change 2*((jacobiSignedPoint w.r w.s).1 : ℂ) = _
    rw [jacobiSignedPoint_cast_real]
    simpa only [mul_assoc] using hprime
  rw [hcoef] at hrec
  simpa only [cmJacobiArithmeticFunction_apply] using hrec

/-- The primary norm-one fibre is the true singleton. This is the
unit case in the coprime product inverse. -/
theorem jacobiPrimary_norm_one {x y : ℤ}
    (h : JacobiPrimaryCoordinate x y) (hn : x^2+y^2=1) :
    x=1 ∧ y=0 := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor
    · have hh := int_le_self_square (-y)
      nlinarith [sq_nonneg x]
    · have hh := int_le_self_square y
      nlinarith [sq_nonneg x]
  have hy0 : y=0 := by omega
  have hx : x=1 ∨ x= -1 := by
    apply jacobiInt_sq_eq
    simpa [hy0] using hn
  omega

/-- Coprime norm product injectivity by a Bezout coordinate readout.
Unlike a fresh Gaussian factorization assumption, the quotient is explicitly
constructed on the existing signed primary coordinates. -/
theorem jacobiPrimary_coprime_factor_unique
    {m n a b c d e f g h : ℤ}
    (hm : 0<m) (hc : IsCoprime m n)
    (hu : JacobiPrimaryCoordinate a b)
    (hu' : JacobiPrimaryCoordinate e f)
    (hm1 : a^2+b^2=m) (hm2 : e^2+f^2=m)
    (hn1 : c^2+d^2=n) (hn2 : g^2+h^2=n)
    (hreal : a*c-b*d=e*g-f*h)
    (himag : a*d+b*c=e*h+f*g) :
    a=e ∧ b=f ∧ c=g ∧ d=h := by
  obtain ⟨r,s,hbez⟩ := hc
  let A := e*a+f*b
  let B := f*a-e*b
  let C := c*g+d*h
  let D := d*g-c*h
  have hR : m*C=n*A := by
    rw [← hm1,← hn2]
    dsimp [A,C]
    linear_combination (a*g-b*h)*hreal+(a*h+b*g)*himag
  have hI : m*D=n*B := by
    rw [← hm1,← hn2]
    dsimp [B,D]
    linear_combination (a*g-b*h)*himag-(a*h+b*g)*hreal
  let q := r*A+s*C
  let t := r*B+s*D
  have hq : m*q=A := by
    dsimp [q]
    linear_combination A*hbez+s*hR
  have ht : m*t=B := by
    dsimp [t]
    linear_combination B*hbez+s*hI
  have hAB : A^2+B^2=m^2 := by
    dsimp [A,B]
    calc
      _ = (e^2+f^2)*(a^2+b^2) := by ring
      _ = m^2 := by rw [hm1,hm2]; ring
  have hqnorm : q^2+t^2=1 := by
    have hh : m^2*(q^2+t^2)=m^2 := by
      calc
        _ = (m*q)^2+(m*t)^2 := by ring
        _ = _ := by rw [hq,ht,hAB]
    have hz : m^2*(q^2+t^2-1)=0 := by linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 (ne_of_gt hm)))
  have hqe : a*q-b*t=e := by
    have hh : m*(a*q-b*t)=m*e := by
      calc
        _ = a*(m*q)-b*(m*t) := by ring
        _ = a*A-b*B := by rw [hq,ht]
        _ = (a^2+b^2)*e := by dsimp [A,B]; ring
        _ = _ := by rw [hm1]
    have hz : m*(a*q-b*t-e)=0 := by linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hm))
  have htf : a*t+b*q=f := by
    have hh : m*(a*t+b*q)=m*f := by
      calc
        _ = a*(m*t)+b*(m*q) := by ring
        _ = a*B+b*A := by rw [hq,ht]
        _ = (a^2+b^2)*f := by dsimp [A,B]; ring
        _ = _ := by rw [hm1]
    have hz : m*(a*t+b*q-f)=0 := by linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hm))
  have hqt : JacobiPrimaryCoordinate q t :=
    jacobiPrimary_factor_right hu (by rw [hqe,htf]; exact hu')
  obtain ⟨hq1,ht0⟩ := jacobiPrimary_norm_one hqt hqnorm
  rw [hq1,ht0] at hqe htf
  have ha : a=e := by simpa using hqe
  have hb : b=f := by simpa using htf
  have hnz : a^2+b^2≠0 := by rw [hm1]; exact ne_of_gt hm
  have heq : jacobiGaussianMul a b (c,d)=jacobiGaussianMul a b (g,h) := by
    apply Prod.ext
    · simpa [jacobiGaussianMul,←ha,←hb] using hreal
    · simpa [jacobiGaussianMul,←ha,←hb] using himag
  have hv := jacobiGaussianMul_injective hnz heq
  exact ⟨ha,hb,congrArg Prod.fst hv,congrArg Prod.snd hv⟩

/-- The existing global reconstruction now needs only the actual coprime
multiplicativity producer; split and inert recurrences are consumed. -/
theorem jacobiRepresentationMatchesElliptic_of_mul
    (hmul : JacobiArithmeticMultiplicativity) :
    JacobiRepresentationMatchesElliptic :=
  jacobiRepresentationMatchesElliptic_of_split_and_mul hmul
    jacobiSplitPrimePowerRecurrence_paid



/-! Coprime norm factorization on the same signed primary fibre.
Split primes descend one norm factor; inert primes descend two together.
No Gaussian-UFD assumption is introduced. -/

theorem jacobiPrimary_norm_not_even {x y : ℤ}
    (h : JacobiPrimaryCoordinate x y) : ¬ (2 : ℤ) ∣ x^2+y^2 := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have hx : x=2*(2*v-u)+1 := by omega
  have hn : x^2+y^2=2*(2*(2*v-u)^2+2*(2*v-u)+2*u^2)+1 := by
    rw [hx,hu]
    ring
  rintro ⟨k,hk⟩
  omega

theorem jacobiPrimary_rational_inert_prime {p : ℕ} (hmod : p%4=3) :
    JacobiPrimaryCoordinate (-(p : ℤ)) 0 := by
  constructor
  · exact ⟨0,by ring⟩
  · refine ⟨-((p/4 : ℕ) : ℤ)-1,?_⟩
    have h : p=4*(p/4)+3 := by omega
    have hi : (p : ℤ)=4*((p/4 : ℕ) : ℤ)+3 := by exact_mod_cast h
    rw [hi]
    ring

/-- Transfer the existing inert-prime divisibility theorem to the exact
signed coordinates, rather than replacing them by absolute coordinates. -/
theorem jacobiPrimary_inert_dvd_both {p : ℕ} (hp : p.Prime)
    (hmod : p%4=3) {x y : ℤ}
    (h : JacobiPrimaryCoordinate x y) (hd : (p : ℤ) ∣ x^2+y^2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨r,s,hr,hs⟩ := jacobiPrimary_square_support h
  have hn : x^2+y^2 = (((2*r+1)^2+(2*s)^2 : ℕ) : ℤ) := by
    push_cast
    rw [hr,hs]
    ring
  rw [hn] at hd
  have hdNat : p ∣ (2*r+1)^2+(2*s)^2 := by exact_mod_cast hd
  obtain ⟨hxr,hys⟩ := inert_norm_dvd_both hp hmod hdNat
  have ha : (p : ℤ) ∣ 2*(r : ℤ)+1 := by exact_mod_cast hxr
  have hb : (p : ℤ) ∣ 2*(s : ℤ) := by exact_mod_cast hys
  have hs' : y^2=(2*(s : ℤ))^2 := by rw [hs]; ring
  constructor
  · rcases jacobiInt_sq_eq hr with he | he
    · rw [he]
      exact ha
    · rw [he]
      exact dvd_neg.mpr ha
  · rcases jacobiInt_sq_eq hs' with he | he
    · rw [he]
      exact hb
    · rw [he]
      exact dvd_neg.mpr hb

/-- Strictly descend the requested left norm while retaining the right
norm and the original signed product. For inert p, coprimality forces p²
into the same left norm; the primary factor is -p, not p. -/
theorem jacobiPrimary_coprime_descend {m n : ℕ} (hm : 1<m)
    (hc : m.Coprime n) {x y : ℤ} (h : JacobiPrimaryCoordinate x y)
    (hn : x^2+y^2=(m : ℤ)*(n : ℤ)) :
    ∃ d k : ℕ, 1<d ∧ m=d*k ∧
      ∃ a b u v : ℤ, JacobiPrimaryCoordinate a b ∧
        JacobiPrimaryCoordinate u v ∧ a^2+b^2=(d : ℤ) ∧
        u^2+v^2=(k : ℤ)*(n : ℤ) ∧
        x=a*u-b*v ∧ y=a*v+b*u := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm)
  have hpdn : p ∣ m*n := dvd_mul_of_dvd_left hpd n
  have hd : (p : ℤ) ∣ x^2+y^2 := by
    rw [hn]
    exact_mod_cast hpdn
  have hp2 : p≠2 := by
    intro he
    subst p
    exact jacobiPrimary_norm_not_even h hd
  rcases (Nat.odd_mod_four_iff.mp (hp.eq_two_or_odd.resolve_left hp2)) with hsplit | hinert
  · obtain ⟨w⟩ := splitPrimeCanonicalWitness_of_mod_four_eq_one hp hsplit
    let z := jacobiSignedPoint w.r w.s
    have hz : JacobiPrimaryCoordinate z.1 z.2 :=
      jacobiSignedCoordinates_primary w.r w.s
    have hs := jacobiSignedPoint_squares w.r w.s
    have hzn : z.1^2+z.2^2=(p : ℤ) := by
      rw [hs.1,hs.2]
      exact_mod_cast w.normExact.symm
    obtain ⟨k,hk⟩ := hpd
    have hn' : x^2+y^2=(p : ℤ)*((k : ℤ)*(n : ℤ)) := by
      rw [hn,hk]
      push_cast
      ring
    rcases jacobiPrimary_split_descent hp hz h hzn hd with
      ⟨u,v,hu,hx,hy⟩ | ⟨u,v,hu,hx,hy⟩
    · exact ⟨p,k,hp.one_lt,hk,z.1,z.2,u,v,hz,hu,hzn,
        jacobiPrimary_division_norm hp hzn hn' hx hy,hx,hy⟩
    · have hzc : JacobiPrimaryCoordinate z.1 (-z.2) := jacobiPrimary_conj hz
      have hzcn : z.1^2+(-z.2)^2=(p : ℤ) := by simpa using hzn
      have hx' : x=z.1*u-(-z.2)*v := by rw [hx]; ring
      have hy' : y=z.1*v+(-z.2)*u := by rw [hy]; ring
      exact ⟨p,k,hp.one_lt,hk,z.1,-z.2,u,v,hzc,hu,hzcn,
        jacobiPrimary_division_norm hp hzcn hn' hx' hy',hx',hy'⟩
  · obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := jacobiPrimary_inert_dvd_both hp hinert h hd
    have hnorm : x^2+y^2=(p : ℤ)^2*(u^2+v^2) := by
      rw [hu,hv]
      ring
    have hpd2Int : ((p^2 : ℕ) : ℤ) ∣ ((m*n : ℕ) : ℤ) := by
      refine ⟨u^2+v^2,?_⟩
      push_cast
      rw [← hn,hnorm]
    have hpd2 : p^2 ∣ m*n := by exact_mod_cast hpd2Int
    have hcp : p.Coprime n := Nat.Coprime.of_dvd_left hpd hc
    have hcp2 : (p^2).Coprime n :=
      (Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ)) p n).mpr hcp
    obtain ⟨k,hk⟩ := (hcp2.dvd_mul_right).mp hpd2
    have hsmall : u^2+v^2=(k : ℤ)*(n : ℤ) := by
      have hmul : (p : ℤ)^2*(u^2+v^2)=(p : ℤ)^2*((k : ℤ)*(n : ℤ)) := by
        rw [← hnorm,hn,hk]
        push_cast
        ring
      exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) hmul
    have hpPrim := jacobiPrimary_rational_inert_prime hinert
    have hx : x=(-(p : ℤ))*(-u)-0*(-v) := by rw [hu]; ring
    have hy : y=(-(p : ℤ))*(-v)+0*(-u) := by rw [hv]; ring
    have hq : JacobiPrimaryCoordinate (-u) (-v) :=
      jacobiPrimary_factor_right hpPrim (by rw [← hx,← hy]; exact h)
    refine ⟨p^2,k,?_,hk,-(p : ℤ),0,-u,-v,hpPrim,hq,?_,?_,hx,hy⟩
    · nlinarith [hp.two_le]
    · push_cast
      ring
    · simpa using hsmall

/-- Whole coprime product existence by well-founded left-norm descent.
The product coordinates are the original signed Gaussian points. -/
theorem jacobiPrimary_coprime_factor_exists (m n : ℕ)
    (hm : 0<m) (hc : m.Coprime n) {x y : ℤ}
    (h : JacobiPrimaryCoordinate x y) (hn : x^2+y^2=(m : ℤ)*(n : ℤ)) :
    ∃ a b c d : ℤ, JacobiPrimaryCoordinate a b ∧
      JacobiPrimaryCoordinate c d ∧ a^2+b^2=(m : ℤ) ∧
      c^2+d^2=(n : ℤ) ∧ x=a*c-b*d ∧ y=a*d+b*c := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases hm1 : m=1
    · subst m
      refine ⟨1,0,x,y,?_,h,?_,?_,?_,?_⟩
      · exact ⟨⟨0,by ring⟩,⟨0,by ring⟩⟩
      · norm_num
      · simpa using hn
      · ring
      · ring
    · have hm' : 1<m := by omega
      obtain ⟨l,k,hl,hk,a,b,u,v,ha,hu,han,hun,hx,hy⟩ :=
        jacobiPrimary_coprime_descend hm' hc h hn
      have hk0 : 0<k := by
        by_contra hzero
        have : k=0 := by omega
        simp [hk,this] at hm
      have hlt : k<m := by
        rw [hk]
        nlinarith [Nat.mul_le_mul_right k (show 2≤l by omega)]
      have hkc : k.Coprime n := Nat.Coprime.of_dvd_left
        (show k ∣ m from ⟨l,by rw [hk,mul_comm]⟩) hc
      obtain ⟨e,f,c,d,he,hcd,hen,hcdn,hux,hvy⟩ :=
        ih k hlt hk0 hkc hu hun
      refine ⟨a*e-b*f,a*f+b*e,c,d,jacobiPrimary_mul ha he,hcd,?_,hcdn,?_,?_⟩
      · rw [jacobiGaussianNorm_mul,han,hen,hk]
        push_cast
        ring
      · rw [hx,hux,hvy]
        ring
      · rw [hy,hux,hvy]
        ring

def jacobiCoprimeProduct (z : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  jacobiGaussianMul z.1.1 z.1.2 z.2

/-- Product image equality plus injectivity on the exact norm fibres. -/
theorem jacobiPrimary_coprime_finset_image (m n : ℕ)
    (hm : 0<m) (hc : m.Coprime n) :
    ((jacobiPrimaryFibreFinset (m : ℤ)).product
      (jacobiPrimaryFibreFinset (n : ℤ))).image jacobiCoprimeProduct =
      jacobiPrimaryFibreFinset ((m*n : ℕ) : ℤ) := by
  classical
  ext z
  simp only [Finset.mem_image,Finset.mem_product,mem_jacobiPrimaryFibreFinset]
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hmul := jacobiGaussianMul_mem_fibre hu.1 hu.2 hv
    simpa [jacobiCoprimeProduct,Nat.cast_mul] using hmul
  · intro hz
    obtain ⟨a,b,c,d,ha,hc',han,hcn,hx,hy⟩ :=
      jacobiPrimary_coprime_factor_exists m n hm hc hz.1
        (by simpa using hz.2)
    refine ⟨((a,b),(c,d)),⟨⟨ha,han⟩,⟨hc',hcn⟩⟩,?_⟩
    exact Prod.ext hx.symm hy.symm

theorem jacobiPrimary_coprime_finset_injective (m n : ℕ)
    (hm : 0<m) (hc : m.Coprime n) :
    Set.InjOn jacobiCoprimeProduct
      ↑((jacobiPrimaryFibreFinset (m : ℤ)).product
        (jacobiPrimaryFibreFinset (n : ℤ))) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hx ⟨⟨e,f⟩,⟨g,h⟩⟩ hy he
  simp only [Finset.mem_coe,Finset.mem_product,mem_jacobiPrimaryFibreFinset] at hx hy
  have hreal : a*c-b*d=e*g-f*h := congrArg Prod.fst he
  have himag : a*d+b*c=e*h+f*g := congrArg Prod.snd he
  obtain ⟨ha,hb,hc',hd⟩ := jacobiPrimary_coprime_factor_unique
    (by exact_mod_cast hm) hc.isCoprime hx.1.1 hy.1.1 hx.1.2 hy.1.2
      hx.2.2 hy.2.2 hreal himag
  simp [ha,hb,hc',hd]

/-- Coprime multiplicativity on the full original signed fibre sums. -/
theorem jacobiPrimaryFibreSum_coprime_mul (m n : ℕ)
    (hm : 0<m) (hc : m.Coprime n) :
    jacobiPrimaryFibreSum ((m*n : ℕ) : ℤ) =
      jacobiPrimaryFibreSum (m : ℤ)*jacobiPrimaryFibreSum (n : ℤ) := by
  classical
  unfold jacobiPrimaryFibreSum
  rw [← jacobiPrimary_coprime_finset_image m n hm hc]
  rw [Finset.sum_image]
  · rw [Finset.sum_product,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    exact jacobiGaussianValue_mul z.1 z.2 w
  · intro z hz w hw he
    exact jacobiPrimary_coprime_finset_injective m n hm hc hz hw he

theorem jacobiPrimaryFibreFinset_one :
    jacobiPrimaryFibreFinset 1={(1,0)} := by
  classical
  ext z
  rw [mem_jacobiPrimaryFibreFinset,Finset.mem_singleton]
  constructor
  · intro hz
    obtain ⟨h1,h0⟩ := jacobiPrimary_norm_one hz.1 hz.2
    exact Prod.ext h1 h0
  · rintro rfl
    exact ⟨⟨⟨0,by ring⟩,⟨0,by ring⟩⟩,by norm_num⟩

/-- Both actual global compatibility laws are source-produced, not
parameters of this selected arithmetic reconstruction. -/
theorem jacobiArithmeticMultiplicativity_paid :
    JacobiArithmeticMultiplicativity := by
  constructor
  · rw [cmJacobiArithmeticFunction_apply,← jacobiPrimaryFibreSum_eq_arithmeticCoefficient,
      jacobiPrimaryFibreSum,jacobiPrimaryFibreFinset_one,Finset.sum_singleton]
    simp [jacobiGaussianValue]
  · intro m n hc
    by_cases hm : m=0
    · subst m
      simp
    · simp only [cmJacobiArithmeticFunction_apply]
      rw [← jacobiPrimaryFibreSum_eq_arithmeticCoefficient (m*n),
        ← jacobiPrimaryFibreSum_eq_arithmeticCoefficient m,
        ← jacobiPrimaryFibreSum_eq_arithmeticCoefficient n]
      exact jacobiPrimaryFibreSum_coprime_mul m n (Nat.pos_of_ne_zero hm) hc

theorem jacobiRepresentationMatchesElliptic_paid :
    JacobiRepresentationMatchesElliptic :=
  jacobiRepresentationMatchesElliptic_of_mul jacobiArithmeticMultiplicativity_paid



/-- The selected eta/elliptic coefficient bridge now has precisely the
two original Jacobi product identities as mathematical inputs. -/
theorem etaEllipticPositiveAgreement_of_products
    (hOdd : cmJacobiOddProductIdentity)
    (hEven : cmJacobiEvenProductIdentity) :
    EtaEllipticPositiveCoefficientAgreement :=
  etaEllipticPositiveAgreement_of_jacobi hOdd hEven
    jacobiRepresentationMatchesElliptic_paid

#print axioms jacobiPrimaryFibreSum_eq_arithmeticCoefficient
#print axioms jacobiSplitPrimePowerRecurrence_paid
#print axioms jacobiPrimary_coprime_factor_exists
#print axioms jacobiPrimary_coprime_factor_unique
#print axioms jacobiArithmeticMultiplicativity_paid
#print axioms jacobiRepresentationMatchesElliptic_paid
#print axioms etaEllipticPositiveAgreement_of_products

end Synthesis.Millennium.BSD
