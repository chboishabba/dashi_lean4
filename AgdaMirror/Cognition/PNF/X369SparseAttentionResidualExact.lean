import Mathlib
import AgdaMirror.Core.IndexedRelationalHyperfabric

/-!
Real-valued continuation of the golden Agda X369SparseAttentionResidualExact.
Original Leech-LILA: Anatolii Kornienko; DASHI extension.
SubQ SSA is an external comparator, not an algorithmic dependency.
No native floating point or unrestricted linear-softmax claim.
-/
namespace AgdaMirror.X369SparseAttentionResidualExact

open scoped BigOperators

theorem omittedRatioLE (a b l u : ℝ)
    (hl : 0 < l) (hb : 0 ≤ b) (hla : l ≤ a) (hbu : b ≤ u) :
    b / (a + b) ≤ u / (l + u) := by
  have ha : 0 < a := hl.trans_le hla
  have hu : 0 ≤ u := hb.trans hbu
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
  have hlu : 0 < l + u := add_pos_of_pos_of_nonneg hl hu
  apply (div_le_div_iff₀ hab hlu).2
  have h₁ : 0 ≤ u * (a-l) := mul_nonneg hu (sub_nonneg.mpr hla)
  have h₂ : 0 ≤ l * (u-b) := mul_nonneg hl.le (sub_nonneg.mpr hbu)
  nlinarith

/-- The means are the two normalized value banks. The zero omitted-bank
case may choose any bounded omitted mean since its coefficient is zero. -/
theorem mixtureError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b l u M : ℝ) (kept omitted : E)
    (hl : 0 < l) (hb : 0 ≤ b) (hla : l ≤ a) (hbu : b ≤ u)
    (hM : 0 ≤ M) (hk : ‖kept‖ ≤ M) (ho : ‖omitted‖ ≤ M) :
    ‖(a / (a+b)) • kept + (b / (a+b)) • omitted - kept‖
      ≤ 2*M*(u/(l+u)) := by
  have hab : 0 < a+b := add_pos_of_pos_of_nonneg (hl.trans_le hla) hb
  have hp : 0 ≤ b/(a+b) := div_nonneg hb hab.le
  have hs : a/(a+b) + b/(a+b) = 1 := by
    rw [← add_div]
    exact div_self hab.ne'
  have hkSum : (a/(a+b)) • kept + (b/(a+b)) • kept = kept := by
    rw [← add_smul, hs, one_smul]
  have hid : (a/(a+b)) • kept + (b/(a+b)) • omitted - kept =
      (b/(a+b)) • (omitted-kept) := by
    rw [smul_sub]
    calc
      _ = ((a/(a+b)) • kept + (b/(a+b)) • omitted) -
          ((a/(a+b)) • kept + (b/(a+b)) • kept) := by rw [hkSum]
      _ = _ := by abel
  have hd : ‖omitted-kept‖ ≤ 2*M := by
    linarith [norm_sub_le omitted kept]
  calc
    _ = (b/(a+b))*‖omitted-kept‖ := by
      rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    _ ≤ (b/(a+b))*(2*M) := mul_le_mul_of_nonneg_left hd hp
    _ = 2*M*(b/(a+b)) := by ring
    _ ≤ 2*M*(u/(l+u)) :=
      mul_le_mul_of_nonneg_left (omittedRatioLE a b l u hl hb hla hbu) (by positivity)

/-- Additive mass enclosure once the score interval is supplied. The
geometry producer owes the Cauchy/radius and outward-rounding witnesses. -/
theorem cylinderMassUpper {ι : Type*} (sites : Finset ι)
    (score : ι → ℝ) (upper : ℝ) (h : ∀ i ∈ sites, score i ≤ upper) :
    (∑ i ∈ sites, Real.exp (score i)) ≤ (sites.card : ℝ) * Real.exp upper := by
  calc
    _ ≤ ∑ i ∈ sites, Real.exp upper :=
      Finset.sum_le_sum (fun i hi => Real.exp_le_exp.mpr (h i hi))
    _ = _ := by simp [nsmul_eq_mul]

/-- Abstract chronological ternary forest event trace: append adds a leaf;
three-root carry replaces three roots by one. A runtime trace must still
inhabit this ledger. The proof does not imply a query traversal bound. -/
inductive CarryLedger : ℕ → ℕ → ℕ → Prop
  | empty : CarryLedger 0 0 0
  | append {n r m} : CarryLedger n r m → CarryLedger (n+1) (r+1) m
  | merge {n r m} : CarryLedger n (r+3) m → CarryLedger n (r+1) (m+1)

theorem carryBalance {n r m : ℕ} (h : CarryLedger n r m) :
    n = r + 2*m := by
  induction h <;> omega

theorem carryMergesLinear {n r m : ℕ} (h : CarryLedger n r m) :
    2*m ≤ n := by
  have := carryBalance h
  omega


/-- Coordinatewise covariance mixture; the cross term is signed. -/
theorem covarianceMix (d a b v w k l : ℝ) :
    (1-d)*a+d*b-((1-d)*v+d*w)*((1-d)*k+d*l) =
      (1-d)*(a-v*k)+d*(b-w*l)+d*(1-d)*(v-w)*(k-l) := by
  ring

theorem covarianceResidualReopen (d cr co cross : ℝ) :
    cr+(d*(co-cr)+d*(1-d)*cross) =
      (1-d)*cr+d*co+d*(1-d)*cross := by
  ring

/-- Normed residual certificate with separately supplied covariance and
cross-moment norm producers. No assumption of an orthogonal omitted bank. -/
theorem directionalCreditBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d V S D : ℝ) (vr vo cr co cross : E)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hV : 0 ≤ V) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hvr : ‖vr‖ ≤ D) (hvo : ‖vo‖ ≤ D)
    (hcr : ‖cr‖ ≤ V*S) (hco : ‖co‖ ≤ V*S)
    (hc : ‖cross‖ ≤ 4*V*S) :
    ‖d • (vo-vr) + d • (co-cr) + (d*(1-d)) • cross‖ ≤
      (2*D+6*V*S)*d := by
  have h₁ : ‖vo-vr‖ ≤ 2*D := by linarith [norm_sub_le vo vr]
  have h₂ : ‖co-cr‖ ≤ 2*(V*S) := by linarith [norm_sub_le co cr]
  have hcoef : 0 ≤ d*(1-d) := mul_nonneg hd (sub_nonneg.mpr hd1)
  have hcoefle : d*(1-d) ≤ d := by nlinarith [sq_nonneg d]
  calc
    _ ≤ ‖d • (vo-vr) + d • (co-cr)‖ + ‖(d*(1-d)) • cross‖ := norm_add_le _ _
    _ ≤ (‖d • (vo-vr)‖ + ‖d • (co-cr)‖) + ‖(d*(1-d)) • cross‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ = d*‖vo-vr‖+d*‖co-cr‖+(d*(1-d))*‖cross‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, abs_of_nonneg hcoef]
    _ ≤ d*(2*D)+d*(2*(V*S))+(d*(1-d))*(4*V*S) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hd)
        (mul_le_mul_of_nonneg_left h₂ hd))
        (mul_le_mul_of_nonneg_left hc hcoef)
    _ ≤ d*(2*D)+d*(2*(V*S))+d*(4*V*S) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hcoefle (by positivity)) _
    _ = (2*D+6*V*S)*d := by ring

/-- Reverse-solved sufficient mass tolerance, including the degenerate
zero coefficient case without division. -/
theorem creditBudget (d cap C ε : ℝ) (hd : d ≤ cap) (hC : 0 ≤ C)
    (hcap : C*cap ≤ ε) : C*d ≤ ε :=
  (mul_le_mul_of_nonneg_left hd hC).trans hcap

/-- Whole-source derivative chain error: a single reverse edge once
operator-norm and primal transport bounds are supplied. -/
theorem reverseErrorStep (a b e d E ecap dcap : ℝ)
    (h : E ≤ a*e+b*d) (he : e ≤ ecap) (hd : d ≤ dcap)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : E ≤ a*ecap+b*dcap :=
  h.trans (add_le_add (mul_le_mul_of_nonneg_left he ha)
    (mul_le_mul_of_nonneg_left hd hb))

/-- A source gradient pairing lower bound pays both credit error and
the quadratic remainder; the actual line-search consumer remains separate. -/
theorem certifiedDescent (gain debt remainder change : ℝ)
    (h : change ≤ -gain+debt+remainder) (hpay : debt+remainder < gain) :
    change < 0 := by linarith

end AgdaMirror.X369SparseAttentionResidualExact
