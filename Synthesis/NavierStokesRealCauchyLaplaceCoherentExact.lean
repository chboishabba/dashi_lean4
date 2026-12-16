import Synthesis.NavierStokesRealCauchyTraceFTCExact
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
R490/R491 actual scalar Laplace realization and coherent finite Cauchy
positivity on the ORIGINAL R291 factor-two normalization. Signed
off-diagonal terms remain present. The centered difference need not be
positive: it is the difference of two nonnegative coherent forms.
Classical Laplace/Gram identity, DASHI attachment to the finite trace.
-/
namespace DASHI.NavierStokes.RealCauchyTrace
open MeasureTheory
noncomputable section
open scoped BigOperators

variable {I : Type*} [Fintype I]

def heatFold (r : I → ℝ) (m : I → Coord → ℝ → ℝ)
    (t s : ℝ) (c : Coord) : ℝ :=
  ∑ i, Real.exp (-r i*s)*m i c t

def heatGram (r : I → ℝ) (m : I → Coord → ℝ → ℝ) (t s : ℝ) :=
  ∑ c : Coord, (heatFold r m t s c)^2

theorem heatGram_nonnegative (r : I → ℝ) (m : I → Coord → ℝ → ℝ)
    (t s : ℝ) : 0 ≤ heatGram r m t s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem heatGram_expand (r : I → ℝ) (m : I → Coord → ℝ → ℝ) (t s : ℝ) :
    heatGram r m t s =
      ∑ p : PairCoord I,
        Real.exp (-(r p.1.1+r p.1.2)*s)*cellProduct m p t := by
  classical
  unfold heatGram heatFold cellProduct
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show -(r i+r j)*s = -r i*s + -r j*s by ring,Real.exp_add]
  ring

/-- The actual standard analytic authority missing from R490:
positive-rate exponential has its literal inverse as integral. -/
theorem scalar_laplace_inverse (a : ℝ) (ha : 0 < a) :
    (∫ s : ℝ in Set.Ioi 0, Real.exp (-a*s))=1/a := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp
  ring

theorem heatGram_integrable (r : I → ℝ) (m : I → Coord → ℝ → ℝ)
    (hr : ∀ i,0 < r i) (t : ℝ) :
    IntegrableOn (heatGram r m t) (Set.Ioi 0) := by
  have he : heatGram r m t = fun s => ∑ p : PairCoord I,
      Real.exp (-(r p.1.1+r p.1.2)*s)*cellProduct m p t :=
    funext fun s => heatGram_expand r m t s
  rw [he]
  apply integrable_finset_sum
  intro p _
  exact (integrableOn_exp_mul_Ioi
    (neg_neg_of_pos (add_pos (hr _) (hr _))) 0).mul_const _

/-- The signed ordered-pair trace is literally twice the integrated
square of the same coherent heat fold. No pairwise absolute values. -/
theorem Q_eq_heatGram_integral (r : I → ℝ) (m : I → Coord → ℝ → ℝ)
    (hr : ∀ i,0 < r i) (t : ℝ) :
    Q r m t=2*(∫ s : ℝ in Set.Ioi 0,heatGram r m t s) := by
  classical
  simp_rw [heatGram_expand]
  rw [integral_finset_sum Finset.univ (fun p _ =>
    (integrableOn_exp_mul_Ioi
      (neg_neg_of_pos (add_pos (hr p.1.1) (hr p.1.2))) 0).mul_const
        (cellProduct m p t)),Finset.mul_sum]
  unfold Q
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_mul_const,scalar_laplace_inverse _ (add_pos (hr _) (hr _))]
  unfold cauchyPair
  ring

theorem Q_nonnegative (r : I → ℝ) (m : I → Coord → ℝ → ℝ)
    (hr : ∀ i,0 < r i) (t : ℝ) : 0 ≤ Q r m t := by
  rw [Q_eq_heatGram_integral r m hr t]
  exact mul_nonneg (by norm_num)
    (integral_nonneg (heatGram_nonnegative r m t))

/-- Original centered resolvent as coherent output form minus the
positive Cauchy form. The cancellation is signed, not absolute. -/
def centeredTrace (a : ℝ) (r : I → ℝ)
    (m : I → Coord → ℝ → ℝ) (t : ℝ) :=
  ∑ p : PairCoord I,
    (1/a-1/(r p.1.1+r p.1.2)) * (2*cellProduct m p t)

theorem centeredTrace_eq (a : ℝ) (r : I → ℝ)
    (m : I → Coord → ℝ → ℝ) (t : ℝ) :
    centeredTrace a r m t = 2/a*H m t-Q r m t := by
  classical
  unfold centeredTrace H Q cauchyPair
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem centeredTrace_signed_upper (a : ℝ) (r : I → ℝ)
    (m : I → Coord → ℝ → ℝ) (hr : ∀ i,0 < r i) (t : ℝ) :
    centeredTrace a r m t ≤ 2/a*H m t := by
  rw [centeredTrace_eq]
  linarith [Q_nonnegative r m hr t]

/-- At a coherent zero, every remaining centered contribution is
nonpositive, regardless of individual pair signs. -/
theorem centeredTrace_coherent_zero (a : ℝ) (r : I → ℝ)
    (m : I → Coord → ℝ → ℝ) (hr : ∀ i,0 < r i) (t : ℝ)
    (h : H m t=0) : centeredTrace a r m t ≤ 0 := by
  simpa [h] using centeredTrace_signed_upper a r m hr t


/-- Equal-rate fibre sums are sufficient for the actual heat fold.
Two entries can be merged without discarding their signed coherence. -/
theorem equal_rate_heat_merge (r s a b : ℝ) :
    Real.exp (-r*s)*a + Real.exp (-r*s)*b =
      Real.exp (-r*s)*(a+b) := by ring

/-- The integrated signed nonlinear consumer can be read from the
difference of two endpoint traces and the integrated coherent square.
No pointwise nonlinear forcing bound is used here. -/
theorem integrated_trace_residual_bound
    (F G QT Q0 PT P0 H J eT e0 eH : ℝ)
    (hF : 4*F=QT-Q0+2*H) (hG : 4*G=PT-P0+2*J)
    (ht : |QT-PT| ≤ eT) (h0 : |Q0-P0| ≤ e0)
    (hh : |H-J| ≤ eH) :
    4*|F-G| ≤ eT+e0+2*eH := by
  have he : 4*(F-G) = (QT-PT)-(Q0-P0)+2*(H-J) := by linarith
  have h := abs_add_le ((QT-PT)-(Q0-P0)) (2*(H-J))
  rw [← he, abs_mul, abs_mul] at h
  have hs' : |(QT-PT)-(Q0-P0)| ≤ |QT-PT|+|Q0-P0| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le (QT-PT) (-(Q0-P0))
  norm_num at h
  linarith [hs']

#print axioms equal_rate_heat_merge
#print axioms integrated_trace_residual_bound


/-- The original fixed-output cells are merged only when their literal
heat rates coincide. Empty groups are retained as zero. -/
def rateGroupedCells {J : Type*} [DecidableEq J]
    (g : I → J) (m : I → Coord → ℝ → ℝ) : J → Coord → ℝ → ℝ :=
  fun j c t => ∑ i ∈ Finset.univ.filter (fun i => g i=j), m i c t

theorem rate_grouped_heatFold {J : Type*} [Fintype J] [DecidableEq J]
    (g : I → J) (r : J → ℝ) (m : I → Coord → ℝ → ℝ)
    (t s : ℝ) (c : Coord) :
    heatFold (fun i => r (g i)) m t s c =
      heatFold r (rateGroupedCells g m) t s c := by
  classical
  unfold heatFold rateGroupedCells
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

theorem rate_grouped_Q {J : Type*} [Fintype J] [DecidableEq J]
    (g : I → J) (r : J → ℝ) (m : I → Coord → ℝ → ℝ)
    (hr : ∀ j, 0 < r j) (t : ℝ) :
    Q (fun i => r (g i)) m t = Q r (rateGroupedCells g m) t := by
  have hh : heatGram (fun i => r (g i)) m t =
      heatGram r (rateGroupedCells g m) t := by
    funext s
    unfold heatGram
    simp_rw [rate_grouped_heatFold g r m]
  rw [Q_eq_heatGram_integral _ _ (fun i => hr (g i)) t,
    Q_eq_heatGram_integral _ _ hr t, hh]

#print axioms rate_grouped_heatFold
#print axioms rate_grouped_Q


/-- The original positive endpoint receiver is the sum of two squared
norms. A bounded mask norm can be removed in either direction; the
coherent cross contribution must not be discarded. -/
theorem masked_positive_trace_budget (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a ≤ b+c) (hba : b ≤ a+c) :
    a^2 ≤ 2*b^2+2*c^2 ∧ b^2 ≤ 2*a^2+2*c^2 := by
  have h1 : a^2 ≤ (b+c)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (add_nonneg hb hc))]
  have h2 : b^2 ≤ (a+c)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (add_nonneg hb (add_nonneg ha hc))]
  constructor <;> nlinarith [sq_nonneg (b-c),sq_nonneg (a-c)]

/-- Exact cross-term payment after a signed cell mask. This scalar
inequality is valid for the endpoint/time Hilbert norm of the actual
heat fold, not an assumption that the mask is an invariant ODE. -/
theorem masked_positive_trace_young (a b ε : ℝ) (hε : 0 < ε) :
    (a+b)^2 ≤ (1+ε)*a^2+(1+1/ε)*b^2 := by
  apply (mul_le_mul_left₀ hε).mp
  field_simp [ne_of_gt hε]
  nlinarith [sq_nonneg (ε*a-b)]

#print axioms masked_positive_trace_budget
#print axioms masked_positive_trace_young


/-- The output-ball cubic count can be charged to an actual input
square at the critical distant-input threshold. No extra power of
the output radius is required. -/
theorem distant_cubic_count_budget (H L p : ℝ)
    (hH : 0 ≤ H) (hL : 0 < L) (hp : L^2*H^3 ≤ 4*p^2) :
    H^3 ≤ 4*p^2/L^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hL)).2
  nlinarith only [hp]

#print axioms distant_cubic_count_budget


/-- Actual distant angular mask: output fifth-power count can be
charged to the fourth power of a comparable input radius. -/
theorem distant_angular_count_budget (h L p : ℝ)
    (hL : 0<L) (hp : L^4*h^5 ≤ 16*p^4) :
    h^5 ≤ 16*p^4/L^4 := by
  apply (le_div_iff₀ (pow_pos hL 4)).2
  nlinarith only [hp]

#print axioms distant_angular_count_budget


/-- Exact squared shell-coefficient allocations for the original
mixed cell: low leg critical or high leg critical. -/
theorem mixed_separated_shell_squared (p t : ℝ) (hp : 0<p) (ht : 0<t) :
    p^3 = (p/t)^2*(p*t^2) ∧
    p^3 = (p/t)*(t*p^2) := by
  constructor <;> field_simp [ne_of_gt ht] <;> ring

/-- For comparable inputs, the actual near-antipodal angular loss
adds two powers of the output/input ratio to the cubic output count. -/
theorem mixed_angular_shell_squared (h t : ℝ) (ht : 0<t) :
    h^3*(h/t)^2 = (h/t)^5*t^3 := by
  field_simp [ne_of_gt ht] <;> ring

#print axioms mixed_separated_shell_squared
#print axioms mixed_angular_shell_squared


/-- Critical energy allocations on the literal mixed triad with
two comparable high radii. These are squared coefficient identities;
the Waleffe and shell-summation premises are supplied separately. -/
theorem critical_mixed_triad_shell_squared (p t : ℝ) (hp : 0<p) (ht : 0<t) :
    p^5*t^2 = (p/t)^4*(p*t^3*t^3) ∧
    p^5*t^2 = (p/t)^2*(t*p^3*t^3) := by
  constructor <;> field_simp [ne_of_gt ht] <;> ring

/-- Viscosity absorption for the actual mixed critical energy receiver.
This does not assert the uniform joint occupancy hypothesis. -/
theorem critical_joint_absorption (x y dx nu c theta b : ℝ)
    (hy : 0 ≤ y) (hsmall : c*theta ≤ nu)
    (h : dx+2*nu*y ≤ c*theta*y+b*x) :
    dx+nu*y ≤ b*x := by
  have h1 := mul_le_mul_of_nonneg_right hsmall hy
  linarith

#print axioms critical_mixed_triad_shell_squared
#print axioms critical_joint_absorption


/-- Squared low-shell allocations when the two other legs pay the
critical dissipation. The low-minority gain uses the original
signed complete-triad coefficient. -/
theorem mixed_low_energy_shell_squared (p h : ℝ) (hh : h≠0) :
    p^5*h^2 = (p^5/h^4)*(h^3*h^3) ∧
    p^7 = (p^7/h^6)*(h^3*h^3) := by
  constructor <;> field_simp [hh] <;> ring

#print axioms mixed_low_energy_shell_squared


/-- Squared coefficient budgets after the original signed area/radius
gain and fixed-output incidence count. The incidence count is a
separate geometric estimate, not assumed in this identity. -/
theorem angular_incidence_shell_squared (l h s : ℝ) (hh : h ≠ 0) :
    (l*h*s)^2*l*(1+l*s)^2 =
      (l^3*s^2*(1+l*s)^2/h^4)*h^6 := by
  field_simp [hh] <;> ring

theorem equal_majority_shell_squared (h d : ℝ) (hh : h ≠ 0) :
    (h*d)^2*h^2*(1+d) =
      (d^2*(1+d)/h^2)*h^6 := by
  field_simp [hh] <;> ring

#print axioms angular_incidence_shell_squared
#print axioms equal_majority_shell_squared


/-- Joint angular/radial incidence allocation on comparable shells.
The actual cylinder/slab lattice count is an analytic input. -/
theorem joint_angle_radius_incidence_budget (h s d : ℝ) (hh : h≠0) :
    h^4*s^2*d^2*(1+h*s)^2*(1+h*d) =
    (s*d/h)^2*(1+h*s)^2*(1+h*d)*h^6 := by
  field_simp [hh] <;> ring

#print axioms joint_angle_radius_incidence_budget

end
end DASHI.NavierStokes.RealCauchyTrace
