import Synthesis.NavierStokes369CayleyRateMomentExact

/-!
Physical signed Waleffe transfer and Fourier-mask face defects, followed by
the additive residual coherence of a three-axis linear operator cube.
Classical algebra; DASHI application to the actual R93/R102/R135 and
R136 source. No assumption that nonlinear evolution commutes with cutoffs.
No continuum or kernel acceptance claimed.
-/
namespace DASHI.NavierStokes.ResidualCube

/-- Two adjacent-swap paths from ABC to CBA carry the same total
transported residual; the individual commutators need not vanish. -/
theorem three_axis_residual_coherence {R : Type*} [Ring R] (a b c : R) :
    c*(b*a-a*b)+(c*a-a*c)*b+a*(c*b-b*c) =
      (c*b-b*c)*a+b*(c*a-a*c)+(b*a-a*b)*c := by
  noncomm_ring

theorem three_axis_residual_endpoint {R : Type*} [Ring R] (a b c : R) :
    c*(b*a-a*b)+(c*a-a*c)*b+a*(c*b-b*c) = c*b*a-a*b*c := by
  noncomm_ring

/-- A Fourier mask must be applied to the reopened physical output
and both actual inputs. This is the coefficient of the bilinear
nonlinear projection defect, not a claim of factorization. -/
theorem fourier_mask_cell_residual {R : Type*} [CommRing R]
    (wk wp wq cell : R) :
    wk*cell-(wp*wq)*cell = (wk-wp*wq)*cell := by ring

/-- Actual R93 three-leg signed transfer. The constant weight helicity
term is exactly zero, so the localized cutoff derivative is a
difference-of-weights commutator, not a sign of the helicity itself. -/
theorem localized_waleffe_face (lk lp lq A ck cp cq c : ℝ) :
    ck*lk*((lq-lp)*A)+cp*lp*((lk-lq)*A)+cq*lq*((lp-lk)*A) =
      (ck-c)*lk*((lq-lp)*A)+(cp-c)*lp*((lk-lq)*A)+
        (cq-c)*lq*((lp-lk)*A) := by ring

/-- The physical low-minority radius coefficient is small from the
triangle difference, before any shell enumeration. The geometric
amplitude bound remains a distinct actual source fact. -/
theorem low_minority_radius_gain (l p q A : ℝ)
    (hl : 0 ≤ l) (hd : |q-p| ≤ l) :
    |2*l*(q-p)*A| ≤ 2*l*l*|A| := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*l)) (abs_nonneg A)

/-- A finite shell allocation uses the smaller of the two energy
amplitudes, while retaining the sum of the actual dissipations. -/
theorem local_mixed_shell_budget (e f d g m : ℝ)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hm : min e f ≤ m) :
    min (e*g) (f*d) ≤ m*(d+g) := by
  by_cases h : e ≤ f
  · have hem : e ≤ m := by simpa [min_eq_left h] using hm
    calc
      min (e*g) (f*d) ≤ e*g := min_le_left _ _
      _ ≤ m*g := mul_le_mul_of_nonneg_right hem hg
      _ ≤ m*(d+g) := by
        have hm0 := le_trans he hem
        nlinarith [mul_nonneg hm0 hd]
  · have hfe : f ≤ e := le_of_lt (lt_of_not_ge h)
    have hfm : f ≤ m := by simpa [min_eq_right hfe] using hm
    calc
      min (e*g) (f*d) ≤ f*d := min_le_right _ _
      _ ≤ m*d := mul_le_mul_of_nonneg_right hfm hd
      _ ≤ m*(d+g) := by
        have hm0 := le_trans hf hfm
        nlinarith [mul_nonneg hm0 hg]

#print axioms three_axis_residual_coherence
#print axioms localized_waleffe_face
#print axioms local_mixed_shell_budget


/-- Full R102 low-minority coefficient including the positive Waleffe
denominator. Here d, Q, s are the actual nonnegative majority radius
difference, four-area, and signed radius-sum magnitude. -/
theorem low_minority_full_waleffe_gain (l p h Q d s : ℝ)
    (hl : 0 < l) (hp : 0 < p) (hh : 0 < h)
    (hQ0 : 0 ≤ Q) (hd0 : 0 ≤ d) (hs0 : 0 ≤ s)
    (hQ : Q ≤ 2*l*p) (hd : d ≤ l) (hs : s ≤ 2*h) :
    2*l*d*(Q*s/(4*l*p*h)) ≤ 2*l*l := by
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < 4*l*p*h)).2
  have h1 := mul_le_mul hd hQ hQ0 hl.le
  have h2 := mul_le_mul h1 hs hs0 (by positivity : 0 ≤ l*(2*l*p))
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*l)
  convert h3 using 1 <;> ring

/-- Full high-minority coefficient. The actual triangular signed
radius-sum magnitude s<=2*l, not just an arbitrary high-rate bound,
supplies the low/high suppression. Other high leg by permutation. -/
theorem high_minority_full_waleffe_gain (l p h Q d s : ℝ)
    (hl : 0 < l) (hp : 0 < p) (hh : 0 < h)
    (hQ0 : 0 ≤ Q) (hd0 : 0 ≤ d) (hs0 : 0 ≤ s)
    (hQ : Q ≤ 2*l*h) (hd : d ≤ h) (hs : s ≤ 2*l) :
    2*p*d*(Q*s/(4*l*p*h)) ≤ 2*l*h := by
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < 4*l*p*h)).2
  have h1 := mul_le_mul hd hQ hQ0 hh.le
  have h2 := mul_le_mul h1 hs hs0 (by positivity : 0 ≤ h*(2*l*h))
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*p)
  convert h3 using 1 <;> ring

/-- With l,h the positive square roots of shell scales L,H, the
literal Bernstein-weighted block coefficient L^(5/2)*H has exact
two-gap or one-gap allocation to critical and dissipative weights.
The physical Fourier shell aggregation remains an analytic theorem. -/
theorem low_leg_critical_shell_factor (l h : ℝ) (hh : h ≠ 0) :
    l^5*h^2 = (l/h)^4*(l*h^3*h^3) := by
  field_simp [hh] <;> ring

theorem high_leg_critical_shell_factor (l h : ℝ) (hh : h ≠ 0) :
    l^5*h^2 = (l/h)^2*(h*l^3*h^3) := by
  field_simp [hh] <;> ring

#print axioms low_minority_full_waleffe_gain
#print axioms high_minority_full_waleffe_gain
#print axioms low_leg_critical_shell_factor
#print axioms high_leg_critical_shell_factor


/-- Activity of the same signed shell block includes the actual phase
depletion and a half-gap. The other half-gap is retained for summation.
No assertion about the magnitude of activity on arbitrary trajectories. -/
theorem active_high_leg_allocation (d g z m : ℝ)
    (hg : 0 ≤ g) (h : d*g*z ≤ m) :
    d*g^2*z ≤ m*g := by
  calc
    d*g^2*z = (d*g*z)*g := by ring
    _ ≤ m*g := mul_le_mul_of_nonneg_right h hg

theorem active_low_leg_allocation (d g z m : ℝ)
    (hg : 0 ≤ g) (h : d*g*z ≤ m) :
    d*g^4*z ≤ m*g^3 := by
  calc
    d*g^4*z = (d*g*z)*g^3 := by ring
    _ ≤ m*g^3 := mul_le_mul_of_nonneg_right h (pow_nonneg hg _)

/-- The low-leg block coefficient is paid by its actual low critical
amplitude times the square of that shell frequency, and two critical
norm weights. l,h are square roots of the original shell scales. -/
theorem low_leg_activity_critical_factor (l h : ℝ) :
    l^5*h^2 = l^4*l*h*h := by ring

/-- One signed block's actual production is zero when its certified
envelope is zero. No division by an empty Fourier fibre. -/
theorem zero_envelope_signed_block (T E : ℝ)
    (h : |T| ≤ E) (hE : E = 0) : T = 0 := by
  have h0 : |T| ≤ 0 := hE ▸ h
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg T))

/-- Good and bad faces of the very same energy budget are combined
before using any continuation receiver. No derivative of the selector. -/
theorem signed_activity_absorption (X Y ν C A b p q : ℝ)
    (hY : 0 ≤ Y) (hp : p ≤ C*A*Y) (hq : q ≤ b*X)
    (hA : C*A ≤ ν) :
    p+q-2*ν*Y ≤ b*X-ν*Y := by
  have h := mul_le_mul_of_nonneg_right hA hY
  linarith only [hp,hq,h]

#print axioms active_high_leg_allocation
#print axioms active_low_leg_allocation
#print axioms signed_activity_absorption


/-- Closed physical triad phases under translation of spatial origin.
The phase exponents are imaginary on the actual Fourier source.  The
zero-sum constraint is the actual integer triad closure, not mod 3. -/
theorem closed_triad_translation_phase (a b c : ℂ)
    (h : a+b+c=0) :
    Complex.exp a * Complex.exp b * Complex.exp c = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_add, h, Complex.exp_zero]

/-- The pointed chart must retain all three closed-triad phases
until their joint multiplier is known to be one. -/
theorem closed_triad_phase_product (a b c x y z : ℂ)
    (h : a*b*c=1) : (a*x)*(b*y)*(c*z)=x*y*z := by
  calc
    (a*x)*(b*y)*(c*z) = (a*b*c)*(x*y*z) := by ring
    _ = _ := by rw [h, one_mul]

/-- Actual signed sum before taking the positive excess.  A negative
production block is never charged as positive activity. -/
theorem signed_parent_excess (T W ν : ℝ) :
    T ≤ ν*W + max (T-ν*W) 0 := by
  have h := le_max_left (T-ν*W) 0
  linarith

/-- Geometric weighted square leaf used in the high-shell parent
production envelope.  The full physical l2 sum uses R136's
geometric summation, not an assumed sign of a single triad. -/
theorem high_parent_weight (L H z : ℝ) (hH : H ≠ 0) :
    H*(L/H)^2*z^2 = L^2*z^2/H := by
  field_simp [hH] <;> ring

#print axioms closed_triad_translation_phase
#print axioms closed_triad_phase_product
#print axioms signed_parent_excess


/-- A literal low output of a divergence-free convolution uses the
output derivative, not the high input radius.  The high-input kinetic
product is then bounded by its actual dissipation allocation. -/
theorem high_high_kinetic_product (K p q a b : ℝ)
    (hK : 0 < K) (hp : K ≤ p) (hq : K ≤ q) :
    2*K^2*(a*b) ≤ p^2*a^2+q^2*b^2 := by
  have hp0 : 0 ≤ p := le_trans hK.le hp
  have hq0 : 0 ≤ q := le_trans hK.le hq
  have hp2 : K^2 ≤ p^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hp0 hK.le)]
  have hq2 : K^2 ≤ q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (add_nonneg hq0 hK.le)]
  have h1 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg b)
  have h3 := mul_nonneg (sq_nonneg K) (sq_nonneg (a-b))
  nlinarith only [h1,h2,h3]

/-- Exact scalar payment for the old parent rate weighted convolution:
for a fixed source shell J and parent H the rate-square mass has a
first-power tail in J/H, not the missing parabolic weight. -/
theorem parent_rate_tail_weight (J H : ℝ) (hH : H ≠ 0) :
    H*(J/H)^2 = J*(J/H) := by
  field_simp [hH] <;> ring

/-- Physical Fourier divergence-free identity: p+q=k and p·u=0
replace the apparent high derivative q·u by the actual output k·u. -/
theorem low_output_derivative_rewrite (pu qu ku : ℂ)
    (hclose : pu+qu=ku) (hdiv : pu=0) : qu=ku := by
  simpa [hdiv] using hclose

#print axioms high_high_kinetic_product
#print axioms low_output_derivative_rewrite


/-- Quadratic homological equation for an actual heat-rate input pair.
At a resonant output the original nonzero coefficient cannot be removed
by any quadratic coordinate correction. -/
theorem heat_quadratic_resonance_obstruction (rp rq rk b c : ℝ)
    (hr : rp+rq=rk) (hb : b ≠ 0) :
    b+(rk-rp-rq)*c ≠ 0 := by
  have hz : rk-rp-rq=0 := by linarith
  simpa [hz] using hb

theorem heat_quadratic_nonresonant_correction (rp rq rk b : ℝ)
    (h : rp+rq-rk ≠ 0) :
    b+(rk-rp-rq)*(b/(rp+rq-rk))=0 := by
  field_simp [h] <;> ring

/-- The literal heat-rate gap equals minus twice the input cross
gradient. This is R681's existing physical rate geometry used on the
homological equation, not a new arbitrary rate model. -/
theorem heat_rate_gap (ν pp qq pq kk : ℝ)
    (hk : kk=pp+qq+2*pq) :
    ν*pp+ν*qq-ν*kk = -2*ν*pq := by rw [hk]; ring

#print axioms heat_quadratic_resonance_obstruction
#print axioms heat_quadratic_nonresonant_correction
#print axioms heat_rate_gap


/-- Literal integer sphere coordinate for one fixed output and heat
gap. The doubled lattice retains parity rather than aliasing it. -/
theorem heat_gap_shifted_sphere (px py pz kx ky kz : ℤ) :
    (2*px-kx)^2+(2*py-ky)^2+(2*pz-kz)^2 =
    kx^2+ky^2+kz^2-4*(px*(kx-px)+py*(ky-py)+pz*(kz-pz)) := by
  ring

/-- A nonnegative squared sum cannot exceed its fibre count times the
squared sum of its entries, in the two-entry base case. Full divisor
counting and finite summation are in the accompanying analytic proof. -/
theorem resonant_two_entry_count_bound (a b : ℝ) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

#print axioms heat_gap_shifted_sphere


/-- Actual finite fibre count Cauchy bound using pinned Mathlib's
sum_mul_sq_le_sq_mul_sq, including an empty physical fibre. -/
theorem heat_gap_fibre_count_Cauchy {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι => (1 : ℝ)) f

/-- Scalar reciprocal-square tail majorant: exact telescoping leaf,
valid for nonzero integer heat gaps represented as real addresses. -/
theorem heat_gap_reciprocal_tail_leaf (x : ℝ) (hx : 1<x) :
    1/x^2 ≤ 1/(x-1)-1/x := by
  have hx0 : 0<x := by linarith
  have hx1 : 0<x-1 := by linarith
  have he : 1/(x-1)-1/x=1/(x*(x-1)) := by
    field_simp [ne_of_gt hx0,ne_of_gt hx1] <;> ring
  rw [he]
  apply (div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hx0 hx1)).2
  nlinarith

#print axioms heat_gap_fibre_count_Cauchy
#print axioms heat_gap_reciprocal_tail_leaf

end DASHI.NavierStokes.ResidualCube
