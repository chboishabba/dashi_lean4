import Synthesis.NavierStokesOriginalPressureIntegratedTsumExact
import Synthesis.NavierStokesOriginalPressureWeightedDifferenceExact

/-! Exact time-integrated pressure stability on original modal U,V.
Port of the already existing integrated divergence-cell proof, with
r=1 rather than output-frequency amplification, SAME finite energy
budget and original squared modal strong error. No external pressure. -/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open DASHI.NavierStokes.RealContinuation
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem integrated_original_pressure_difference (T B : ℝ) (hT : 0≤T)
    (U V : Lattice → ℝ → CVec3)
    (hcU : ∀ k,ContinuousOn (U k) (Icc 0 T))
    (hcV : ∀ k,ContinuousOn (V k) (Icc 0 T))
    (hEU : ∀ t∈Icc 0 T,∀ S : Finset Lattice,∑ p ∈ S,phaseMass (U p t)≤B)
    (hEV : ∀ t∈Icc 0 T,∀ S : Finset Lattice,∑ p ∈ S,phaseMass (V p t)≤B)
    (herror : Summable (fun p : Lattice=>∫ t in 0..T,phaseMass (U p t-V p t)))
    (k : Lattice) (ε : ℝ) (he : 0<ε) :
    ‖(∫ t in 0..T,originalPressureSeries k (fun p=>U p t))-
      (∫ t in 0..T,originalPressureSeries k (fun p=>V p t))‖≤
      ((∑' p : Lattice,∫ t in 0..T,phaseMass (U p t-V p t))/ε+ε*B*T) := by
  classical
  let r : ℝ := 1
  let e := fun p : Lattice=>∫ t in 0..T,phaseMass (U p t-V p t)
  let A := fun p : Lattice=>∫ t in 0..T,pressureCell (embedMode k) (U p t) (U (k-p) t)
  let C := fun p : Lattice=>∫ t in 0..T,pressureCell (embedMode k) (V p t) (V (k-p) t)
  have hinj : Function.Injective (fun p : Lattice=>k-p) := fun _ _ h=>sub_left_injective h
  have hr : 0≤r := by norm_num [r]
  have he0 (p : Lattice) : 0≤e p :=
    intervalIntegral.integral_nonneg_of_forall hT fun t=>phaseMass_nonneg _
  have hsA : Summable A := (original_integrated_pressure_abs_summable T B hT U hcU hEU k).of_norm_bounded
    (fun p=>intervalIntegral.norm_integral_le_integral_norm hT)
  have hsC : Summable C := (original_integrated_pressure_abs_summable T B hT V hcV hEV k).of_norm_bounded
    (fun p=>intervalIntegral.norm_integral_le_integral_norm hT)
  have hmassU := integrated_finite_mass_bound T B hT U hcU hEU
  have hmassV := integrated_finite_mass_bound T B hT V hcV hEV
  have hbound (S : Finset Lattice) :
      ∑ p ∈ S,‖A p-C p‖≤r*((∑' p,e p)/ε+ε*B*T) := by
    have hi (W : Lattice → ℝ → CVec3) (hc : ∀ p,ContinuousOn (W p) (Icc 0 T)) (p : Lattice) :
        IntervalIntegrable (fun t=>phaseMass (W p t)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact phaseMass_continuous.comp_continuousOn (hc p)
    have hdiff (p : Lattice) :
        IntervalIntegrable (fun t=>phaseMass (U p t-V p t)) volume 0 T :=
      hi (fun p t=>U p t-V p t) (fun p=>(hcU p).sub (hcV p)) p
    have ha (p : Lattice) :
        IntervalIntegrable (fun t=>pressureCell (embedMode k) (U p t) (U (k-p) t)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact original_pressureCell_continuousOn k _ _ T (hcU p) (hcU (k-p))
    have hb (p : Lattice) :
        IntervalIntegrable (fun t=>pressureCell (embedMode k) (V p t) (V (k-p) t)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact original_pressureCell_continuousOn k _ _ T (hcV p) (hcV (k-p))
    have hterm (p : Lattice) :
        ‖A p-C p‖≤r/2*((e p+e (k-p))/ε+ε*
          ((∫ t in 0..T,phaseMass (U (k-p) t))+(∫ t in 0..T,phaseMass (V p t)))) := by
      dsimp [A,C]
      rw [← intervalIntegral.integral_sub (ha p) (hb p)]
      apply (intervalIntegral.norm_integral_le_integral_norm hT).trans
      have hm := (((hdiff p).add (hdiff (k-p))).div_const ε).add
        (((hi U hcU (k-p)).add (hi V hcV p)).const_mul ε)
      have h := intervalIntegral.integral_mono_on hT ((ha p).sub (hb p)).norm
        (hm.const_mul (r/2)) (by
          intro t _
          have hh := original_pressure_cell_difference_bound (embedMode k) (U p t) (U (k-p) t)
            (V p t) (V (k-p) t) i ε he
          convert hh using 1 <;> ring)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (((hdiff p).add (hdiff (k-p))).div_const ε)
          (((hi U hcU (k-p)).add (hi V hcV p)).const_mul ε),
        intervalIntegral.integral_div,intervalIntegral.integral_add (hdiff p) (hdiff (k-p)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hi U hcU (k-p)) (hi V hcV p)] at h
      exact h
    have h1 := herror.sum_le_tsum S (fun p _=>he0 p)
    have h2 : ∑ p ∈ S,e (k-p)≤∑' p,e p := by
      rw [← Finset.sum_image hinj.injOn]
      exact herror.sum_le_tsum _ (fun p _=>he0 p)
    have h3 : (∑ p ∈ S,∫ t in 0..T,phaseMass (U (k-p) t))≤B*T := by
      rw [← Finset.sum_image hinj.injOn]
      exact hmassU _
    calc
      _ ≤ ∑ p ∈ S,r/2*((e p+e (k-p))/ε+ε*
          ((∫ t in 0..T,phaseMass (U (k-p) t))+(∫ t in 0..T,phaseMass (V p t)))) :=
        Finset.sum_le_sum fun p _=>hterm p
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,
          Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
        have hE := div_le_div_of_nonneg_right (add_le_add h1 h2) he.le
        have hM := mul_le_mul_of_nonneg_left (add_le_add h3 (hmassV S)) he.le
        have h := mul_le_mul_of_nonneg_left (add_le_add hE hM) (show 0≤r/2 by positivity)
        convert h using 1 <;> ring
  have hnorm := summable_of_sum_le (fun p=>norm_nonneg (A p-C p)) hbound
  rw [original_pressure_time_tsum_exchange T B hT U hcU hEU k,
    original_pressure_time_tsum_exchange T B hT V hcV hEV k]
  change ‖(∑' p,A p)-(∑' p,C p)‖≤_
  rw [← hsA.tsum_sub hsC]
  simpa [r] using ((norm_tsum_le_tsum_norm hnorm).trans
    (Real.tsum_le_of_sum_le (fun _=>norm_nonneg _) hbound))


end
end DASHI.NavierStokes.PhysicalMixed
