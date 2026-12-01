import Synthesis.NavierStokesOriginalModalPressureEnvelopeExact

/-! Keep the actual cutoff family and selected subsequence, nonlinear
modal equation, integrated strong convergence, joint energy budget and
pressure-input envelope together. This consumes original constructors,
not a new compactness hypothesis or physical-space regularity theorem. -/
namespace DASHI.NavierStokes.PhysicalMixed
open DASHI.NavierStokes.EuclideanMidpoint
open DASHI.NavierStokes.RealContinuation
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem original_periodic_joint_modal_pressure_witness
    (ν B T : ℝ) (hν : 0<ν) (hB : 0≤B) (hT : 0≤T)
    (u₀ : Lattice → CVec3) (hmean : u₀ 0=0)
    (hr : ∀ k i,u₀ (-k) i=star (u₀ k i))
    (ht : ∀ k,outputDot (embedMode k) (u₀ k)=0)
    (hE : ∀ S : Finset Lattice,∑ k ∈ S,phaseMass (u₀ k)≤B) :
    ∃ X : (N : ℕ) → ℝ → FiniteState N,∃ σ : ℕ → ℕ,StrictMono σ ∧
      ∃ V : Lattice → ℝ → CVec3,
        (∀ N,X N 0=initialProjection u₀ N) ∧
        (∀ N,∃ a<0,SolvesOn (finiteForce N ν) (X N) (Ioi a)) ∧
        (∀ k,Continuous (V k)) ∧
        (∀ k,V k 0=u₀ k) ∧
        (∀ t∈Icc 0 T,∀ S : Finset Lattice,∑ k ∈ S,phaseMass (V k t)≤B) ∧
        (∀ k t,t∈Icc 0 T → Tendsto (fun n=>zeroExtend (X (σ n) t) (embedMode k)) atTop (𝓝 (V k t))) ∧
        (∀ t∈Icc 0 T,V 0 t=0) ∧
        (∀ t∈Icc 0 T,∀ k,outputDot (embedMode k) (V k t)=0) ∧
        (∀ t∈Icc 0 T,∀ k i,V (-k) t i=star (V k t i)) ∧
        (∀ n,Summable (fun k : Lattice=>∫ t in 0..T,phaseMass (zeroExtend (X (σ n) t) (embedMode k)-V k t))) ∧
        Tendsto (fun n=>∑' k : Lattice,∫ t in 0..T,phaseMass (zeroExtend (X (σ n) t) (embedMode k)-V k t))
          atTop (𝓝 0) ∧
        (∀ k ≠ 0,∀ i,∀ t∈Icc 0 T,
          V k t i=u₀ k i+(-((ν*massSq (embedMode k):ℝ):ℂ))*(∫ s in 0..t,V k s i)+
            ∫ s in 0..t,modeForceSeries k (fun p=>V p s) i) ∧
        (∀ t∈Icc 0 T,
          Summable (fun k=>phaseMass (V k t)) ∧
          Summable (fun k=>∫ s in 0..t,massSq (embedMode k)*phaseMass (V k s)) ∧
          (∑' k,phaseMass (V k t))+2*ν*(∑' k,∫ s in 0..t,
            massSq (embedMode k)*phaseMass (V k s))≤B) ∧
        (∀ t∈Icc 0 T,∀ k : Lattice,
          Summable (fun p : Lattice=>amplitude (V p t)*amplitude (V (k-p) t)) ∧
          (∑' p : Lattice,amplitude (V p t)*amplitude (V (k-p) t))≤B) := by
  obtain ⟨X,σ,hσ,V,hx,hd,hv,hi,hEV,hconv,hm,htr,hreal,hs,he,hode⟩ :=
    original_periodic_modal_integral_limit ν B T hν hB hT u₀ hmean hr ht hE
  refine ⟨X,σ,hσ,V,hx,hd,hv,hi,hEV,hconv,hm,htr,hreal,hs,he,hode,?_,?_⟩
  · intro t ht'
    exact original_modal_limit_energy_inequality ν B T hν hB hT
      u₀ hr ht hE X hx hd σ V hconv t ht'
  · exact original_modal_pressure_envelope_from_energy B T V hEV

end
end DASHI.NavierStokes.PhysicalMixed
