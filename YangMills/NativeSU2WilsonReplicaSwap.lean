import Mathlib
import YangMills.NativeSU2WilsonHaarResponse

/-!
# Coordinate-wise replica swap for native SU(2) product Haar measure

This module proves that swapping two independent replicas of `NativeLinks L`
on any finite subset `M` of link coordinates `(x, μ)` preserves the product
Haar measure.  This is the measure-theoretic engine for two-replica
disconnected-cluster cancellation.
-/

namespace RequestProject.YangMills

open MeasureTheory

def nativeLinksSwap {L : ℕ}
    (M : Finset (NativeTorusSite L × Fin 4)) :
    NativeLinks L × NativeLinks L → NativeLinks L × NativeLinks L :=
  fun uv =>
    (fun x μ => if (x, μ) ∈ M then uv.2 x μ else uv.1 x μ,
     fun x μ => if (x, μ) ∈ M then uv.1 x μ else uv.2 x μ)

theorem nativeLinksSwap_involutive {L : ℕ}
    (M : Finset (NativeTorusSite L × Fin 4)) :
    Function.Involutive (nativeLinksSwap M) := by
  intro ⟨u, v⟩
  ext x μ <;> simp [nativeLinksSwap] <;> split_ifs <;> rfl

@[fun_prop] theorem nativeLinksSwap_measurable {L : ℕ}
    (M : Finset (NativeTorusSite L × Fin 4)) :
    Measurable (nativeLinksSwap M) := by
  unfold nativeLinksSwap
  apply Measurable.prodMk
  · refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    by_cases h : (x, μ) ∈ M
    · simp only [h, ↓reduceIte]
      fun_prop
    · simp only [h, ↓reduceIte]
      fun_prop
  · refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    by_cases h : (x, μ) ∈ M
    · simp only [h, ↓reduceIte]
      fun_prop
    · simp only [h, ↓reduceIte]
      fun_prop

private noncomputable def nativeUncurryEquiv (L : ℕ) :
    NativeLinks L ≃ᵐ (NativeTorusSite L × Fin 4 → NativeSU2) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv f := rfl
  right_inv f := funext fun ⟨x, μ⟩ => rfl
  measurable_toFun := by
    refine measurable_pi_lambda _ fun ⟨x, μ⟩ => ?_
    exact (measurable_pi_apply μ).comp (measurable_pi_apply x)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact measurable_pi_apply (x, μ)

private theorem nativeUncurryEquiv_measurePreserving (L : ℕ) [NeZero L] :
    MeasurePreserving (nativeUncurryEquiv L)
      ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
        Measure (NativeLinks L))
      (Measure.pi fun _ : NativeTorusSite L × Fin 4 =>
        ((nativeOneLinkHaar : ProbabilityMeasure NativeSU2) : Measure NativeSU2)) := by
  let h : Measure NativeSU2 := (nativeOneLinkHaar : ProbabilityMeasure NativeSU2)
  let μ : Measure (NativeLinks L) :=
    ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
      Measure (NativeLinks L))
  refine ⟨(nativeUncurryEquiv L).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [(nativeUncurryEquiv L).map_apply]
  have hpre :
      (nativeUncurryEquiv L) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun x => Set.univ.pi (fun ν => s (x, ν))) := by
    ext links
    simp [nativeUncurryEquiv]
  rw [hpre]
  change (Measure.pi (fun _ : NativeTorusSite L =>
    Measure.pi (fun _ : Fin 4 => h)))
      (Set.univ.pi (fun x => Set.univ.pi (fun ν => s (x, ν)))) = _
  rw [Measure.pi_pi (fun _ => Measure.pi (fun _ => h))]
  simp_rw [Measure.pi_pi (fun _ => h) _]
  exact (Fintype.prod_prod_type (fun p : NativeTorusSite L × Fin 4 => h (s p))).symm

private theorem measurePreserving_swap_mid
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ1 : Measure α) (μ2 : Measure β) [SigmaFinite μ1] [SigmaFinite μ2] :
    MeasurePreserving
      (fun x : (α × β) × (α × β) => ((x.2.1, x.1.2), (x.1.1, x.2.2)))
      ((μ1.prod μ2).prod (μ1.prod μ2))
      ((μ1.prod μ2).prod (μ1.prod μ2)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (α × β) × (α × β) ≃ᵐ α × (β × (α × β)))
      ((μ1.prod μ2).prod (μ1.prod μ2))
      (μ1.prod (μ2.prod (μ1.prod μ2))) :=
    measurePreserving_prodAssoc μ1 μ2 (μ1.prod μ2)
  have h2 : MeasurePreserving
      (fun x : α × (β × (α × β)) => (x.1, Prod.swap x.2))
      (μ1.prod (μ2.prod (μ1.prod μ2)))
      (μ1.prod ((μ1.prod μ2).prod μ2)) :=
    (MeasurePreserving.id μ1).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving
      (fun x : α × ((α × β) × β) => (x.1, MeasurableEquiv.prodAssoc x.2))
      (μ1.prod ((μ1.prod μ2).prod μ2))
      (μ1.prod (μ1.prod (μ2.prod μ2))) :=
    (MeasurePreserving.id μ1).prod (measurePreserving_prodAssoc μ1 μ2 μ2)
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        α × (α × (β × β)) ≃ᵐ (α × α) × (β × β))
      (μ1.prod (μ1.prod (μ2.prod μ2)))
      ((μ1.prod μ1).prod (μ2.prod μ2)) :=
    (measurePreserving_prodAssoc μ1 μ1 (μ2.prod μ2)).symm
  have h5 : MeasurePreserving
      (fun x : (α × α) × (β × β) => (Prod.swap x.1, x.2))
      ((μ1.prod μ1).prod (μ2.prod μ2))
      ((μ1.prod μ1).prod (μ2.prod μ2)) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id (μ2.prod μ2))
  have h6 : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (α × α) × (β × β) ≃ᵐ α × (α × (β × β)))
      ((μ1.prod μ1).prod (μ2.prod μ2))
      (μ1.prod (μ1.prod (μ2.prod μ2))) :=
    measurePreserving_prodAssoc μ1 μ1 (μ2.prod μ2)
  have h7 : MeasurePreserving
      (fun x : α × (α × (β × β)) => (x.1, MeasurableEquiv.prodAssoc.symm x.2))
      (μ1.prod (μ1.prod (μ2.prod μ2)))
      (μ1.prod ((μ1.prod μ2).prod μ2)) :=
    (MeasurePreserving.id μ1).prod (measurePreserving_prodAssoc μ1 μ2 μ2).symm
  have h8 : MeasurePreserving
      (fun x : α × ((α × β) × β) => (x.1, Prod.swap x.2))
      (μ1.prod ((μ1.prod μ2).prod μ2))
      (μ1.prod (μ2.prod (μ1.prod μ2))) :=
    (MeasurePreserving.id μ1).prod Measure.measurePreserving_swap
  have h9 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        α × (β × (α × β)) ≃ᵐ (α × β) × (α × β))
      (μ1.prod (μ2.prod (μ1.prod μ2)))
      ((μ1.prod μ2).prod (μ1.prod μ2)) :=
    (measurePreserving_prodAssoc μ1 μ2 (μ1.prod μ2)).symm
  exact h9.comp (h8.comp (h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))))))

theorem nativeLinksSwap_measurePreserving {L : ℕ} [NeZero L]
    (M : Finset (NativeTorusSite L × Fin 4)) :
    MeasurePreserving (nativeLinksSwap M)
      (((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)).prod
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)))
      (((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)).prod
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L))) := by
  let h : Measure NativeSU2 := (nativeOneLinkHaar : ProbabilityMeasure NativeSU2)
  let π : Measure (NativeTorusSite L × Fin 4 → NativeSU2) := Measure.pi (fun _ => h)
  let unc := nativeUncurryEquiv L
  have hUnc : MeasurePreserving (unc.prodCongr unc)
      (((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)).prod
        ((nativeProductLinkHaar L : ProbabilityMeasure (NativeLinks L)) :
          Measure (NativeLinks L)))
      (π.prod π) :=
    (nativeUncurryEquiv_measurePreserving L).prod (nativeUncurryEquiv_measurePreserving L)
  let p : NativeTorusSite L × Fin 4 → Prop := fun e => (e ∈ M)
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : NativeTorusSite L × Fin 4 => NativeSU2) p
  have hSplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : NativeTorusSite L × Fin 4 => h) p
  let eqvProd := eqv.prodCongr eqv
  have hEqvProd := hSplit.prod hSplit
  have hEqvProdSymm := hSplit.symm.prod hSplit.symm
  have hMid := measurePreserving_swap_mid
    (@Measure.pi (Subtype p) (fun _ => NativeSU2) (Subtype.fintype p) _ (fun _ => h))
    (Measure.pi fun _ : {i // ¬ p i} => h)
  have hFull := hUnc.symm.comp (hEqvProdSymm.comp (hMid.comp (hEqvProd.comp hUnc)))
  exact hFull

end RequestProject.YangMills
