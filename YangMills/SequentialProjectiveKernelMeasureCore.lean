import Mathlib
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import YangMills.SequentialProjectiveCylinderMeasure

open Set MeasureTheory Preorder ProbabilityTheory

namespace RequestProject.YangMills

def realSequentialStepJoin
    (n : ℕ) :
    (((i : Finset.Iic n) → ℝ) × ℝ) → ((i : Finset.Iic (n + 1)) → ℝ) :=
  fun z =>
    IicProdIoc (X := fun _ : ℕ => ℝ) n (n + 1)
      (z.1, (MeasurableEquiv.piSingleton (X := fun _ : ℕ => ℝ) n) z.2)

theorem real_sequential_step_join_measurable
    (n : ℕ) : Measurable (realSequentialStepJoin n) := by
  unfold realSequentialStepJoin
  exact (measurable_IicProdIoc (X := fun _ : ℕ => ℝ)).comp
    (measurable_fst.prodMk
      ((MeasurableEquiv.piSingleton (X := fun _ : ℕ => ℝ) n).measurable.comp measurable_snd))

structure RealSequentialKernelExtensionProducer where
  sequence : RealSequentialProjectiveFamily
  initial : Measure ℝ
  initialProbability : IsProbabilityMeasure initial
  kernel : (n : ℕ) → Kernel ((i : Finset.Iic n) → ℝ) ℝ
  kernelMarkov : ∀ n, IsMarkovKernel (kernel n)
  baseFactorization :
    initial.map (MeasurableEquiv.piUnique ((fun _ : Finset.Iic 0 => ℝ))).symm =
      (sequence.marginal 0 : Measure ((i : Finset.Iic 0) → ℝ))
  stepFactorization :
    ∀ n : ℕ,
      (((sequence.marginal n : Measure ((i : Finset.Iic n) → ℝ)) ⊗ₘ kernel n).map
        (realSequentialStepJoin n)) =
      (sequence.marginal (n + 1) : Measure ((i : Finset.Iic (n + 1)) → ℝ))

namespace RealSequentialKernelExtensionProducer

noncomputable def globalMeasure
    (producer : RealSequentialKernelExtensionProducer) : Measure (ℕ → ℝ) := by
  letI : IsProbabilityMeasure producer.initial := producer.initialProbability
  letI : ∀ n, IsMarkovKernel (producer.kernel n) := producer.kernelMarkov
  exact Kernel.trajMeasure (X := fun _ : ℕ => ℝ) producer.initial producer.kernel

instance globalMeasureIsProbability
    (producer : RealSequentialKernelExtensionProducer) :
    IsProbabilityMeasure producer.globalMeasure := by
  unfold globalMeasure
  letI : IsProbabilityMeasure producer.initial := producer.initialProbability
  letI : ∀ n, IsMarkovKernel (producer.kernel n) := producer.kernelMarkov
  infer_instance

theorem globalMeasure_prefix_zero
    (producer : RealSequentialKernelExtensionProducer) :
    producer.globalMeasure.map (frestrictLe 0) =
      (producer.sequence.marginal 0 : Measure ((i : Finset.Iic 0) → ℝ)) := by
  unfold globalMeasure
  letI : IsProbabilityMeasure producer.initial := producer.initialProbability
  letI : ∀ n, IsMarkovKernel (producer.kernel n) := producer.kernelMarkov
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  simpa using producer.baseFactorization

theorem globalMeasure_prefix_succ
    (producer : RealSequentialKernelExtensionProducer)
    (n : ℕ)
    (hn :
      producer.globalMeasure.map (frestrictLe n) =
        (producer.sequence.marginal n : Measure ((i : Finset.Iic n) → ℝ))) :
    producer.globalMeasure.map (frestrictLe (n + 1)) =
      (producer.sequence.marginal (n + 1) :
        Measure ((i : Finset.Iic (n + 1)) → ℝ)) := by
  letI : IsProbabilityMeasure producer.initial := producer.initialProbability
  letI : ∀ k, IsMarkovKernel (producer.kernel k) := producer.kernelMarkov
  have hstep :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => ℝ) (μ₀ := producer.initial) (κ := producer.kernel) (a := n)
  have hjoin :
      realSequentialStepJoin n ∘
          (fun x : ℕ → ℝ => (frestrictLe n x, x (n + 1))) =
        frestrictLe (n + 1) := by
    funext x
    ext i
    have hi : (i : ℕ) ≤ n + 1 := Finset.mem_Iic.1 i.2
    simp only [Function.comp_apply, realSequentialStepJoin, IicProdIoc,
      MeasurableEquiv.piSingleton, frestrictLe, Finset.restrict,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    split_ifs with hle
    · rfl
    · have : (i : ℕ) = n + 1 := by omega
      simp [this]
  have hmapped := congrArg
    (fun μ : Measure (((i : Finset.Iic n) → ℝ) × ℝ) =>
      μ.map (realSequentialStepJoin n)) hstep
  dsimp only at hmapped
  rw [Measure.map_map (real_sequential_step_join_measurable n) (by fun_prop),
    hjoin] at hmapped
  rw [show producer.globalMeasure = Kernel.trajMeasure (X := fun _ : ℕ => ℝ) producer.initial producer.kernel by rfl] at hn ⊢
  rw [hn] at hmapped
  calc
    (Kernel.trajMeasure (X := fun _ : ℕ => ℝ) producer.initial producer.kernel).map (frestrictLe (n + 1)) =
        (((producer.sequence.marginal n : Measure ((i : Finset.Iic n) → ℝ)) ⊗ₘ
          producer.kernel n).map (realSequentialStepJoin n)) := hmapped.symm
    _ = (producer.sequence.marginal (n + 1) :
          Measure ((i : Finset.Iic (n + 1)) → ℝ)) := producer.stepFactorization n

theorem globalMeasure_prefix
    (producer : RealSequentialKernelExtensionProducer)
    (n : ℕ) :
    producer.globalMeasure.map (frestrictLe n) =
      (producer.sequence.marginal n : Measure ((i : Finset.Iic n) → ℝ)) := by
  induction n with
  | zero => exact producer.globalMeasure_prefix_zero
  | succ n ih => exact producer.globalMeasure_prefix_succ n ih

noncomputable def globalProbabilityMeasure
    (producer : RealSequentialKernelExtensionProducer) :
    ProbabilityMeasure (ℕ → ℝ) :=
  ⟨producer.globalMeasure, inferInstance⟩

theorem globalMeasure_projective
    (producer : RealSequentialKernelExtensionProducer) :
    IsProjectiveLimit producer.globalMeasure
      producer.sequence.inducedMeasureFamily := by
  rw [isProjectiveLimit_nat_iff
    producer.sequence.inducedMeasureFamily_projective]
  intro n
  dsimp only [RealSequentialProjectiveFamily.inducedMeasureFamily]
  rw [inducedFamily_Iic (X := fun _ : ℕ => ℝ) producer.sequence.measureSequence n]
  exact producer.globalMeasure_prefix n

theorem globalMeasure_unique
    (producer : RealSequentialKernelExtensionProducer)
    (ν : Measure (ℕ → ℝ))
    (hν :
      ∀ n : ℕ,
        ν.map (frestrictLe n) =
          (producer.sequence.marginal n : Measure ((i : Finset.Iic n) → ℝ))) :
    ν = producer.globalMeasure := by
  have hνProj :
      IsProjectiveLimit ν producer.sequence.inducedMeasureFamily := by
    rw [isProjectiveLimit_nat_iff
      producer.sequence.inducedMeasureFamily_projective]
    intro n
    dsimp only [RealSequentialProjectiveFamily.inducedMeasureFamily]
    rw [inducedFamily_Iic (X := fun _ : ℕ => ℝ) producer.sequence.measureSequence n]
    exact hν n
  exact hνProj.unique producer.globalMeasure_projective

end RealSequentialKernelExtensionProducer

end RequestProject.YangMills
