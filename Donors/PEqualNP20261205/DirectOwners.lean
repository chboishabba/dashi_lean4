import PEqualNP.Library.Machines.ComposeTime
import PEqualNP.Library.Machines.IterMeasure
import PEqualNP.Library.Machines.ReduceNP
import PEqualNP.Library.Machines.NormalForm
import PEqualNP.MetaComplexity.L014
import PEqualNP.MetaComplexity.L015
import PEqualNP.Library.Evasion.NoCollapseFinal
import PEqualNP.Search.L002Refutation
import PEqualNP.Search.L003Refutation
import PEqualNP.Search.L004Refutation

/-! Pinned direct source owners, not imported into the older DASHI build.
PEqualNP contributors, Apache-2.0, a4d76e17.
Do not confuse TM2 labelled statements with elementary physical steps.
-/
namespace DashiPEqualNPOwners

open PEqualNP.Library
open PEqualNP.Library.Machines

-- Actual donor composition, including both transfers. The third machine
-- consumes the output of the second; lengths are measured in encoded symbols.
theorem threePhase {α β γ δ A B C D : Type}
    (ea : α → List A) (eb : β → List B) (ec : γ → List C) (ed : δ → List D)
    (f : α → β) (g : β → γ) (h : γ → δ)
    (t1 t2 t3 l1 l2 : Nat → Nat)
    (hf : ComputableInTime ea eb f t1)
    (hg : ComputableInTime eb ec g t2)
    (hh : ComputableInTime ec ed h t3)
    (mt2 : Monotone t2) (mt3 : Monotone t3) (ml2 : Monotone l2)
    (b1 : ∀ a, (eb (f a)).length ≤ l1 (ea a).length)
    (b2 : ∀ b, (ec (g b)).length ≤ l2 (eb b).length) :
    ComputableInTime ea ed (fun a => h (g (f a)))
      (fun n => (t1 n + (2*l1 n+2) + t2 (l1 n)) +
        (2*l2 (l1 n)+2) + t3 (l2 (l1 n))) := by
  exact comp_time ea ec ed (fun a => g (f a)) h
    (fun n => t1 n + (2*l1 n+2) + t2 (l1 n))
    t3 (fun n => l2 (l1 n))
    (comp_time ea eb ec f g t1 t2 l1 hf hg mt2 b1)
    hh mt3 (fun a => (b2 (f a)).trans (ml2 (b1 a)))

#print axioms threePhase
#print axioms PEqualNP.Library.Machines.Iter.iter_run_bdd
#print axioms PEqualNP.Library.Machines.Iter.iter_polyTime_measure
#print axioms PEqualNP.Library.Machines.output_length_poly
#print axioms PEqualNP.Library.Machines.nf_decider
#print axioms PEqualNP.MetaComplexity.L014
#print axioms PEqualNP.MetaComplexity.L015
#print axioms PEqualNP.Library.Evasion.noScaledCollapse
#print axioms PEqualNP.Search.L002Refutation
#print axioms PEqualNP.Search.L003Refutation
#print axioms PEqualNP.Search.L004Refutation
end DashiPEqualNPOwners
