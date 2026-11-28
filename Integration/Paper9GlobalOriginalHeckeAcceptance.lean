import Integration.Paper9NativeOriginalFiniteGateAdmissions
import Integration.Paper9SeparatedCusp

/-! SOURCE-WRITTEN / KERNEL PENDING.

Canonical global original Hecke acceptance. The previous roadmap
incorrectly separated the integer-array-to-analytic coefficient weld
as an unwritten task. ConcreteSectorConsumer.prefixCast,
FiniteResidualCheck.sectorSound, diagonalChecked/sliceChecked and
NativeOriginalFiniteGateAdmissions already form the source proof
chain. This module makes that complete chain reachable from a single
Lean entrypoint. All three theorems concern the original jTarget and
actualProduct, with no user-supplied coefficient or cusp premises.

This is NOT an Agda/Bishop same-carrier proof, nor a Lean kernel receipt.
-/
namespace Integration.Paper9GlobalOriginalHeckeAcceptance

open Integration.Paper9CM163LiteralPacket
open Integration.Paper9NativeOriginalFiniteGateAdmissions
open Integration.Paper9Hecke41ChartGeometry
open Integration.Paper9HeckeProductAssembly
open Integration.MoonshineEisensteinAgdaTarget

theorem originalDiagonal :
    ∀ τ, actualProduct τ (jTarget τ) =
      (packet 82 diagCoeff).eval (jTarget τ) :=
  actualDiagonal originalDiagonalCertificate

theorem originalSlice :
    ∀ τ, actualProduct τ (-640320^3) =
      (packet 42 sliceCoeff).eval (jTarget τ) :=
  actualSlice originalSliceCertificate

theorem originalSymmetry :
    ∀ τ σ, actualProduct τ (jTarget σ) = actualProduct σ (jTarget τ) :=
  Integration.Paper9SeparatedCusp.actualSymmetry

#print axioms originalDiagonal
#print axioms originalSlice
#print axioms originalSymmetry

end Integration.Paper9GlobalOriginalHeckeAcceptance
