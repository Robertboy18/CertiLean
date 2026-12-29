/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ReleaseThen

/-!
# Releasing a retained intermediate

A big numerator passed to a remainder with divisor zero is returned
with an extra reference. If the caller owned the original count-one
allocation, the subsequent decrement restores that exact block.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open OwnedNumber

/-- One increment followed by the checked decrement restores the original
allocation including its count. The caller can have stored a copy of the
pointer in a local between these two operations. -/
theorem restore {original counted assigned : Memory.State} {b : Block}
    (p : CheckedProgram) (d : DigitTable)
    (count : DecRef.CountAt original b .zero 1)
    (writable : original.validAccess .int32 b 0 .writable = true)
    (inc : RefCountRuntimeLayer.IncrementMemory original b 1 counted)
    (same : counted.AgreesAt assigned b) :
    let rt := chosenBase p d.ghost
    ∃ restored, rt.externalCall decrement [.pointer b .zero] assigned rt.emptyTrace
        .undefined restored ∧
      assigned.store .int32 b 0 (.int 1) = some restored ∧ original.AgreesAt restored b := by
  have counts : RefCountRuntimeLayer.Includes (chosenBase p d.ghost) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).refCount
  have add : CertiLean.Runtime.RcModel.incRefN 1 1 = 2 := by
    rw [CertiLean.Runtime.RcModel.incRefN_ofNat 1 (k := 1) (by decide)]
    rfl
  have twice : DecRef.CountAt assigned b .zero 2 := by
    have read := inc.countAt count
    rw [add] at read
    exact (same.load _ _).symm.trans read
  have available : assigned.validAccess .int32 b 0 .writable = true :=
    (same.validAccess _ _ _).symm.trans ((inc.validAccess_eq b).trans writable)
  obtain ⟨restored, put⟩ := assigned.store_exists_of_validAccess _ _ _ (.int 1) available
  refine ⟨restored, counts.call (.heapDec (.inl rfl) (.decrement twice (by decide) put)), put, ?_⟩
  obtain ⟨back, write, agree⟩ := same.exists_store put
  obtain ⟨_, old, effect⟩ := inc
  cases count.unique old
  rcases effect with increment | ⟨unchanged, _⟩
  · have eq : back = original :=
      Memory.State.store_int32_of_load count (Memory.State.store_store increment write)
    exact eq ▸ agree
  · exact absurd (add.symm.trans unchanged) (by decide)

end CertiLean.EmitC.ArithmeticChain
