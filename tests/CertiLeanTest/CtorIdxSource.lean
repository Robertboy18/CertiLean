/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.CtorIdxRecording

/-! # Source runs of a constructor index -/

namespace CertiLeanTest.CtorIdxSource

open Lean Compiler.LCNF CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318 CtorIdxCodeName

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

private noncomputable abbrev prepared := Color.ctorIdx.certified.byteIndex

open Color.ctorIdx.certified (byteIndexBody)

example : FramedByteRuns Color.ctorIdx.certified.program Color.ctorIdx.certified.function byteIndexBody.parameter
    (.let byteIndexBody.saved (.let byteIndexBody.result
      (.dec byteIndexBody.saved.fvarId 1 true false none (.return byteIndexBody.result.fvarId))))
    Source.Model.ByteTagSound UInt8.toNat := Color.ctorIdx.certified.byteIndexRuns

theorem recorded_runs (byte : UInt8) (runtime : Concrete.Runtime.Interface) (memory : Concrete.Memory.State) :
    ∃ code finalSource finalMemory, prepared.candidate.row.declaration.value = .code code ∧
      Exec (Runtime.model Source.Model.prims) .empty
        (Runtime.State.empty.write byteIndexBody.parameter.fvarId (.scalar (.uint8 byte))) code
        (.returned (.tagged byte.toNat) finalSource) ∧
      finalSource.heap = Runtime.Heap.empty ∧ finalSource.next = 0 ∧ memory.PreservesExistingBlocks finalMemory ∧
      ∀ continuation, ClightSemantics.Steps (Concrete.clightModel prepared.linked.program runtime)
        (Concrete.Laws.Clight1FunctionEntry prepared.linked.program runtime)
        (.calling (.internal prepared.candidate.row.lowered.function) [.int byte.toUInt32] continuation memory)
        (List.replicate 71 runtime.emptyTrace)
        (.returning (.long (Concrete.Runtime.taggedWord byte.toNat)) continuation.callContinuation finalMemory) := by
  obtain ⟨code, finalSource, finalMemory, code_eq, source, heap, frontier, frame, steps⟩ :=
    prepared.concreteRuns Color.ctorIdx.certified.checks byteIndexBody Source.Model.prims.partialApply byte
      (Runtime.State.empty.write byteIndexBody.parameter.fvarId (.scalar (.uint8 byte)))
      (by simp [Runtime.State.read_write]) .empty runtime memory
  exact ⟨code, finalSource, finalMemory, code_eq, (source _).2 rfl, heap, frontier, frame, steps⟩

example : ¬ Nonempty (ByteIndex.SourceBody { prepared.candidate.row.declaration with
    value := .code (.return byteIndexBody.parameter.fvarId) }) := by
  rintro ⟨body⟩
  cases body.value_eq

example : ¬ Nonempty (ByteIndex.SourceBody { prepared.candidate.row.declaration with
    params := #[{ byteIndexBody.parameter with type := ImpureType.uint16 }] }) := by
  rintro ⟨body⟩
  have types := congrArg (fun params : Array (Param .impure) => params[0]?.map (·.type)) body.parameters_eq
  change some ImpureType.uint16 = some body.parameter.type at types
  rw [body.type_eq] at types
  exact (by decide : (``UInt16 : Name) ≠ ``UInt8) (congrArg Expr.constName! (Option.some.inj types))

end CertiLeanTest.CtorIdxSource
