/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation.ByteIndex
public import CertiLean.EndToEnd.FramedByteRuns
public import CertiLean.Source.ByteTag

/-! # Source side of the byte-index body

`SourceBody` records the shape of the impure declaration: one `uint8` parameter, a box of it, a
call of `getObjTagNat` on the boxed value, a decrement of the box and a return of the call result.
`SourceBody.exec_only` shows that, for primitives satisfying `Source.Model.ByteTagSound`, each
execution of this body from a state where the parameter holds a byte returns `.tagged byte.toNat`.
`Prepared.concreteRuns` pairs the source run under the default primitives (with any partial
application) with the 71-step Clight run of the checked caller, and `Prepared.framedByteRuns`
builds `FramedByteRuns` with contract `ByteTagSound` and payload `UInt8.toNat`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ByteIndex

open Lean Compiler.LCNF CertiLean.CompCert.V318

/-- Evidence about the impure inputs to emission, not about their C lowering. -/
structure SourceBody (declaration : Decl .impure) where
  parameter : Param .impure
  saved : LetDecl .impure
  result : LetDecl .impure
  parameters_eq : declaration.params = #[parameter]
  type_eq : parameter.type = ImpureType.uint8
  value_eq : declaration.value = .code (.let saved (.let result
    (.dec saved.fvarId 1 true false none (.return result.fvarId))))
  box_eq : saved.value = .box ImpureType.uint8 parameter.fvarId
  call_eq : result.value = .fap ``getObjTagNat #[.erased, .fvar saved.fvarId]

/-- Each admitted execution of the actual source code has the same result and local writes. -/
theorem SourceBody.exec_only {declaration : Decl .impure} (body : SourceBody declaration)
    {primitives : Runtime.Primitives} (sound : Source.Model.ByteTagSound primitives)
    {code : Code .impure} (actual : declaration.value = .code code)
    {byte : UInt8} {state : Runtime.State} (input : state.read body.parameter.fvarId = some (.scalar (.uint8 byte)))
    {joins outcome} (execution : Exec (Runtime.model primitives) joins state code outcome) :
    outcome = .returned (.tagged byte.toNat)
      ((state.write body.saved.fvarId (.tagged byte.toNat)).write body.result.fvarId (.tagged byte.toNat)) := by
  cases DeclValue.code.inj (actual.symm.trans body.value_eq)
  exact Source.Model.exec_byteTag_only sound input body.box_eq body.call_eq execution

/-- The concrete source and the framed target both execute on the same byte. The selected
row determines both bodies; the source join environment and target interface are arbitrary. -/
theorem Prepared.concreteRuns {recording root} (prepared : Prepared recording root)
    (checks : prepared.candidate.Checked) (body : SourceBody prepared.candidate.row.declaration)
    (partialApply : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop)
    (byte : UInt8) (state : Runtime.State) (input : state.read body.parameter.fvarId = some (.scalar (.uint8 byte)))
    (joins : JoinEnv) (runtime : Concrete.Runtime.Interface) (memory : Concrete.Memory.State) :
    ∃ code finalSource finalMemory, prepared.candidate.row.declaration.value = .code code ∧
      (∀ outcome, Exec (Runtime.model { Source.Model.prims with partialApply }) joins state code outcome ↔
        outcome = .returned (.tagged byte.toNat) finalSource) ∧
      finalSource.heap = state.heap ∧ finalSource.next = state.next ∧ memory.PreservesExistingBlocks finalMemory ∧
      ∀ continuation, ClightSemantics.Steps (Concrete.clightModel prepared.linked.program runtime)
        (Concrete.Laws.Clight1FunctionEntry prepared.linked.program runtime)
        (.calling (.internal prepared.candidate.row.lowered.function) [.int byte.toUInt32] continuation memory)
        (List.replicate 71 runtime.emptyTrace)
        (.returning (.long (Concrete.Runtime.taggedWord byte.toNat)) continuation.callContinuation finalMemory) := by
  obtain ⟨final, frame, steps⟩ := prepared.candidate.framedSteps prepared.linked checks byte runtime memory
  exact ⟨_, _, final, body.value_eq, fun outcome => Source.Model.exec_byteTag_iff partialApply input
    body.box_eq body.call_eq joins outcome, rfl, rfl, frame, steps⟩

/-- The recorded declaration discharges both obligations on the stated three-operation source
domain. In particular the target has no call-contract premise. -/
theorem Prepared.framedByteRuns {recording root} (prepared : Prepared recording root)
    (checks : prepared.candidate.Checked) (body : SourceBody prepared.candidate.row.declaration)
    {code} (actual : prepared.candidate.row.declaration.value = .code code) :
    FramedByteRuns prepared.linked.program prepared.candidate.row.lowered.function body.parameter code
      Source.Model.ByteTagSound UInt8.toNat where
  parameterType := body.type_eq
  small byte := Nat.lt_trans byte.toNat_lt_size (by decide)
  source primitives sound byte outcome execution :=
    ⟨_, body.exec_only sound actual (Source.Model.read_write_same ..) execution, rfl, rfl⟩
  target runtime byte memory continuation := by
    obtain ⟨final, frame, steps⟩ := prepared.candidate.framedSteps prepared.linked checks byte runtime memory
    exact ⟨final, _, frame, steps continuation⟩

end CertiLean.EndToEnd.ByteIndex
