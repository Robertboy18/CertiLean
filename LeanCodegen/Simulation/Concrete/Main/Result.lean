/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Main.Header
import LeanCodegen.Simulation.Concrete.State
import LeanCodegen.Simulation.Main.Tail

/-!
# Concrete generated-main results

The callback's result at generated `main`: the state relation with a reserved caller
frame, its preservation, the `IO.Result` representation and its assignment to
`res`, and the shapes of a source main result.
-/

/-!
## Source-state to concrete-memory constructor correspondence

This relation packages the invariants shared by every constructor operation:
the abstract source heap is well formed, mapped heap blocks avoid
caller-reserved target storage, and every live constructor has its exact
concrete tag and object-field reads.

Additional payload families extend this core in sibling modules. Keeping the
constructor component named makes allocation and setter preservation lemmas
usable without unfolding an eventual whole-runtime relation.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

/-- Concrete state invariant needed by all constructor operations. -/
structure ConstructorStateRelation
    (ids : ProjectionHeaderClight.Identifiers)
    (blocks : BlockMap)
    (reserved : Block → Prop)
    (source : LeanCodegen.Runtime.State)
    (memory : Memory.State) : Prop where
  sourceWellFormed :
    source.WellFormed RuntimeLimits.lean64
  avoidsReserved :
    blocks.Avoids reserved
  constructors :
    ConstructorHeapRelation ids blocks source.heap memory

/-- Any related source value is distinct from a reserved target pointer. -/
theorem ConstructorStateRelation.value_ne_reserved_pointer
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : BlockMap}
    {reserved : Block → Prop}
    {sourceState : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    (stateRelation :
      ConstructorStateRelation ids blocks reserved sourceState memory)
    {sourceValue : SourceValue}
    {targetValue : Value}
    (valueRelation : ValueRelation blocks sourceValue targetValue)
    {reservedBlock : Block}
    (isReserved : reserved reservedBlock)
    (offset : Offset) :
    targetValue ≠ .pointer reservedBlock offset :=
  valueRelation.ne_reserved_pointer
    stateRelation.avoidsReserved isReserved offset

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## `IO.Result` to generated-C representation

The source execution returns an abstract heap constructor. This module proves
that the constructor-state relation turns that source object into the exact
tag and payload reads used by generated `main`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.CompCert.V318.Concrete.Runtime

namespace Target

/--
The concrete CompCert-memory representation of one generated-main `IO.Result`,
`GeneratedMain.Representation.Result`.
-/
abbrev Result :=
  LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation.Result

end Target

/-- The view of a source `IO.Result`: success or failure with a source value as payload. -/
abbrev SourceView :=
  GeneratedMainRuntimeContract.IOResultView SourceValue

/-- The view of a concrete `IO.Result`: success or failure with a concrete value as payload. -/
abbrev TargetView :=
  GeneratedMainRuntimeContract.IOResultView Value

/-- Constructor tag of an abstract source `IO.Result`. -/
def SourceView.tag : SourceView → Nat
  | .ok _ => 0
  | .error _ => 1

/-- Sole object field of an abstract source `IO.Result`. -/
def SourceView.payload : SourceView → SourceValue
  | .ok value
  | .error value => value

/-- Abstract heap shape returned by a source `IO` computation. -/
structure SourceRepresentation
    (state : LeanCodegen.Runtime.State)
    (result : SourceValue)
    (view : SourceView) : Type where
  address : SourceAddress
  object : LeanCodegen.Runtime.HeapObject
  result_eq : result = .heap address
  lookup : state.heap address = some object
  payload :
    object.payload =
      .constructor [view.payload] [] []
  tag_eq :
    object.header.tag = view.tag

/-- Source and target views retain related payloads and the same constructor. -/
inductive ViewRelation
    (blocks : BlockMap) :
    SourceView → TargetView → Prop where
  | ok
      {sourcePayload : SourceValue}
      {targetPayload : Value}
      (payload :
        ValueRelation blocks sourcePayload targetPayload) :
      ViewRelation blocks
        (.ok sourcePayload) (.ok targetPayload)
  | error
      {sourceError : SourceValue}
      {targetError : Value}
      (payload :
        ValueRelation blocks sourceError targetError) :
      ViewRelation blocks
        (.error sourceError) (.error targetError)

/--
A data-level witness for the target representation induced by a source
`IO.Result`. Keeping the selected target view in `Type` lets later execution
certificates consume it without eliminating a logical existential.
-/
structure RepresentationCertificate
    (ids : ProjectionHeaderClight.Identifiers)
    (blocks : BlockMap)
    (sourceView : SourceView)
    (targetResult : Value)
    (memory : Memory.State) : Type where
  targetView : TargetView
  viewRelation :
    ViewRelation blocks sourceView targetView
  representation :
    Target.Result ids targetResult memory targetView

/-- Well-formed source results carry an object-valued payload. -/
theorem SourceRepresentation.payload_isObject
    {state : LeanCodegen.Runtime.State}
    {result : SourceValue}
    {view : SourceView}
    (wellFormed :
      state.WellFormed RuntimeLimits.lean64)
    (representation :
      SourceRepresentation state result view) :
    LeanCodegen.Runtime.Value.IsObject view.payload := by
  have valid :=
    wellFormed.validObjects representation.address
      representation.object representation.lookup
  unfold LeanCodegen.Runtime.HeapObject.Valid at valid
  rw [representation.payload] at valid
  rcases valid with
    ⟨_references, _tag, _other, _fieldBound, _scalarBound, objectValues⟩
  exact objectValues view.payload (by simp)

/--
The concrete constructor state relation produces the exact generated-main
result representation.
-/
noncomputable def ConstructorStateRelation.representsResult
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : BlockMap}
    {reserved : Block → Prop}
    {sourceState : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    (stateRelation :
      ConstructorStateRelation ids blocks reserved sourceState memory)
    {sourceResult : SourceValue}
    {targetResult : Value}
    {sourceView : SourceView}
    (sourceRepresentation :
      SourceRepresentation sourceState sourceResult sourceView)
    (resultRelation :
      ValueRelation blocks sourceResult targetResult) :
    RepresentationCertificate ids blocks sourceView targetResult memory := by
  have resultRelation' :
      ValueRelation blocks
        (.heap sourceRepresentation.address) targetResult := by
    simpa only [sourceRepresentation.result_eq] using resultRelation
  have targetResult_eq :
      targetResult =
        .pointer (blocks sourceRepresentation.address) Offset.zero :=
    ValueRelation.heap_iff.mp resultRelation'
  have constructor :=
    stateRelation.constructors
      sourceRepresentation.address sourceRepresentation.object
      [sourceView.payload] [] []
      sourceRepresentation.lookup sourceRepresentation.payload
  have payloadObject :=
    sourceRepresentation.payload_isObject
      stateRelation.sourceWellFormed
  have field :=
    constructor.objectFieldRead 0 sourceView.payload (by simp)
  let targetPayload := Classical.choose field
  have payloadRelation :
      ValueRelation blocks sourceView.payload targetPayload :=
    (Classical.choose_spec field).1
  have payloadRead :
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType ids)
        memory (blocks sourceRepresentation.address)
        (Layout.constructorObjectFieldOffset 0) .full targetPayload :=
    (Classical.choose_spec field).2
  cases sourceView with
  | ok sourcePayload =>
      refine ⟨.ok targetPayload, .ok payloadRelation, ?_⟩
      refine
        ⟨blocks sourceRepresentation.address, Offset.zero,
          targetResult_eq, constructor.validBlock, ?_, ?_, ?_⟩
      · change
          Memory.dereference ProjectionHeaderClight.signedIntType memory
            (blocks sourceRepresentation.address)
            (Offset.ofInt 4)
            (.bits .i32 .unsigned 24 8)
            (.int 0)
        simpa [
          SourceView.tag,
          sourceRepresentation.tag_eq,
          Layout.packedHeaderOffset] using constructor.tagRead
      · change
          Memory.dereference
            (ProjectionHeaderClight.objectPointerType ids)
            memory (blocks sourceRepresentation.address)
            (Offset.ofInt 8) .full targetPayload
        exact payloadRead
      · exact
          payloadRelation.canonicalFor_objectPointer payloadObject
            (ProjectionHeaderClight.objectType ids) Clight.noAttr
  | error sourceError =>
      refine ⟨.error targetPayload, .error payloadRelation, ?_⟩
      refine
        ⟨blocks sourceRepresentation.address, Offset.zero,
          targetResult_eq, constructor.validBlock, ?_, ?_, ?_⟩
      · change
          Memory.dereference ProjectionHeaderClight.signedIntType memory
            (blocks sourceRepresentation.address)
            (Offset.ofInt 4)
            (.bits .i32 .unsigned 24 8)
            (.int 1)
        simpa [
          SourceView.tag,
          sourceRepresentation.tag_eq,
          Layout.packedHeaderOffset] using constructor.tagRead
      · change
          Memory.dereference
            (ProjectionHeaderClight.objectPointerType ids)
            memory (blocks sourceRepresentation.address)
            (Offset.ofInt 8) .full targetPayload
        exact payloadRead
      · exact
          payloadRelation.canonicalFor_objectPointer payloadObject
            (ProjectionHeaderClight.objectType ids) Clight.noAttr

end LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult

/-!
## Preservation of source `IO.Result` through generated `res` assignment

Generated `main` stores the callback's object pointer in its local `res`
block before inspecting the constructor. The state relation
excludes that local block from the mapped Lean heap, so the concrete assignment
preserves the exact result tag and payload reads.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.CompCert.V318.Concrete.Runtime

/--
An exact generated-C assignment into reserved caller storage preserves the
result representation obtained from the IR-side constructor.
-/
noncomputable def ConstructorStateRelation.representsResult_after_assignment
    {blocks : BlockMap}
    {reserved : Block → Prop}
    {sourceState : LeanCodegen.Runtime.State}
    {memory assignedMemory : Memory.State}
    (stateRelation :
      ConstructorStateRelation Laws.GeneratedMain.Clight1Execution.ids.projection
        blocks reserved sourceState memory)
    {sourceResult : SourceValue}
    {targetResult : Value}
    {sourceView : SourceView}
    (sourceRepresentation :
      SourceRepresentation sourceState sourceResult sourceView)
    (resultRelation :
      ValueRelation blocks sourceResult targetResult)
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (assignedBlockReserved : reserved assignedBlock)
    (assignment :
      Memory.assign Laws.GeneratedMain.Clight1Execution.Layout.composites assignedType memory
        assignedBlock assignedOffset assignedBitfield assignedValue
        assignedMemory) :
    RepresentationCertificate Laws.GeneratedMain.Clight1Execution.ids.projection blocks
      sourceView targetResult assignedMemory := by
  let certificate :=
      LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult.ConstructorStateRelation.representsResult
        stateRelation sourceRepresentation resultRelation
  refine
    ⟨certificate.targetView, certificate.viewRelation,
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout.result_preserved_by_assignment
        certificate.representation ?_ assignment⟩
  intro offset
  exact
    stateRelation.value_ne_reserved_pointer
      resultRelation assignedBlockReserved offset

/--
Specialize the assignment theorem to the concrete model of a checked
generated-C program.
-/
noncomputable def ConstructorStateRelation.representsResult_after_model_assignment
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    {blocks : BlockMap}
    {reserved : Block → Prop}
    {sourceState : LeanCodegen.Runtime.State}
    {memory assignedMemory : Memory.State}
    (stateRelation :
      ConstructorStateRelation Laws.GeneratedMain.Clight1Execution.ids.projection
        blocks reserved sourceState memory)
    {sourceResult : SourceValue}
    {targetResult : Value}
    {sourceView : SourceView}
    (sourceRepresentation :
      SourceRepresentation sourceState sourceResult sourceView)
    (resultRelation :
      ValueRelation blocks sourceResult targetResult)
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (assignedBlockReserved : reserved assignedBlock)
    (assignment :
      (clightModel program runtime).assign assignedType memory
        assignedBlock assignedOffset assignedBitfield assignedValue
        assignedMemory) :
    RepresentationCertificate Laws.GeneratedMain.Clight1Execution.ids.projection blocks
      sourceView targetResult assignedMemory := by
  have concreteAssignment :
      Memory.assign Laws.GeneratedMain.Clight1Execution.Layout.composites assignedType memory
        assignedBlock assignedOffset assignedBitfield assignedValue
        assignedMemory := by
    change
      Memory.assign program.composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory
      at assignment
    simpa only [composites_eq] using assignment
  exact
    LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult.ConstructorStateRelation.representsResult_after_assignment
      stateRelation sourceRepresentation resultRelation
      assignedBlockReserved concreteAssignment

end LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult

/-!
## Source main-result shapes

Generated `main` has two statically selected successful return forms. A
source entry point without an exit code may return any represented success
payload because generated C discards it. A source entry point with an exit
code must return the tagged representation of one `UInt32`. Error results
share the same generated-C path in both configurations.

This certificate records that source-level distinction before the exact
`IO.Result` representation is transported into CompCert memory.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.MainResult

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult

/-- Source result shape selected by the generated entry point configuration. -/
inductive Shape (hasExitCode : Bool) : SourceView → Type where
  | noExit
      {payload : SourceValue}
      (noExitCode : hasExitCode = false) :
      Shape hasExitCode (.ok payload)
  | exitCode
      (hasExitCode_eq : hasExitCode = true)
      (value : UInt32) :
      Shape hasExitCode (.ok (.tagged value.toNat))
  | error
      {errorValue : SourceValue} :
      Shape hasExitCode (.error errorValue)

/--
The concrete value related to a tagged source `UInt32` is exactly the boxed
word consumed by generated `lean_unbox_uint32`.
-/
theorem ViewRelation.boxedUInt32
    {blocks : BlockMap}
    {targetPayload : Value}
    {memory : Memory.State}
    {value : UInt32}
    (relation :
      ViewRelation blocks
        (.ok (.tagged value.toNat)) (.ok targetPayload)) :
    BoxedUInt32 targetPayload memory value := by
  cases relation with
  | ok payloadRelation =>
      cases payloadRelation
      rfl

/--
`shape.Returns returned`: `returned` is a value generated `main` may return
for a source result of shape `shape`. With an exit code `value` it is the C
`int` of `value`; the shapes without an exit code (`return 0` after a
discarded payload, `return 1` after an error) do not constrain it.
-/
def Shape.Returns {hasExitCode : Bool} {view : SourceView} :
    Shape hasExitCode view → Value → Prop
  | .exitCode _ value, returned => returned = .int value
  | .noExit _, _ => True
  | .error, _ => True

end LeanCodegen.CompCert.V318.Concrete.Runtime.MainResult

/-!
## Preservation of the constructor relation

Runtime administration may allocate, update, and release runtime-owned
storage after a generated callback returns. This module records the exact
condition needed at that boundary: every block already used to represent the
source heap keeps its contents and remains valid.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- Preserve one represented constructor across unchanged existing blocks. -/
theorem ConstructorRelation.preserve
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : SourceAddress → Block}
    {tag : Nat}
    {objectFields : List SourceValue}
    {earlier later : Memory.State}
    {block : Block}
    (relation :
      ConstructorRelation ids blocks tag objectFields earlier block)
    (preservation : earlier.PreservesExistingBlocks later) :
    ConstructorRelation ids blocks tag objectFields later block := by
  refine {
    validBlock := preservation.validBlock relation.validBlock
    tagFits := relation.tagFits
    tagRead := ?_
    objectFieldRead := ?_
  }
  · have earlierRead := relation.tagRead
    unfold Memory.dereference at earlierRead ⊢
    rw [← preservation.dereferenceLocation relation.validBlock
      ProjectionHeaderClight.signedIntType
      Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8)]
    exact earlierRead
  · intro index sourceValue field
    rcases relation.objectFieldRead index sourceValue field with
      ⟨targetValue, valueRelation, read⟩
    refine ⟨targetValue, valueRelation, ?_⟩
    unfold Memory.dereference at read ⊢
    rw [← preservation.dereferenceLocation relation.validBlock
      (ProjectionHeaderClight.objectPointerType ids)
      (Layout.constructorObjectFieldOffset index) .full]
    exact read

/-- Preserve every constructor in a represented source heap. -/
theorem ConstructorHeapRelation.preserve
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : SourceAddress → Block}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {earlier later : Memory.State}
    (relation :
      ConstructorHeapRelation ids blocks sourceHeap earlier)
    (preservation : earlier.PreservesExistingBlocks later) :
    ConstructorHeapRelation ids blocks sourceHeap later := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  exact
    (relation address object objectFields usizeFields scalarBytes
      lookup payload).preserve preservation

/-- Preserve the constructor component of the state relation. -/
theorem ConstructorStateRelation.preserve
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : BlockMap}
    {reserved : Block → Prop}
    {sourceState : LeanCodegen.Runtime.State}
    {earlier later : Memory.State}
    (relation :
      ConstructorStateRelation ids blocks reserved sourceState earlier)
    (preservation : earlier.PreservesExistingBlocks later) :
    ConstructorStateRelation ids blocks reserved sourceState later where
  sourceWellFormed := relation.sourceWellFormed
  avoidsReserved := relation.avoidsReserved
  constructors := relation.constructors.preserve preservation

/--
The runtime-wrapper condition used after `lean_run_main` invokes its callback.

It does not require the two memories to be equal. It requires only that the
callback's pre-existing represented blocks remain readable in the external
call's final memory.
-/
def PostCallbackPreservesExistingBlocks
    (postCallback :
      RunMainCallbackExecution.PostCallbackMemoryRelation
        (clightModel program runtime)) :
    Prop :=
  ∀ {callbackMemory finalMemory},
    postCallback callbackMemory finalMemory →
      callbackMemory.PreservesExistingBlocks finalMemory

/-- Transport a state relation through the runtime wrapper. -/
theorem ConstructorStateRelation.afterPostCallback
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {postCallback :
      RunMainCallbackExecution.PostCallbackMemoryRelation
        (clightModel program runtime)}
    (preserves :
      PostCallbackPreservesExistingBlocks
        (program := program) (runtime := runtime) postCallback)
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : BlockMap}
    {reserved : Block → Prop}
    {sourceState : LeanCodegen.Runtime.State}
    {callbackMemory finalMemory : Memory.State}
    (relation :
      ConstructorStateRelation ids blocks reserved sourceState
        callbackMemory)
    (post : postCallback callbackMemory finalMemory) :
    ConstructorStateRelation ids blocks reserved sourceState finalMemory :=
  relation.preserve (preserves post)

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## State relation with a reserved caller frame

Generated callbacks may update Lean-managed heap storage while executing.
Their surrounding generated caller owns a separate set of automatic blocks.
This module packages the two invariants needed at that boundary:

* represented source-heap blocks avoid every caller-local block; and
* every caller-local block remains allocated, writable, and freeable.

Keeping the caller frame inside the state relation lets the
exhaustive IR execution induction carry it to the callback return.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
Concrete source-state correspondence together with the reserved caller frame.
-/
structure CallerFrameStateRelation
    (ids : ProjectionHeaderClight.Identifiers)
    (blocks : BlockMap)
    (composites : CompositeEnvironment)
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (source : LeanCodegen.Runtime.State)
    (memory : Memory.State) : Prop where
  constructors :
    ConstructorStateRelation ids blocks (LocalBlock locals) source memory
  callerLocals :
    Memory.LocalAllocationInvariant composites locals memory

/-- A local lookup witnesses that its block belongs to the reserved frame. -/
theorem CallerFrameStateRelation.localBlock
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : BlockMap}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {source : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    (_relation :
      CallerFrameStateRelation ids blocks composites locals source memory)
    {identifier : Clight.Ident}
    {block : Block}
    {type : Clight.CType}
    (lookup : locals identifier = some (block, type)) :
    LocalBlock locals block :=
  ⟨identifier, type, lookup⟩

/-- Transport both state components across unchanged existing blocks. -/
theorem CallerFrameStateRelation.preserve
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : BlockMap}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {source : LeanCodegen.Runtime.State}
    {earlier later : Memory.State}
    (relation :
      CallerFrameStateRelation ids blocks composites locals source earlier)
    (preservation : earlier.PreservesExistingBlocks later) :
    CallerFrameStateRelation ids blocks composites locals source later where
  constructors := relation.constructors.preserve preservation
  callerLocals :=
    relation.callerLocals.ofPreservesExistingBlocks preservation

/-- Transport the framed relation through the `lean_run_main` wrapper. -/
theorem CallerFrameStateRelation.afterPostCallback
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {postCallback :
      RunMainCallbackExecution.PostCallbackMemoryRelation
        (clightModel program runtime)}
    (preserves :
      PostCallbackPreservesExistingBlocks
        (program := program) (runtime := runtime) postCallback)
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : BlockMap}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {sourceState : LeanCodegen.Runtime.State}
    {callbackMemory finalMemory : Memory.State}
    (relation :
      CallerFrameStateRelation ids blocks program.composites locals
        sourceState callbackMemory)
    (post : postCallback callbackMemory finalMemory) :
    CallerFrameStateRelation ids blocks program.composites locals
      sourceState finalMemory :=
  relation.preserve (preserves post)

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Callback result at generated `main`

This module connects the returned value and state of a verified
callback to the exact `IO.Result` representation available after generated
`main` executes

`res = lean_run_main(&run_main, argc, argv)`.

The callback memory is transported through the explicit runtime-wrapper
relation, and the exact generated local assignment is then handled by the
concrete CompCert memory model.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RunMainCallbackExecution
open LeanCodegen.CompCert.V318.Concrete.Runtime

/--
The IR-side callback result induces the exact representation consumed by the
successful generated-main tail.
-/
noncomputable def GeneratedMainSuccessExecution.CallbackAgreement.representsResult
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data}
    {successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialMemory : Memory.State}
    {success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq (clightModel program runtime)
        functionEntry adapter.occurrence.loweredFunction.function
        continuation locals initialTemps initialMemory}
    {argcValue argvValue :
      (clightModel program runtime).Value}
    {callbackInitialMemory : Memory.State}
    {callback :
      CallbackExecution adapter functionEntry argcValue argvValue
        callbackInitialMemory}
    {postCallback :
      PostCallbackMemoryRelation (clightModel program runtime)}
    (externalExecution :
      ExternalExecution postCallback callback)
    {assignedMemory : Memory.State}
    (agreement :
      GeneratedMainSuccessExecution.CallbackAgreement success
        callback.resultValue externalExecution.finalMemory assignedMemory)
    (preserves :
      PostCallbackPreservesExistingBlocks
        (program := program) (runtime := runtime) postCallback)
    (blocks : BlockMap)
    (resultBlock : Block)
    (reserved : Block → Prop)
    {sourceState : LeanCodegen.Runtime.State}
    (stateRelation :
      ConstructorStateRelation Laws.GeneratedMain.Clight1Execution.ids.projection blocks
        reserved sourceState callback.callbackMemory)
    (resultReserved : reserved resultBlock)
    {sourceResult : SourceValue}
    {sourceView : SourceView}
    (sourceRepresentation :
      SourceRepresentation sourceState sourceResult sourceView)
    (resultRelation :
      ValueRelation blocks sourceResult callback.resultValue)
    (assignResult :
      (clightModel program runtime).assign
        (GeneratedMain.objectPointerType LP64ClightContext.context)
        externalExecution.finalMemory resultBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield callback.resultValue
        assignedMemory) :
    RepresentationCertificate Laws.GeneratedMain.Clight1Execution.ids.projection blocks
      sourceView success.runMain.convertedValue success.finalMemory := by
  have externalStateRelation :
      ConstructorStateRelation Laws.GeneratedMain.Clight1Execution.ids.projection blocks
        reserved sourceState externalExecution.finalMemory :=
    stateRelation.afterPostCallback preserves
      externalExecution.postCallbackMemory
  let certificate :=
      LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult.ConstructorStateRelation.representsResult_after_model_assignment
        (program := program) (runtime := runtime) composites_eq
        externalStateRelation sourceRepresentation resultRelation
        resultReserved assignResult
  refine ⟨certificate.targetView, certificate.viewRelation, ?_⟩
  rw [agreement.convertedValue_eq, agreement.finalMemory_eq]
  exact certificate.representation

end LeanCodegen.CompCert.V318.Concrete.Runtime.IOResult
