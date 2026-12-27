/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Keeps
public import CertiLean.Simulation.Concrete.Let.BoxCall

/-!
# The ties of the counted route at a box of any scalar type

A `let x := box y` calls the helper of the type of `y`. `UInt8`, `UInt16` and `UInt32` become a
tagged pointer and the heap stays as it is. `UInt64`, `USize`, `Float` and `Float32` become a new
constructor object with tag `0`, no object field and the number in its scalar area.

* `ConstructorScalarRelation.ofBoxedScalar`: right after the helper of an allocating type, the
  block of the new object holds the `size_t` field or the scalar bytes of the source object.
* `KeepsRouteStep.boxedScalar`: every tie with the step law of the route survives that allocation.
  It needs no law beside those of the route: the helper allocates a constructor object with a zero
  scalar area and then stores the number, which are an allocation of a constructor and a
  replacement with a store.
* `ScalarBoxingOutcome.HelperExecution.result`: the helper returns a tagged word, or it allocates
  the box of its argument.
* `KeepsRouteStep.boxCall`: every tie with the step law of the route survives the call of the
  helper of any of the seven types. `Route/Nodes.lean` has the step of the node.

All results hold for every program and every runtime with the layer of the box helpers.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- **The scalar area of a new boxed scalar.** After the helper of an allocating box, the new block
holds the `size_t` field or the scalar bytes of the source object of the box. -/
theorem ConstructorScalarRelation.ofBoxedScalar {memory finalMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (transition : BoxedScalarAllocationMemory memory finalMemory scalar)
    {objectFields : List SourceValue} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (payload :
      (CertiLean.Runtime.HeapObject.initialBoxedScalar .little scalar.sourceScalar).payload =
        .constructor objectFields usizeFields scalarBytes) :
    ConstructorScalarRelation objectFields usizeFields scalarBytes finalMemory
      memory.nextBlock := by
  have read := transition.payloadRead
  obtain ⟨headerMemory, -, stored⟩ := transition
  rw [scalar.initialObject_eq] at payload
  cases scalar <;> injection payload with fields words bytes <;> subst fields words bytes
  case usize value =>
    refine ⟨fun index word found => ?_, fun _ _ found => by simp at found⟩
    obtain ⟨rfl, rfl⟩ : index = 0 ∧ value = word := by
      cases index <;> simp_all
    exact read
  all_goals
    refine ⟨fun _ _ found => by simp at found, fun index byte found => ?_⟩
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
    refine Memory.State.load_int8Unsigned_store stored ?_ index inside
    simp [AllocatingBoxedScalar.memoryChunk, AllocatingBoxedScalar.targetValue, Memory.encode,
      CertiLean.Runtime.Scalar.storedBytesLE?, Memory.bytesOfNat_uint32, Memory.bytesOfNat_uint64]

/-- **Every tie of the route survives the allocation of a boxed scalar.** The helper of an
allocating box goes from `state` and `memory` to `state` with the new object at its frontier and to
`laterMemory` (`transition`), and `laterAllocation` maps the new address to the new block
(`mapped`). The laws of the route give it in two steps, the allocation of a constructor object with
a zero scalar area and its replacement with the store of the number; at `scalars = true` the new
object has its bytes (`ConstructorScalarRelation.ofBoxedScalar`). -/
theorem KeepsRouteStep.boxedScalar {scalars : Bool}
    {projectionIds : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state later : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {scalar : AllocatingBoxedScalar}
    (relation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation state memory)
    (transition : BoxedScalarAllocationMemory memory laterMemory scalar)
    (extension : allocation.Extends laterAllocation)
    (mapped : laterAllocation.embedding state.next = memory.nextBlock)
    (later_eq :
      later =
        (state.allocate
          (CertiLean.Runtime.HeapObject.initialBoxedScalar .little scalar.sourceScalar)).1)
    (laterRelation :
      AllocationStateRelation projectionIds reserved laterAllocation later laterMemory)
    (holds : good allocation state memory) : good laterAllocation later laterMemory := by
  subst later_eq
  have preservation := transition.preservesExistingBlocks
  have agrees : ∀ address found, state.heap address = some found →
      memory.AgreesAt laterMemory (allocation.embedding address) :=
    fun _ _ lookup => preservation.agrees _ (relation.runtime.heapBlockValid lookup)
  refine keeps
    (fun _ => ScalarHeapReady.keepsAllocation relation.runtime rfl extension
      preservation.frontierMonotone agrees fun _ _ _ payload =>
        mapped ▸ ConstructorScalarRelation.ofBoxedScalar transition payload)
    (fun other laws held => ?_) holds
  have fresh : allocation.extend.embedding state.next = memory.nextBlock := by
    rw [relation.runtime.sourceNext_eq, BlockAllocation.extend_new,
      ← relation.runtime.targetNext_eq]
  have boxed := (relation.allocateBoxedScalar scalar transition).1.runtime
  obtain ⟨headerMemory, header, stored⟩ := id transition
  let info : CtorInfo :=
    { name := .anonymous, cidx := 0, size := 0, usize := scalar.usizeFields,
      ssize := scalar.scalarBytes }
  have allocated := ((PendingConstructorRelationCore.ofAllocation (info := info)
    (sourceArguments := []) relation
    (by cases scalar <;> simp [info, CtorReady, AllocatingBoxedScalar.usizeFields,
      AllocatingBoxedScalar.scalarBytes, RuntimeLimits.lean64]) rfl
    (by simp [CertiLean.Runtime.allObjectValues]) (by simp) header).stateRelation_and_valueRelation
      rfl).1.runtime
  have constructed : other allocation.extend (state.allocateConstructor info []).1 headerMemory :=
    laws.keeps.heap
      (laws.keeps.allocateConstructor (fvarId := ⟨.anonymous⟩) (value := .tagged 0) (info := info)
        (fields := []) held relation.runtime allocation.extend_extends
        fun _ _ lookup => header.preservesExistingBlocks.preservesReservedBlocks
          fun _ same => same ▸ relation.runtime.heapBlockValid lookup)
      rfl
  have replaced := laws.replaceStore allocated
    (CertiLean.Runtime.State.allocateConstructor_lookup state info [])
    (replacement :=
      CertiLean.Runtime.HeapObject.initialBoxedScalar .little scalar.sourceScalar)
    (by rw [scalar.initialObject_eq]; rfl) (by rw [scalar.initialObject_eq]; cases scalar <;>
      exact ⟨_, _, _, rfl⟩) (by decide) (fresh ▸ stored) constructed
  refine laws.jump boxed rfl ?_ (Nat.le_refl _) (fun _ _ _ => .refl _ _)
    (laws.keeps.heap replaced ?_)
  · refine ⟨?_, ?_, fun {address} below => ?_, fun {address} lower upper => ?_⟩
    · rw [← boxed.sourceNext_eq, laterRelation.sourceNext_eq]
      exact Nat.le_refl _
    · rw [← boxed.targetNext_eq, laterRelation.targetNext_eq]
      exact Nat.le_refl _
    · by_cases new : address = allocation.sourceNext
      · subst new
        rw [← relation.runtime.sourceNext_eq]
        exact mapped.trans fresh.symm
      · have old : address < allocation.sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ below) new
        exact (extension.toBlock_eq old).trans (allocation.embedding.extend_old old).symm
    · rw [← boxed.sourceNext_eq] at lower
      rw [← laterRelation.sourceNext_eq] at upper
      exact absurd upper (Nat.not_lt.mpr lower)
  · funext address
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.State.allocateConstructor,
      CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert]
    split <;> rfl

/-- **What the helper of a box does.** At the helper of the type of the scalar `scalar` and its
argument, either the result is a tagged word, or the type is an allocating one: the memory step is
the allocation of the boxed `scalar`, and the result points to the new block. -/
theorem ScalarBoxingOutcome.HelperExecution.result {base : Runtime.Interface}
    {program : CheckedProgram} {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader type}
    {argument result : Value} {memory laterMemory : Memory.State}
    (helper :
      ScalarBoxingOutcome.HelperExecution base program type header argument memory result
        laterMemory)
    {scalar : CertiLean.Runtime.Scalar} (typed : scalar.impureType = type.expr)
    (value : argument = ScalarBoxingArgumentExecution.argumentValue scalar) :
    (∃ number, result = .long (taggedWord number)) ∨
      ∃ boxed : AllocatingBoxedScalar, boxed.sourceScalar = scalar ∧
        BoxedScalarAllocationMemory memory laterMemory boxed ∧
        result = .pointer memory.nextBlock Offset.zero := by
  cases helper with
  | uint8 | uint16 | uint32 => exact .inl ⟨_, rfl⟩
  | allocating boxed _ transition =>
      refine .inr ⟨boxed, ?_, transition, rfl⟩
      cases boxed <;> cases scalar <;>
        simp_all [ScalarBoxingArgumentExecution.argumentValue, AllocatingBoxedScalar.targetValue,
          AllocatingBoxedScalar.sourceScalar, AllocatingBoxedScalar.boxingType,
          CertiLean.Runtime.Scalar.impureType, Correspondence.ScalarBoxingType.expr,
          Correspondence.ScalarBoxingType.supported, Correspondence.SupportedType.expr,
          ImpureType.uint8, ImpureType.uint16, ImpureType.uint32, ImpureType.uint64,
          ImpureType.usize, ImpureType.float, ImpureType.float32]

/-- **Every tie of the route survives the call of the helper of a box**, of any of the seven boxed
types: a tagged box keeps the source state and the older blocks, and an allocating box is
`KeepsRouteStep.boxedScalar`. -/
theorem KeepsRouteStep.boxCall {scalars : Bool}
    {projectionIds : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    {base : Runtime.Interface} {program : CheckedProgram} {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program (ScalarBoxingRuntimeLayer.extend base))}
    {allocation : BlockAllocation} {sourceState evaluatedState : CertiLean.Runtime.State}
    {memory : Memory.State} {valueId : FVarId} {sourceValue sourceResult : CertiLean.Runtime.Value}
    {type : Correspondence.ScalarBoxingType}
    {header :
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader type}
    {read :
      AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend base) directContext
        loweringState targetLocals targetTemps allocation memory valueId sourceValue}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState memory)
    (evaluation :
      CertiLean.Runtime.BoxEvaluation .little type.expr sourceValue sourceState evaluatedState
        sourceResult)
    (outcome :
      ScalarBoxingOutcome.Outcome base program projectionIds directContext loweringState
        targetLocals targetTemps allocation sourceState evaluatedState memory valueId sourceValue
        sourceResult type header read)
    (holds : good allocation sourceState memory) :
    good outcome.laterAllocation evaluatedState outcome.finalMemory := by
  have steps :
      evaluatedState = sourceState ∨
        ∃ scalar, sourceValue = .scalar scalar ∧ sourceResult = .heap sourceState.next ∧
          evaluatedState =
            (sourceState.allocate
              (CertiLean.Runtime.HeapObject.initialBoxedScalar .little scalar)).1 := by
    generalize type.expr = boxed at evaluation
    cases evaluation with
    | uint8 | uint16 | uint32 => exact .inl rfl
    | uint64 | usize | float | float32 => exact .inr ⟨_, rfl, rfl, rfl⟩
  rcases steps with same | ⟨scalar, rfl, rfl, rfl⟩
  · subst same
    exact keeps.preserveTarget relation.runtime outcome.allocationExtension outcome.preservation
      holds
  · have pointer := (EmbeddedValueRelation.heap_iff.mp outcome.valueRelated).2
    rcases outcome.helperExecution.result outcome.arguments.scalarType_eq
      outcome.arguments.value_eq with ⟨_, word⟩ | ⟨boxed, source, transition, result⟩
    · cases word.symm.trans pointer
    · injection result.symm.trans pointer with block
      injection outcome.arguments.sourceValue_eq with same
      exact keeps.boxedScalar relation transition outcome.allocationExtension block.symm
        (congrArg
          (fun scalar =>
            (sourceState.allocate
              (CertiLean.Runtime.HeapObject.initialBoxedScalar .little scalar)).1)
          (same.trans source.symm))
        outcome.finalRelation.runtime holds

end CertiLean.CompCert.V318.Concrete.Runtime
