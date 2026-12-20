/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.RefCount.LastReference
import CertiLean.Runtime.RefCount.RunCalls
import CertiLean.Simulation.Concrete.Data.ReleaseCascade
import CertiLean.Simulation.Concrete.Heap.CallLet
import CertiLean.Simulation.Concrete.Heap.CountedOnceRead
import CertiLean.Simulation.Concrete.Heap.CountedRelease
import CertiLean.Simulation.Concrete.Heap.CountedSet
import CertiLean.Simulation.Concrete.Heap.CountedSteps
import CertiLean.Simulation.Concrete.Heap.DecrementCall
import CertiLean.Simulation.Concrete.Heap.DecrementKnown
import CertiLean.Simulation.Concrete.Heap.Run

/-!
# The counted final release of a constructor whose fields may reach count zero

`countedDecReleaseRecursive` (`Heap/CountedRelease.lean`) is the final `lean_dec_ref(x)` on a
constructor whose object fields the source release keeps alive. This module states the final
one on a heap whose counts cover every reference (`Runtime.ReleaseReady`), where a field may
reach count zero and is freed by the cascade of `lean_del_core`:

* `DecRef.exists_decRefCascadeExecution_of_certificate`: the call `lean_dec_ref(o)` of
  `DecRef.exists_decRefCascadeExecution` on a program of a complete-program certificate with a
  release certificate, which supply its program premises.
  `DecRef.exists_decRefColdExecution_of_certificate` adds a stuck object, whose count word lies in
  the drop band, so that the cold call keeps the memory and the release keeps the state.
* `LocatedEntryRelation.countedDecCascadeRecursive`: a nonpersistent single decrement
  `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, where at every state with the fact
  `fact` the value of `x` is an object of single-threaded count 1 whose worklist is
  `ReleaseReady`, extends a counted simulation of its continuation. The source release erases
  every object whose count reaches zero; the target runs `lean_dec_ref`, whose
  `lean_dec_ref_cold` runs the deletion loop (`DecRef.exists_decRefCascadeExecution`). The
  release writes only counts of heap objects and frees their blocks, so it keeps every reserved
  block of the caller. `LocatedEntryRelation.countedDecCascadeRecursiveWith` is the same step under
  one further entry premise kept by count writes, releases and target-only activity that preserves
  every existing block; `countedDecCascadeRecursive` is its instance at `True`.
* `CountedLocatedRecursiveWith.of_casesWith`: a counted simulation at a fact that splits, in each
  state, into two facts with a counted simulation each, under any further entry premises `rest`;
  `CountedLocatedRecursiveWith.of_cases` is its case at no further premise.
* `LocatedEntryRelation.countedDecLocalsRecursive`: the same decrement where every state with
  `fact` has the owned locals `x :: owned` `LocalsReady` on a heap below its frontier and binds
  `x`, if to a heap object, to a single-threaded or stuck one. The count decides the branch at
  run time: above 1 the store of `rc - 1` (`countedDecSharedRecursive`), at 1 or stuck the cold
  path (`countedDecCascadeRecursiveWith`). The continuation receives `owned` `LocalsReady` on a heap
  below its frontier (`LocalsReady.release`). Uncounted (persistent) and thread-shared objects
  are excluded by premise. `LocatedEntryRelation.countedDecLocalsRecursiveWith` is the same step
  under one further entry premise kept by count writes, releases and target-only activity
  (with `countedDecRecursiveWith` for the store and `CountedLocatedRecursiveWith.of_casesWith` for
  the split); `countedDecLocalsRecursive` is its instance at `True`.

The runs on owned locals that use these steps are in `Heap/CountedCascade.lean`.
`lean_dec_ref_cold` is an external function: its behavior here is the contract
`RefCountRuntimeLayer.ColdRelease` of the reference-count runtime layer, a model of the loop of
Lean 4.35 `object.cpp`; the C++ implementation itself is not verified.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.Simulation

namespace DecRef

/--
`exists_decRefCascadeExecution` on a program whose input is the program of a complete-program
certificate `certified` (`checkedProgramInput`) whose runtime header has the release
certificate `release`: the certificates supply the definitions of `lean_get_rc` and
`lean_dec_ref_cold`, the type of the object parameter and the distinctness of the call
identifiers, so the remaining premises are the runtime layer, the `lean_object` composite, the
distinct global names and the source premises. It holds for every such program.
-/
theorem exists_decRefCascadeExecution_of_certificate
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : CtorReleaseHeaderClight.Identifiers}
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {closures : Bool}
    (relation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (ready : CertiLean.Runtime.ReleaseReady source [.heap address] closures)
    (synchronous : CertiLean.Runtime.SynchronousRelease [.heap address] source [] later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) :
    ∃ cascadeMemory finalMemory,
      GeneratedFunctionStateRelation projectionIds composites locals allocation later
          cascadeMemory ∧
        CountsReady headroom allocation later cascadeMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory → premise allocation later cascadeMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt cascadeMemory block) ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          memory.PreservesReservedBlocks reserved cascadeMemory) ∧
        (∀ fvarId, later.read fvarId = source.read fvarId) ∧
        Nonempty
          (Σ entryMemory, Σ countMemory, Σ innerCountMemory, Σ callMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime) ids
              (ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
                (ToClight.externalSignature [ids.projection.objectPointerType]
                  .void Clight.defaultCallingConvention))
              (.pointer (allocation.embedding address) Offset.zero) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool false) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool true) .undefined memory entryMemory countMemory
              innerCountMemory callMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory :=
  exists_decRefCascadeExecution program runtime includes (objectPointerType_eq release)
    objectLayout namesNodup
    (by rw [checkedProgramInput]; exact certified.headerDefinition_mem release.getRcMember)
    (by rw [checkedProgramInput]; exact certified.headerDefinition_mem release.decRefColdMember)
    (freshIdentifier_ne_identifier release.secondCallTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq)
    (freshIdentifier_ne_identifier release.callTemporaryIdentifier_eq
      release.objectParameterIdentifier_eq)
    (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.getRcIdentifier_eq release.objectParameterIdentifier_eq)
    (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
      release.decRefColdIdentifier_eq release.objectParameterIdentifier_eq)
    relation counts lookup single ready synchronous closureHeap

/--
The call `lean_dec_ref(o)` on its cold path, on a program of a complete-program certificate with a
release certificate: at an object whose count is stuck, or single-threaded 1 with a `ReleaseReady`
worklist `[.heap address]` (`cold`), every source release of that worklist has a cold execution
whose count word is the one `CountsReady` relates to the object, with the conclusions of
`exists_decRefCascadeExecution_of_certificate`. A stuck word lies in the drop band
(`RcModel.isDropStopped_frozen`), so `lean_dec_ref_cold` keeps the memory
(`ColdRelease.retained`) and the release keeps the state; at count 1 it is
`exists_decRefCascadeExecution_of_certificate`. It holds for every such program.
-/
theorem exists_decRefColdExecution_of_certificate
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : CtorReleaseHeaderClight.Identifiers}
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {closures : Bool}
    (relation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (cold :
      object.header.references = .stuck ∨
        object.header.references = .singleThreaded 1 ∧
          CertiLean.Runtime.ReleaseReady source [.heap address] closures)
    (synchronous : CertiLean.Runtime.SynchronousRelease [.heap address] source [] later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) :
    ∃ (rc : Int32) (cascadeMemory finalMemory : Memory.State),
      GeneratedFunctionStateRelation projectionIds composites locals allocation later
          cascadeMemory ∧
        CountsReady headroom allocation later cascadeMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory → premise allocation later cascadeMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt cascadeMemory block) ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          memory.PreservesReservedBlocks reserved cascadeMemory) ∧
        (∀ fvarId, later.read fvarId = source.read fvarId) ∧
        Nonempty
          (Σ entryMemory, Σ countMemory, Σ innerCountMemory, Σ callMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime) ids
              (ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
                (ToClight.externalSignature [ids.projection.objectPointerType]
                  .void Clight.defaultCallingConvention))
              (.pointer (allocation.embedding address) Offset.zero) (.int rc.toUInt32)
              (Scalar.valueOfBool false) (.int rc.toUInt32)
              (Scalar.valueOfBool true) .undefined memory entryMemory countMemory
              innerCountMemory callMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory := by
  rcases cold with stuck | ⟨single, ready⟩
  · obtain rfl := synchronous.eq_of_decrementNonfinal_self lookup (by rw [stuck]; rfl)
      (by rw [stuck]; nofun)
    obtain ⟨rc, count, encodes⟩ := (counts address object lookup).1
    rw [stuck] at encodes
    obtain ⟨notAbove, notOne, nonzero, frozen⟩ :=
      CertiLean.Runtime.RcModel.isDropStopped_frozen encodes
    have retained : CertiLean.Runtime.RcModel.decRefCold rc = some rc := by
      simp only [CertiLean.Runtime.RcModel.decRefCold_eq, bne_iff_ne.mpr notOne, frozen,
        ↓reduceIte]
    have valid := relation.runtime.heapBlockValid lookup
    obtain ⟨finalMemory, execution, preservation⟩ :=
      exists_decRefColdExecution_of_coldRelease program runtime includes
        (objectPointerType_eq release) objectLayout namesNodup
        (by rw [checkedProgramInput]; exact certified.headerDefinition_mem release.getRcMember)
        (by
          rw [checkedProgramInput]
          exact certified.headerDefinition_mem release.decRefColdMember)
        (freshIdentifier_ne_identifier release.secondCallTemporaryIdentifier_eq
          release.objectParameterIdentifier_eq)
        (freshIdentifier_ne_identifier release.callTemporaryIdentifier_eq
          release.objectParameterIdentifier_eq)
        (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
          release.getRcIdentifier_eq release.objectParameterIdentifier_eq)
        (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
          release.decRefColdIdentifier_eq release.objectParameterIdentifier_eq)
        valid count notAbove nonzero rfl fun inner preserved =>
          ⟨inner, .retained (count.of_preservesExistingBlocks valid preserved) retained,
            preserved, rfl, fun _ _ => .refl _ _⟩
    exact ⟨rc, memory, finalMemory, relation, counts, fun _ _ _ holds => holds,
      fun _ _ => .refl _ _, fun reserved _ => .refl reserved memory, fun _ => rfl, execution,
      preservation⟩
  · exact ⟨1, exists_decRefCascadeExecution_of_certificate checkedProgramInput release includes
      objectLayout namesNodup relation counts lookup single ready synchronous closureHeap⟩

end DecRef

section OfCasesWith

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact first second : Runtime.State → Prop}

include program runtime primitives projectionIds directContext lowered functionContinuation
    executionContinuation targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult
    resultRelation headroom fact first second

/-- A simulation under `CountsReady headroom`, `fact` and the further entry premises `rest` from
simulations under `first` and `second` in place of `fact`, when every state with `fact` has one of
them: the fact is only an entry premise. -/
theorem CountedLocatedRecursiveWith.of_casesWith
    {rest : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (cases : ∀ source, fact source → first source ∨ second source)
    (firstRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        code clightTail root
        (entryPremises :=
          CountsReady headroom :: (fun _ sourceState _ => first sourceState) :: rest))
    (secondRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        code clightTail root
        (entryPremises :=
          CountsReady headroom :: (fun _ sourceState _ => second sourceState) :: rest)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      (entryPremises :=
        CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: rest) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  rcases cases sourceState holds with holdsFirst | holdsSecond
  · exact firstRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
      holdsFirst
  · exact secondRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
      holdsSecond

/-- A counted simulation at the fact `fact` from counted simulations at two facts `first` and
`second` such that every state with `fact` has one of them: the fact is only an entry premise.
-/
theorem CountedLocatedRecursiveWith.of_cases
    {code : Code .impure} {root : Option LexicalRoot}
    (cases : ∀ source, fact source → first source ∨ second source)
    (firstRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom first code root)
    (secondRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom second code root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact code root :=
  of_casesWith (rest := []) (clightTail := []) cases firstRecursive secondRecursive

end OfCasesWith

namespace LocatedEntryRelation

section

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)

include decrementRefinement checkedProgramInput release objectLayout namesNodup functionNames

/--
`countedDecCascadeRecursive` with one further entry premise `extra`, at every result relation: the
decrement `dec x 1 false false none` on its cold path, emitted as `lean_dec_ref(x)`, on an object
of count 1 whose worklist is `ReleaseReady` or of stuck count (`ready`), extends a simulation of its
continuation `next` under the entry premises `CountsReady headroom`, `nextFact` and `extra` to one
of the `dec` under `CountsReady headroom`, `fact` and `extra`, when `extra` is kept by count writes
(`KeepsDecrement`), by the erasure of a heap object with the free of its block (`KeepsRelease`)
and by target-only activity that preserves every existing block (`KeepsPreserveTarget`): the
cascade of `lean_del_core` (`DecRef.exists_decRefColdExecution_of_certificate`, which keeps a
stuck object) carries every premise of the first two kinds and the rest of the call preserves
every existing block. The other premises are those of `countedDecCascadeRecursive`.
-/
theorem countedDecCascadeRecursiveWith
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (ready :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object,
            source.heap address = some object ∧
              (object.header.references = .stuck ∨
                object.header.references = .singleThreaded 1 ∧
                  CertiLean.Runtime.ReleaseReady source [.heap address]))
    (includes : RefCountRuntimeLayer.Includes runtime)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          CertiLean.Runtime.SynchronousRelease [.heap address] source [] later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives ids.projection directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.projection directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 false false none next) [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨address, rfl, synchronous⟩ :
      ∃ address, value = .heap address ∧
        CertiLean.Runtime.SynchronousRelease [.heap address] sourceState [] laterState := by
    cases decrementRefinement.decrement decrementStep with
    | genericHeap _ synchronous => exact ⟨_, rfl, synchronous⟩
  obtain ⟨object, lookup, cold⟩ := ready holds valueRead
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    decrementRefinement.decrement_preserves_read decrementStep
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope valueRead
  obtain
      ⟨decrementStatement, childStatements, decrementEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentDecrement
  have objectType : read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object valueRead (by intro _ equality; cases equality)
      read.argumentEmission
  obtain ⟨statement_eq, functionLowering⟩ :=
    DecRef.decrementCall_lowering release read.argumentEmission decrementEmission
      loweringState
  subst statement_eq
  have argumentsLowering :=
    ToClight.lower_single_local_expression_list LP64ClightContext.context loweringState
      read.sourceBinding read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  have decRefMember :
      (ids.decRef,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem release.decRefMember
  have relation := located.entry.invariant.state
  obtain ⟨_, cascadeMemory, finalMemory, cascadeRelation, cascadeCounts, keeps, agree, frame, _,
      ⟨⟨entryMemory, countMemory, innerCountMemory, callMemory, execution⟩⟩, preservation⟩ :=
    DecRef.exists_decRefColdExecution_of_certificate checkedProgramInput release includes
      objectLayout namesNodup relation counts lookup cold synchronous (fun freed => nomatch freed)
  have cascadeNext : cascadeMemory.nextBlock = targetMemory.nextBlock :=
    cascadeRelation.runtime.targetNext_eq.trans relation.runtime.targetNext_eq.symm
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
    cascadeRelation.preserveTarget preservation
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  have callFrame : targetMemory.PreservesReservedBlocks reserved finalMemory :=
    (frame reserved allocationAvoids).trans
      (preservation.preservesReservedBlocks fun block member => by
        have validBefore := rootFrame.validBlock (reservedValid block member)
        unfold Memory.State.validBlock at validBefore ⊢
        rw [cascadeNext]
        exact validBefore)
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved
      (located.afterDecrement reads agree cascadeRelation.callerLocals extension preservation
        laterRelation parentEmission childEmission functionLowering argumentsLowering)
      (cascadeCounts.preserveTarget cascadeRelation.runtime extension preservation)
      (transport holds valueRead synchronous)
      (extraPreserve cascadeRelation.runtime extension preservation
        (keeps extra extraDecrement extraRelease extraHolds))
      (sourceTyped.ofReads reads)
      (rootExtension.trans extension) (rootFrame.trans callFrame) nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have pointer : read.targetValue = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp read.valueRelated).2
  have arguments :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals targetTemps
        targetMemory [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [ids.projection.objectPointerType]
        [.pointer (allocation.embedding address) Offset.zero] := by
    rw [← DecRef.objectPointerType_eq release, ← pointer]
    exact
      ClightSemantics.EvalExprList.cons read.evaluation
        (read.toTargetRead.objectPointerCast
          objectType)
        (ClightSemantics.EvalExprList.nil
          (model := clightModel program runtime) (locals := targetLocals)
          (temps := targetTemps) (memory := targetMemory))
  have localAbsent : targetLocals ids.decRef = none :=
    located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_dec_ref" ids.decRef
        (OwnershipDecrementFunctionNames.generatedNameSeparation false none)
        release.decRefIdentifier_eq))
  have callSteps :=
    DecRef.unaryVoidCall_steps_of_member program runtime namesNodup decRefMember
      (GeneratedMain.Clight1Execution.RefCount.decRefFunction_type ids)
      (caller := lowered.function)
      (continuation :=
        .sequence
          (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ []))
          executionContinuation)
      localAbsent arguments (execution.callee targetLocals targetTemps)
  have statementSteps :=
    ClightSemantics.Steps.cons ClightSemantics.Step.sequence
      (ClightSemantics.Steps.cons ClightSemantics.Step.skipSequence callSteps)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.decrement valueRead decrementStep child.simulation.sourceExecution) parentEmission
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ functionLowering argumentsLowering)
      statementSteps (by intro equality; cases equality)⟩

/--
The cascading counterpart of `countedDecReleaseRecursive`, at every result relation
`resultRelation`: a nonpersistent single decrement `dec x 1 false false none`, emitted as
`lean_dec_ref(x)`, extends a counted simulation of its continuation `next` at `headroom` and the
fact `nextFact` to one of `dec x 1 false false none; next` at `headroom` and the fact `fact`,
when at every state with `fact` the value of `x` is an object at `address` of single-threaded
count 1 whose worklist `[.heap address]` is `ReleaseReady` (`ready`: every object that the
release reaches is uncounted or a single-threaded constructor whose count covers the references
to it), and every source release of that value from a state with `fact` reaches a state with
`nextFact` (`transport`). The target runs one call of the Clight1 `lean_dec_ref`, whose
`lean_dec_ref_cold` runs the deletion loop of `lean_del_core` over every constructor whose count
reaches zero (`DecRef.exists_decRefCascadeExecution`), as the external contract
`RefCountRuntimeLayer.ColdRelease` of that loop states it (not a verified C++ implementation).
The other premises are those of `countedDecReleaseRecursive`. It is
`countedDecCascadeRecursiveWith` at the further entry premise `True` (`countedOfTrueStep`).
-/
theorem countedDecCascadeRecursive
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (ready :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object,
            source.heap address = some object ∧
              object.header.references = .singleThreaded 1 ∧
              CertiLean.Runtime.ReleaseReady source [.heap address])
    (includes : RefCountRuntimeLayer.Includes runtime)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          CertiLean.Runtime.SynchronousRelease [.heap address] source [] later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 false false none next) :=
  countedOfTrueStep
    (countedDecCascadeRecursiveWith (certified := certified) decrementRefinement
      checkedProgramInput release objectLayout namesNodup functionNames
      (fun holds read => (ready holds read).imp fun _ found => ⟨found.1, .inr found.2⟩) includes
      transport (extra := fun _ _ _ => True) (by unfold KeepsDecrement; intros; trivial)
      (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial))
    nextRecursive


/--
`countedDecRecursive` with one further entry premise `extra`, at every result relation: a
nonpersistent single decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, extends a
simulation of its continuation `next` under the entry premises `CountsReady headroom`, `nextFact`
and `extra` to one of the `dec` under `CountsReady headroom`, `fact` and `extra`, when `floor x` is
positive (`positive`), every state with `fact` has `CountsAbove floor` (`above`), every non-final
source decrement of the value of `x` from a state with `fact` reaches a state with `nextFact`
(`transport`), and `extra` is kept by the count write (`KeepsDecrement`, `extraDecrement`) and by
target-only activity that preserves every existing block (`KeepsPreserveTarget`, `extraPreserve`):
the step (`exists_nonfinalDecRefStep`) carries every such premise. The other premises are those of
`countedDecRecursive`.
-/
theorem countedDecRecursiveWith
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {fact nextFact : Runtime.State → Prop}
    (positive : 0 < floor objectId)
    (above : ∀ source, fact source → CountsAbove floor source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.DecrementNonfinal value false false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives ids.projection directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.projection directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 false false none next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have countsAbove := above sourceState holds
  have step :=
    countsAbove.decrementNonfinal_of_referenceDecrement positive valueRead
      (decrementRefinement.decrement decrementStep)
  obtain
      ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, keeps, extend⟩ :=
    exists_nonfinalDecRefStep (certified := certified)
      (executionContinuation := executionContinuation) decrementRefinement
      checkedProgramInput release objectLayout namesNodup functionNames positive located
      counts countsAbove sourceTyped valueRead decrementStep
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterCounts (transport holds valueRead step)
      (keeps extra extraDecrement extraPreserve extraHolds) laterTyped
      (rootExtension.trans extension)
      (rootFrame.trans
        (callFrame reserved
          (fun block member => rootFrame.validBlock (reservedValid block member))
          allocationAvoids))
      nextExecution
  exact extend child

/--
`countedDecLocalsRecursive` with one further entry premise `extra`, at every result relation: the
decrement `dec x 1 false false none` on `LocalsReady` owned locals, split at run time into the
non-final store (`countedDecRecursiveWith`) and the cold path at count 1 or stuck
(`countedDecCascadeRecursiveWith`), extends a simulation of `next` under `CountsReady headroom`,
`nextFact` and `extra` to one of the `dec` under `CountsReady headroom`, `fact` and `extra`, when
`extra` is kept by count writes (`KeepsDecrement`), releases (`KeepsRelease`) and target-only
activity that preserves every existing block (`KeepsPreserveTarget`). The other premises are those
of `countedDecLocalsRecursive`.
-/
theorem countedDecLocalsRecursiveWith
    {objectId : FVarId}
    {owned : List FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (ready :
      ∀ {source : Runtime.State}, fact source →
        CertiLean.Runtime.LocalsReady source (objectId :: owned) ∧ source.HeapBelowNext)
    (single :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object,
            source.heap address = some object ∧ object.header.references.SingleOrStuck)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          CertiLean.Runtime.SynchronousRelease [.heap address] source [] later →
            CertiLean.Runtime.LocalsReady later owned → later.HeapBelowNext →
              nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives ids.projection directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next [] root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.projection directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 false false none next) [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  have released :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          CertiLean.Runtime.SynchronousRelease [.heap address] source [] later →
            nextFact later := by
    intro source later address holds read synchronous
    obtain ⟨localsReady, bounded⟩ := ready holds
    exact transport holds read synchronous (localsReady.release bounded read synchronous)
      (synchronous.preserves_heapBelowNext bounded)
  refine CountedLocatedRecursiveWith.of_casesWith
    (first := fun source => fact source ∧
      ∀ address, source.read objectId = some (.heap address) →
        ∃ object, source.heap address = some object ∧
          (object.header.references = .stuck ∨ object.header.references = .singleThreaded 1))
    (second := fun source => fact source ∧
      ∀ address, source.read objectId = some (.heap address) →
        ∃ object references, source.heap address = some object ∧
          object.header.references = .singleThreaded references ∧ 1 < references)
    ?_ ?_ ?_
  · intro source holds
    by_cases isHeap : ∃ address, source.read objectId = some (.heap address)
    · obtain ⟨address, read⟩ := isHeap
      have unique : ∀ other, source.read objectId = some (.heap other) → other = address := by
        intro other otherRead
        rw [read] at otherRead
        exact (CertiLean.Runtime.Value.heap.inj (Option.some.inj otherRead)).symm
      obtain ⟨object, lookup, stuck | ⟨references, singleRefs⟩⟩ := single holds read
      · exact .inl ⟨holds, fun other otherRead => by
          obtain rfl := unique other otherRead
          exact ⟨object, lookup, .inl stuck⟩⟩
      have member :
          CertiLean.Runtime.Value.heap address ∈ (objectId :: owned).filterMap source.read :=
        List.mem_filterMap.mpr ⟨objectId, List.mem_cons_self .., read⟩
      obtain ⟨found, foundLookup, counted⟩ := (ready holds).1 address (.root member)
      obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
      have positive : 1 ≤ references := by
        rcases counted with uncounted | stuck | ⟨count, single', _, bound⟩
        · rw [singleRefs] at uncounted
          cases uncounted
        · rw [singleRefs] at stuck
          cases stuck
        · rw [singleRefs] at single'
          cases single'
          have := List.count_pos_iff.mpr member
          omega
      rcases Nat.lt_or_ge 1 references with above | atMost
      · exact .inr ⟨holds, fun other otherRead => by
          obtain rfl := unique other otherRead
          exact ⟨found, references, lookup, singleRefs, above⟩⟩
      · exact .inl ⟨holds, fun other otherRead => by
          obtain rfl := unique other otherRead
          have one : references = 1 := by omega
          exact ⟨found, lookup, .inr (by rw [singleRefs, one])⟩⟩
    · exact .inl ⟨holds, fun address read => absurd ⟨address, read⟩ isHeap⟩
  · exact countedDecCascadeRecursiveWith (certified := certified)
      decrementRefinement checkedProgramInput release objectLayout namesNodup functionNames
      (fun holds read => by
        obtain ⟨object, lookup, cold⟩ := holds.2 _ read
        exact ⟨object, lookup, cold.imp_right fun one =>
          ⟨one, (ready holds.1).1.releaseReady (List.mem_cons_self ..) read⟩⟩)
      includes (fun holds read synchronous => released holds.1 read synchronous)
      extraDecrement extraRelease extraPreserve nextRecursive
  · exact countedDecRecursiveWith (certified := certified)
      (floor := fun y => if y.name = objectId.name then 1 else 0)
      decrementRefinement checkedProgramInput release objectLayout namesNodup functionNames
      (by simp)
      (fun _ holds fvarId _ positive read => by
        by_cases equal : fvarId.name = objectId.name
        · obtain rfl : fvarId = objectId := by
            cases fvarId
            cases objectId
            cases equal
            rfl
          simpa using holds.2 _ read
        · simp [equal] at positive)
      (fun holds read decrement => by
        cases decrement with
        | heap lookup decrementNonfinal =>
          exact released holds.1 read (.tail (.nonfinal lookup decrementNonfinal) (.refl _ _)))
      extraDecrement extraPreserve nextRecursive

/--
**The decrement node of the counted route on `LocalsReady` locals, split at run time.** A
nonpersistent single decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, extends
a counted simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of
`dec x 1 false false none; next` at `headroom` and the fact `fact`, at every result relation, when
every state with `fact` has the owned locals `x :: owned` `LocalsReady` on a heap below its
frontier (`ready`) and binds `x`, if to a heap object, to a single-threaded or stuck one
(`single`). The count of that object decides the branch in each state: above 1 it is the store of
`rc - 1` (`countedDecSharedRecursive`); at 1 it is `lean_dec_ref_cold` with the cascade of
`lean_del_core` (`countedDecCascadeRecursiveWith`, whose `ReleaseReady` premise `ready`
supplies), and at a stuck count `lean_dec_ref_cold` keeps the object; `LocalsReady` excludes a
count of 0. In both branches the source release keeps the other owned
locals `LocalsReady` and the heap below its frontier (`LocalsReady.release`), and `transport`
only adds what `nextFact` asks beyond them.

`single` is a premise, not a branch: an uncounted (persistent) object, on which `lean_dec_ref`
does nothing, and a thread-shared one, on which it takes the atomic path, are not covered. The
cold path is the external contract `RefCountRuntimeLayer.ColdRelease` of `lean_dec_ref_cold`,
not a verified C++ implementation. The other premises are those of
`countedDecCascadeRecursive`. It holds for every program, function and continuation. It is
`countedDecLocalsRecursiveWith` at the further entry premise `True` (`countedOfTrueStep`).
-/
theorem countedDecLocalsRecursive
    {objectId : FVarId}
    {owned : List FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (ready :
      ∀ {source : Runtime.State}, fact source →
        CertiLean.Runtime.LocalsReady source (objectId :: owned) ∧ source.HeapBelowNext)
    (single :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object,
            source.heap address = some object ∧ object.header.references.SingleOrStuck)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          CertiLean.Runtime.SynchronousRelease [.heap address] source [] later →
            CertiLean.Runtime.LocalsReady later owned → later.HeapBelowNext →
              nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root) :
    CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 false false none next) root :=
  countedOfTrueStep
    (countedDecLocalsRecursiveWith (certified := certified) decrementRefinement
      checkedProgramInput release objectLayout namesNodup functionNames ready single includes
      transport
      (extra := fun _ _ _ => True) (by unfold KeepsDecrement; intros; trivial)
      (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial))
    nextRecursive

end

/-- A checked release cascade can use either heap helper. Both preserve the
same frame over the cascade reached by the source worklist. -/
theorem countedCheckedDecCascadeRecursiveOver
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (route : DecRef.CheckedRoute program runtimeHeader ids projectionIds)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures scalars : Bool}
    (ready :
      ∀ {source : Runtime.State}, fact source →
        ∃ address object, source.read objectId = some (.heap address) ∧
          source.heap address = some object ∧
            object.header.references = .singleThreaded 1 ∧
              CertiLean.Runtime.ReleaseReady source [.heap address] closures false scalars)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
        (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra]))
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId 1 true false none next)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨address, object, heapRead, lookup, single, releaseReady⟩ := ready holds
  obtain rfl : value = .heap address := Option.some.inj (valueRead.symm.trans heapRead)
  have synchronous :
      CertiLean.Runtime.SynchronousRelease [.heap address] sourceState [] laterState := by
    cases decrementRefinement.decrement decrementStep with
    | genericHeap _ synchronous => exact synchronous
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    decrementRefinement.decrement_preserves_read decrementStep
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope valueRead
  obtain
      ⟨decrementStatement, childStatements, decrementEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentDecrement
  have objectType : read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object valueRead (by intro _ equality; cases equality)
      read.argumentEmission
  have site : DecRef.CheckedSite program ids := by
    cases route with
    | external site _ => exact site
    | internal release objectLayout =>
      refine ⟨DecRef.objectPointerType_eq release, release.decIdentifier_eq, ?_, ?_,
        DecRef.freshIdentifier_ne_identifier release.callTemporaryIdentifier_eq
          release.objectParameterIdentifier_eq,
        LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
          release.isScalarIdentifier_eq release.objectParameterIdentifier_eq⟩
      · rw [checkedProgramInput]
        exact certified.headerDefinition_mem release.decMember
      · rw [checkedProgramInput]
        exact certified.headerDefinition_mem release.isScalarMember
  obtain ⟨statement_eq, functionLowering⟩ :=
    DecRef.decrementCall_loweringAt (check := true) site.pointer site.decIdentifier_eq
      read.argumentEmission decrementEmission
      loweringState
  subst statement_eq
  have argumentsLowering :=
    ToClight.lower_single_local_expression_list LP64ClightContext.context loweringState
      read.sourceBinding read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  have relation := located.entry.invariant.state
  obtain ⟨cascadeMemory, _, cascadeRelation, cascadeCounts, keeps, agree, frame, _, cold⟩ :=
    GeneratedFunctionStateRelation.exists_coldRelease relation counts lookup single
      (CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mpr releaseReady) synchronous
      (fun freed => closureHeap freed extraHolds) nofun
      fun scalar => scalarHeaders scalar extraHolds
  obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
  rw [single] at encodes
  have one : rc = 1 := by
    rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
    simpa using encodes.2
  subst one
  have cascadeNext : cascadeMemory.nextBlock = targetMemory.nextBlock :=
    cascadeRelation.runtime.targetNext_eq.trans relation.runtime.targetNext_eq.symm
  have run : DecRef.PointerRun program (IsScalarRuntimeLayer.extend base) ids
      (allocation.embedding address) targetMemory cascadeMemory := by
    cases route with
    | external _ helper =>
      exact helper.released (IsScalarRuntimeLayer.includes_extend base) includes
        (relation.runtime.heapBlockValid lookup) count (by decide) (by decide) cascadeNext cold
    | internal release objectLayout =>
      have decRefMember :
          (ids.decRef,
              .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids))) ∈
            program.input.definitions := by
        rw [checkedProgramInput]
        exact certified.headerDefinition_mem release.decRefMember
      have getRcMember :
          (ids.getRc,
              .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
            program.input.definitions := by
        rw [checkedProgramInput]
        exact certified.headerDefinition_mem release.getRcMember
      have decRefColdMember :
          (ids.decRefCold,
              .function (CtorReleaseHeaderClight.decRefColdFundef LP64ClightContext.context ids)) ∈
            program.input.definitions := by
        rw [checkedProgramInput]
        exact certified.headerDefinition_mem release.decRefColdMember
      obtain ⟨finalMemory, ⟨⟨_, _, execution⟩⟩, preservation⟩ :=
        DecRef.exists_decHeapColdExecution_of_coldRelease program _ includes
          (DecRef.objectPointerType_eq release) objectLayout namesNodup getRcMember
          decRefColdMember decRefMember site.isScalarMember
          (DecRef.freshIdentifier_ne_identifier release.secondCallTemporaryIdentifier_eq
            release.objectParameterIdentifier_eq)
          (DecRef.freshIdentifier_ne_identifier release.callTemporaryIdentifier_eq
            release.objectParameterIdentifier_eq)
          (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
            release.getRcIdentifier_eq release.objectParameterIdentifier_eq)
          (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
            release.decRefColdIdentifier_eq release.objectParameterIdentifier_eq)
          (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
            release.decRefIdentifier_eq release.objectParameterIdentifier_eq)
          (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
            release.isScalarIdentifier_eq release.objectParameterIdentifier_eq)
          (fun _ => IsScalarRuntimeLayer.heap_external _) (relation.runtime.heapBlockValid lookup)
          count (by decide) (by decide) cascadeNext cold
      exact fun locals temps => ⟨finalMemory, ⟨execution.callee locals temps⟩, preservation⟩
  obtain ⟨finalMemory, ⟨callee⟩, preservation⟩ := run targetLocals targetTemps
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
    cascadeRelation.preserveTarget preservation
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  have callFrame : targetMemory.PreservesReservedBlocks reserved finalMemory :=
    (frame reserved (relation.runtime.avoidsLive allocationAvoids)).trans
      (preservation.preservesReservedBlocks fun block member => by
        have validBefore := rootFrame.validBlock (reservedValid block member)
        unfold Memory.State.validBlock at validBefore ⊢
        rw [cascadeNext]
        exact validBefore)
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved
      (located.afterDecrement reads agree cascadeRelation.callerLocals extension preservation
        laterRelation parentEmission childEmission functionLowering argumentsLowering)
      (cascadeCounts.preserveTarget cascadeRelation.runtime extension preservation)
      (transport holds valueRead (decrementRefinement.decrement decrementStep))
      (extraPreserve cascadeRelation.runtime extension preservation
        (keeps extra extraDecrement extraRelease extraHolds))
      (sourceTyped.ofReads reads)
      (rootExtension.trans extension) (rootFrame.trans callFrame) nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have pointer : read.targetValue = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp read.valueRelated).2
  have arguments :
      ClightSemantics.EvalExprList (clightModel program (IsScalarRuntimeLayer.extend base))
        targetLocals targetTemps targetMemory
        [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [ids.projection.objectPointerType]
        [.pointer (allocation.embedding address) Offset.zero] := by
    rw [← site.pointer, ← pointer]
    exact
      ClightSemantics.EvalExprList.cons read.evaluation
        (read.toTargetRead.objectPointerCast
          objectType)
        (ClightSemantics.EvalExprList.nil
          (model := clightModel program (IsScalarRuntimeLayer.extend base))
          (locals := targetLocals) (temps := targetTemps) (memory := targetMemory))
  have localAbsent : targetLocals ids.dec = none :=
    located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_dec" ids.dec
        (OwnershipDecrementFunctionNames.generatedNameSeparation true none)
        site.decIdentifier_eq))
  have callSteps :=
    DecRef.unaryVoidCall_steps_of_member program (IsScalarRuntimeLayer.extend base)
      namesNodup site.decMember
      (GeneratedMain.Clight1Execution.RefCount.decFunction_type ids)
      (caller := lowered.function)
      (continuation :=
        .sequence
          (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ []))
          executionContinuation)
      localAbsent arguments callee
  have statementSteps :=
    ClightSemantics.Steps.cons ClightSemantics.Step.sequence
      (ClightSemantics.Steps.cons ClightSemantics.Step.skipSequence callSteps)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.decrement valueRead decrementStep child.simulation.sourceExecution) parentEmission
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ functionLowering argumentsLowering)
      statementSteps (by intro equality; cases equality)⟩

/--
**The checked decrement that frees an object and every object its release reaches.** A
nonpersistent single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`, extends a
simulation of its continuation `next` under the entry premises `CountsReady headroom`, `nextFact`
and `extra` to one of the `dec` under `CountsReady headroom`, `fact` and `extra`, at every result
relation, on the concrete model whose runtime includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.extend base`) and the reference-count layer (`includes`), when at every
state with `fact` the local `x` reads an object of single-threaded count 1 whose worklist
`[.heap address]` is `ReleaseReady` (`ready`: every object that the release reaches is uncounted
or a single-threaded constructor, or when `closures` holds a closure, whose count covers its
references; at `closures = true`, `extra` relates the closures of the source heap to their blocks,
`closureHeap`, so the deletion loop frees closures and drops their fixed arguments; when `scalars`
holds, also a string or a scalar array, whose block has the header of its kind by `extra`,
`scalarHeaders`, closed by `nofun` at `scalars = false`), and every
source decrement of the value of `x` from a state with `fact` reaches a state with `nextFact`
(`transport`). The
target runs the heap path of `lean_dec`, whose `lean_dec_ref` reads the count 1 and calls
`lean_dec_ref_cold`, whose deletion loop frees every object of the release whose count reaches
zero (`GeneratedFunctionStateRelation.exists_coldRelease`,
`DecRef.exists_decHeapColdExecution_of_coldRelease`), as the external contract
`RefCountRuntimeLayer.ColdRelease` states it. The rest of the heap is framed: the cascade writes
only counts of the objects that the release reaches and frees their blocks. `extra` is kept by
count writes (`KeepsDecrement`), by the erasure of a heap object with the free of its block
(`KeepsRelease`) and by target-only activity that preserves every existing block
(`KeepsPreserveTarget`). The other premises are those of `countedCheckedDecFreeableRecursiveWith`,
which frees one object only. It holds for every program, function and continuation.
-/
theorem countedCheckedDecCascadeRecursiveWith
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures scalars : Bool}
    (ready :
      ∀ {source : Runtime.State}, fact source →
        ∃ address object, source.read objectId = some (.heap address) ∧
          source.heap address = some object ∧
            object.header.references = .singleThreaded 1 ∧
              CertiLean.Runtime.ReleaseReady source [.heap address] closures false scalars)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
        (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra]))
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId 1 true false none next)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  exact countedCheckedDecCascadeRecursiveOver (certified := certified)
    decrementRefinement checkedProgramInput (.internal release objectLayout) includes namesNodup
    functionNames ready transport extraDecrement extraRelease extraPreserve closureHeap
    nextRecursive scalarHeaders

/-- Dispatch final and nonfinal checked decrements using the release
implementation proved for this particular program. -/
theorem countedCheckedDecFreeingRecursiveOver
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (route : DecRef.CheckedRoute program runtimeHeader ids projectionIds)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures scalars : Bool}
    (heapCase :
      ∀ {reservedBlocks : Block → Prop} {allocation : BlockAllocation}
        {source : Runtime.State} {memory : Memory.State} {address : SourceAddress}
        {object : Runtime.HeapObject},
        AllocationStateRelation projectionIds reservedBlocks allocation source memory →
          fact source → extra allocation source memory →
            source.read objectId = some (.heap address) → source.heap address = some object →
              object.header.references.Final →
                (∃ heapFields, Freeable allocation source memory heapFields address object) ∨
                  object.header.references = .singleThreaded 1 ∧
                    CertiLean.Runtime.ReleaseReady source [.heap address] closures false
                      scalars)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
        (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra]))
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId 1 true false none next)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  let cascades : Runtime.State → Prop := fun source =>
    ∃ address object, source.read objectId = some (.heap address) ∧
      source.heap address = some object ∧
        object.header.references = .singleThreaded 1 ∧
          CertiLean.Runtime.ReleaseReady source [.heap address] closures false scalars
  CountedLocatedRecursiveWith.of_casesWith (rest := [extra])
    (first := fun source => fact source ∧ ¬ cascades source)
    (second := fun source => fact source ∧ cascades source)
    (fun source holds =>
      (Classical.em (cascades source)).elim (fun yes => .inr ⟨holds, yes⟩)
        (fun no => .inl ⟨holds, no⟩))
    (countedCheckedDecFreeableRecursiveOver
      (fact := fun source => fact source ∧ ¬ cascades source)
      decrementRefinement checkedProgramInput route includes namesNodup
      functionNames
      (fun relation holds extraHolds read lookup final =>
        (heapCase relation holds.1 extraHolds read lookup final).elim id
          fun ⟨single, ready⟩ => absurd ⟨_, _, read, lookup, single, ready⟩ holds.2)
      (fun holds read decrement => transport holds.1 read decrement)
      extraDecrement extraRelease extraPreserve nextRecursive)
    (countedCheckedDecCascadeRecursiveOver (fact := fun source => fact source ∧ cascades source)
      decrementRefinement checkedProgramInput route includes namesNodup
      functionNames (fun holds => holds.2)
      (fun holds read decrement => transport holds.1 read decrement)
      extraDecrement extraRelease extraPreserve closureHeap nextRecursive scalarHeaders)

/--
**The checked decrement whose last reference frees one object or a cascade.** A nonpersistent
single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`, extends a simulation of its
continuation `next` under `CountsReady headroom`, `nextFact` and `extra` to one of the `dec` under
`CountsReady headroom`, `fact` and `extra`, when at every entry with `fact` and `extra` an object
of a final count that `x` reads is either one that the final `lean_dec` frees alone (`Freeable`:
a constructor whose object fields stay alive, or a big number with its header;
`countedCheckedDecFreeableRecursiveWith`), or an object of single-threaded count 1 whose worklist
`[.heap address]` is `ReleaseReady ... closures false scalars` (with `closureHeap` when `closures`
holds and `scalarHeaders` when `scalars` holds), which
the deletion loop frees together with every object of
its release whose count reaches zero (`countedCheckedDecCascadeRecursiveWith`). Each state takes
the step of its case (`CountedLocatedRecursiveWith.of_casesWith`). The other premises are those of
the two steps. It holds for every program, function and continuation.
-/
theorem countedCheckedDecFreeingRecursiveWith
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures scalars : Bool}
    (heapCase :
      ∀ {reservedBlocks : Block → Prop} {allocation : BlockAllocation}
        {source : Runtime.State} {memory : Memory.State} {address : SourceAddress}
        {object : Runtime.HeapObject},
        AllocationStateRelation ids.projection reservedBlocks allocation source memory →
          fact source → extra allocation source memory →
            source.read objectId = some (.heap address) → source.heap address = some object →
              object.header.references.Final →
                (∃ heapFields, Freeable allocation source memory heapFields address object) ∨
                  object.header.references = .singleThreaded 1 ∧
                    CertiLean.Runtime.ReleaseReady source [.heap address] closures false
                      scalars)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
        (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra]))
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId 1 true false none next)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedCheckedDecFreeingRecursiveOver (certified := certified) decrementRefinement
    checkedProgramInput (.internal release objectLayout) includes namesNodup functionNames
    heapCase transport extraDecrement extraRelease extraPreserve closureHeap nextRecursive
    scalarHeaders

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
