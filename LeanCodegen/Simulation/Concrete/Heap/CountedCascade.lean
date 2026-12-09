/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Data.ReleaseCascade
import LeanCodegen.Simulation.Concrete.Heap.CountedSet
import LeanCodegen.Simulation.Concrete.Heap.DecrementCall
import LeanCodegen.Simulation.Concrete.Heap.Run

/-!
# The counted final release of a constructor whose fields may reach count zero

`countedDecReleaseRecursive` (`Heap/CountedRelease.lean`) is the final `lean_dec_ref(x)` on a
constructor whose object fields the source release keeps alive. This module states the final
one on a heap whose counts cover every reference (`Runtime.ReleaseReady`), where a field may
reach count zero and is freed by the cascade of `lean_del_core`:

* `DecRef.exists_decRefCascadeExecution_of_certificate`: the call `lean_dec_ref(o)` of
  `DecRef.exists_decRefCascadeExecution` on a program of a complete-program certificate with a
  release certificate, which supply its program premises.
* `LocatedEntryRelation.countedDecCascadeRecursive`: a nonpersistent single decrement
  `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, where at every state with the fact
  `fact` the value of `x` is an object of single-threaded count 1 whose worklist is
  `ReleaseReady`, extends a counted simulation of its continuation. The source release erases
  every object whose count reaches zero; the target runs `lean_dec_ref`, whose
  `lean_dec_ref_cold` runs the deletion loop (`DecRef.exists_decRefCascadeExecution`). The
  release writes only counts of heap objects and frees their blocks, so it keeps every reserved
  block of the caller.
* `CountedLocatedRecursiveWith.of_cases`: a counted simulation at a fact that splits, in each
  state, into two facts with a counted simulation each.
* `LocatedEntryRelation.countedDecLocalsRecursive`: the same decrement where every state with
  `fact` has the owned locals `x :: owned` `LocalsReady` on a heap below its frontier and binds
  `x`, if to a heap object, to a single-threaded one. The count decides the branch at run
  time: above 1 the store of `rc - 1` (`countedDecSharedRecursive`), at 1 the cascade
  (`countedDecCascadeRecursive`). The continuation receives `owned` `LocalsReady` on a heap
  below its frontier (`LocalsReady.release`). Uncounted (persistent) and thread-shared objects
  are excluded by premise.

* `LocalsRunReady`, `LocalsRunReady.countedReturnRecursive`: a route of projections,
  constructors, scalar literals, byte switches and `if`s, increments, decrements, persistent
  `rc` instructions and `return` on owned and borrowed locals, whose counted simulation keeps
  `Runtime.OwnedLocalsReady owned borrowed` at every step: owned locals are `LocalsReady` on a
  heap below its frontier whose objects are single-threaded, and borrowed locals are reached
  from the owned ones. The fact is an entry premise of the route.
* `OwnedLocalsReady.of_bindParams`: the fact holds after binding parameters with distinct names
  to values that are `Runtime.ArgumentsReady` (a `ReleaseReady` worklist on a single-threaded
  heap below its frontier). `HeapImage.source_releaseReady`, `HeapImage.argumentsReady`: such
  values on the source heap of a well-formed heap image, the heap of a module entry, when every
  object is named at most once by the arguments and the object fields of the image together
  (`HeapImage.fieldRefs`): arguments that share no object, all of count 1.
* `LocalsRunReady.countedClightCallReturn`: a generated function whose body is such a route on
  all its parameters has a `CountedClightCallReturn` from every caller state whose arguments are
  `Runtime.ArgumentsReady`.

The checked form of the route is `Body/RunValidate.lean`. The result
is an operational refinement statement (claim level (1)). `lean_dec_ref_cold` is an external
function: its behavior here is the contract `RefCountRuntimeLayer.ColdRelease` of the
reference-count runtime layer, a model of the loop of Lean 4.35 `object.cpp`; the C++
implementation itself is not verified.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.Simulation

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
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : LeanCodegen.Runtime.HeapObject}
    (relation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (ready : LeanCodegen.Runtime.ReleaseReady source [.heap address])
    (synchronous : LeanCodegen.Runtime.SynchronousRelease [.heap address] source [] later) :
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
                (ToClight.externalSignature [CtorReleaseHeaderClight.objectPointerType ids]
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
    relation counts lookup single ready synchronous

end DecRef

/-- A counted simulation at the fact `fact` from counted simulations at two facts `first` and
`second` such that every state with `fact` has one of them: the fact is only an entry premise.
-/
theorem CountedLocatedRecursiveWith.of_cases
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
    {code : Code .impure}
    (cases : ∀ source, fact source → first source ∨ second source)
    (firstRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom first code)
    (secondRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom second code) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact code := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  rcases cases sourceState holds with holdsFirst | holdsSecond
  · exact firstRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
      holdsFirst
  · exact secondRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
      holdsSecond

namespace LocatedEntryRelation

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
The other premises are those of `countedDecReleaseRecursive`.
-/
theorem countedDecCascadeRecursive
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
              LeanCodegen.Runtime.ReleaseReady source [.heap address])
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          LeanCodegen.Runtime.SynchronousRelease [.heap address] source [] later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 false false none next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨address, rfl, synchronous⟩ :
      ∃ address, value = .heap address ∧
        LeanCodegen.Runtime.SynchronousRelease [.heap address] sourceState [] laterState := by
    cases decrementRefinement.decrement decrementStep with
    | genericHeap _ synchronous => exact ⟨_, rfl, synchronous⟩
  obtain ⟨object, lookup, single, releaseReady⟩ := ready holds valueRead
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
  obtain ⟨cascadeMemory, finalMemory, cascadeRelation, cascadeCounts, _, agree, frame, _,
      ⟨⟨entryMemory, countMemory, innerCountMemory, callMemory, execution⟩⟩, preservation⟩ :=
    DecRef.exists_decRefCascadeExecution_of_certificate checkedProgramInput release includes
      objectLayout namesNodup relation counts lookup single releaseReady synchronous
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
      (transport holds valueRead synchronous) (sourceTyped.ofReads reads)
      (rootExtension.trans extension) (rootFrame.trans callFrame) nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have pointer : read.targetValue = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp read.valueRelated).2
  have arguments :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals targetTemps
        targetMemory [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [CtorReleaseHeaderClight.objectPointerType ids]
        [.pointer (allocation.embedding address) Offset.zero] := by
    rw [← DecRef.objectPointerType_eq release, ← pointer]
    exact
      ClightSemantics.EvalExprList.cons read.evaluation
        ((read.toCapturedLocalRead (primitives := primitives)).objectPointerCast
          objectType)
        (ClightSemantics.EvalExprList.nil
          (model := clightModel program runtime) (locals := targetLocals)
          (temps := targetTemps) (memory := targetMemory))
  have localAbsent : targetLocals ids.decRef = none :=
    located.entry.invariant.localEntry.functionAllocation.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_dec_ref" ids.decRef
        (OwnershipDecrementFunctionNames.generatedNameSeparation false none)
        release.decRefIdentifier_eq)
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
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.decrement valueRead decrementStep child.simulation.sourceExecution)
      parentEmission
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ functionLowering argumentsLowering)
      statementSteps
      (by intro equality; cases equality)
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .decrement resources
    }⟩


/--
**The decrement node of the counted route on `LocalsReady` locals, split at run time.** A
nonpersistent single decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, extends
a counted simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of
`dec x 1 false false none; next` at `headroom` and the fact `fact`, at every result relation, when
every state with `fact` has the owned locals `x :: owned` `LocalsReady` on a heap below its
frontier (`ready`) and binds `x`, if to a heap object, to a single-threaded one (`single`). The
count of that object decides the branch in each state: above 1 it is the store of `rc - 1`
(`countedDecSharedRecursive`); at 1 it is `lean_dec_ref_cold` with the cascade of
`lean_del_core` (`countedDecCascadeRecursive`, whose `ReleaseReady` premise `ready` supplies);
`LocalsReady` excludes a count of 0. In both branches the source release keeps the other owned
locals `LocalsReady` and the heap below its frontier (`LocalsReady.release`), and `transport`
only adds what `nextFact` asks beyond them.

`single` is a premise, not a branch: an uncounted (persistent) object, on which `lean_dec_ref`
does nothing, and a thread-shared one, on which it takes the atomic path, are not covered. The
cold path is the external contract `RefCountRuntimeLayer.ColdRelease` of `lean_dec_ref_cold`,
not a verified C++ implementation. The other premises are those of
`countedDecCascadeRecursive`. It holds for every program, function and continuation.
-/
theorem countedDecLocalsRecursive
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
    {objectId : FVarId}
    {owned : List FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (ready :
      ∀ {source : Runtime.State}, fact source →
        LeanCodegen.Runtime.LocalsReady source (objectId :: owned) ∧ source.HeapBelowNext)
    (single :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object references,
            source.heap address = some object ∧
              object.header.references = .singleThreaded references)
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          LeanCodegen.Runtime.SynchronousRelease [.heap address] source [] later →
            LeanCodegen.Runtime.LocalsReady later owned → later.HeapBelowNext →
              nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 false false none next) := by
  have released :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          LeanCodegen.Runtime.SynchronousRelease [.heap address] source [] later →
            nextFact later := by
    intro source later address holds read synchronous
    obtain ⟨localsReady, bounded⟩ := ready holds
    exact transport holds read synchronous (localsReady.release bounded read synchronous)
      (synchronous.preserves_heapBelowNext bounded)
  refine CountedLocatedRecursiveWith.of_cases
    (first := fun source => fact source ∧
      ∀ address, source.read objectId = some (.heap address) →
        ∃ object, source.heap address = some object ∧
          object.header.references = .singleThreaded 1)
    (second := fun source => fact source ∧
      ∀ address, source.read objectId = some (.heap address) →
        ∃ object references, source.heap address = some object ∧
          object.header.references = .singleThreaded references ∧ 1 < references)
    ?_ ?_ ?_
  · intro source holds
    by_cases isHeap : ∃ address, source.read objectId = some (.heap address)
    · obtain ⟨address, read⟩ := isHeap
      obtain ⟨object, references, lookup, singleRefs⟩ := single holds read
      have member :
          LeanCodegen.Runtime.Value.heap address ∈ (objectId :: owned).filterMap source.read :=
        List.mem_filterMap.mpr ⟨objectId, List.mem_cons_self .., read⟩
      obtain ⟨found, foundLookup, counted⟩ := (ready holds).1 address (.root member)
      obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
      have positive : 1 ≤ references := by
        rcases counted with uncounted | ⟨count, _, _, _, single', _, bound⟩
        · rw [singleRefs] at uncounted
          cases uncounted
        · rw [singleRefs] at single'
          cases single'
          have := List.count_pos_iff.mpr member
          omega
      have unique : ∀ other, source.read objectId = some (.heap other) → other = address := by
        intro other otherRead
        rw [read] at otherRead
        exact (LeanCodegen.Runtime.Value.heap.inj (Option.some.inj otherRead)).symm
      rcases Nat.lt_or_ge 1 references with above | atMost
      · exact .inr ⟨holds, fun other otherRead => by
          obtain rfl := unique other otherRead
          exact ⟨found, references, lookup, singleRefs, above⟩⟩
      · exact .inl ⟨holds, fun other otherRead => by
          obtain rfl := unique other otherRead
          have one : references = 1 := by omega
          exact ⟨found, lookup, by rw [singleRefs, one]⟩⟩
    · exact .inl ⟨holds, fun address read => absurd ⟨address, read⟩ isHeap⟩
  · exact countedDecCascadeRecursive
      (fun holds read => by
        obtain ⟨object, lookup, singleOne⟩ := holds.2 _ read
        exact ⟨object, lookup, singleOne,
          (ready holds.1).1.releaseReady (List.mem_cons_self ..) read⟩)
      decrementRefinement checkedProgramInput release includes objectLayout namesNodup
      functionNames (fun holds read synchronous => released holds.1 read synchronous)
      nextRecursive
  · exact countedDecSharedRecursive decrementRefinement checkedProgramInput release objectLayout
      namesNodup functionNames (fun holds read => holds.2 _ read)
      (fun holds read decrement => by
        cases decrement with
        | heap lookup decrementNonfinal =>
          exact released holds.1 read (.tail (.nonfinal lookup decrementNonfinal) (.refl _ _)))
      nextRecursive

end LocatedEntryRelation

/-! ## Counted runs on owned locals -/

/--
`LocalsRunReady certified program runtime projectionIds primitives directContext returnType
finalHeadroom headroom owned borrowed code`: `code` is a run of projections, reference-count
instructions and a final return from a source state where `owned` are the owned locals and
`borrowed` the borrowed ones (`Runtime.OwnedLocalsReady owned borrowed`), from `headroom` at the
entry to `finalHeadroom` at the return. The instructions are

* `let y := x.i` (`oproj`) with an object result type, of an owned or borrowed `x`, where `y` is
  not an owned local, at the projection identifiers of the generated-main inline header; `y`
  becomes borrowed;
* `let x := ctor ys` of a constructor with an object, `usize` or scalar field, whose arguments
  are the owned locals `ys` heading the owned locals, where `x` is not one of the other owned
  locals, on a runtime that includes the constructor layer, when the count `1` of the new object
  has room for increments by the headroom; `x` replaces `ys`;
* `let x := l` of an unboxed scalar literal (`uint8` to `usize`), where `x` is not an owned
  local, when the literal step of the primitives is the concrete relation;
* `cases x` on a `uint8_t` local on the general switch route, or on a `UInt8` local with two
  alternatives lowered to a C `if`, whose alternatives emit no join points and are runs on the
  same locals at the same headroom;
* `inc x n c false`, a nonpersistent increment by `n ≤ LEAN_RC_INC_MAX` of an owned or borrowed
  `x`, which uses `n` of the headroom and adds `n` owned copies of `x`;
* `dec x 1 false false none` (`lean_dec_ref`) of the owned local `x` heading the owned locals, at
  every count of its object, on a runtime that includes the reference-count layer, either to the
  Clight1 `lean_dec_ref` at the projection identifiers of a release header (`dec`) or to the
  external `lean_dec_ref` declaration of the runtime header (`decCall`); `x` is dropped and no
  borrowed local is kept;
* `inc x n c true` and `dec x n c true k`, persistent, which change nothing;
* `return x` with the representation of `returnType`, when `finalHeadroom ≤ headroom`;
* a permutation of the owned locals, which changes no code.

Unlike `CountedRunReady`, a decrement may be final, and its release may free the fields of the
object (`countedDecLocalsRecursive`, `countedDecCallRecursive`). Not covered: calls, scalar
constructors, constructors with an erased argument, boxes, partial applications, branches with join
points, `lean_dec` (`dec x 1 true false none`), and heaps with an uncounted (persistent) or
thread-shared object, which `Runtime.OwnedLocalsReady` excludes.
-/
inductive LocalsRunReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (finalHeadroom : Nat) :
    Nat → List FVarId → List FVarId → Code .impure → Prop where
  /-- `return x` with the representation of `returnType`, at every headroom above
  `finalHeadroom`. -/
  | «return» {headroom : Nat} {owned borrowed : List FVarId}
      (fvarId : FVarId)
      (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
      (le : finalHeadroom ≤ headroom) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed (.return fvarId)
  /-- `let y := x.i; next` (`oproj`) of an owned or borrowed `x`, with an object result type and
  `y` not an owned local; `y` is borrowed in `next`. -/
  | projection {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom owned (declaration.fvarId :: borrowed) next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed (.let declaration next)
  /-- `let x := ctor ys; next` of a constructor with an object, `usize` or scalar field whose
  arguments are the owned locals `ys` heading the owned locals, with `x` not one of the other
  owned locals; `x` replaces `ys` in `next`, and the count `1` of the new object has room for
  increments by `headroom` (`room`). -/
  | constructor {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
      {argumentIds : List FVarId} {functionDeclaration : Decl .impure}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (argumentsShape : arguments.toList = argumentIds.map .fvar)
      (room : 1 + headroom < 2 ^ 31)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom (declaration.fvarId :: owned) borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom (argumentIds ++ owned) borrowed (.let declaration next)
  /-- `let x := l; next` of an unboxed scalar literal `l` (`uint8` to `usize`), with `x` not an
  owned local, when the literal step of the primitives is the concrete relation; the owned and
  borrowed locals are kept. -/
  | scalarLiteral {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : LitValue} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalRefinement :
        LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom owned borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed (.let declaration next)
  /-- `cases x` on a local `x` of LCNF type `UInt8` whose two alternatives the emitter lowers to
  a C `if`, whose alternatives emit no join points and are runs on the same owned and borrowed
  locals at the same headroom. -/
  | scalarIf {headroom : Nat} {owned borrowed : List FVarId} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = false)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          LocalsRunReady certified program runtime projectionIds primitives directContext
            returnType finalHeadroom headroom owned borrowed alternative.getCode) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `cases x` on a `uint8_t` local `x` that takes the general switch route, whose alternatives
  emit no join points and are runs on the same owned and borrowed locals at the same headroom. -/
  | scalarSwitch {headroom : Nat} {owned borrowed : List FVarId} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = true)
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          LocalsRunReady certified program runtime projectionIds primitives directContext
            returnType finalHeadroom headroom owned borrowed alternative.getCode) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `inc x n c false; next` of an owned or borrowed `x` with `n ≤ LEAN_RC_INC_MAX` uses `n` of
  the headroom and adds `n` owned copies of `x`. -/
  | inc {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom (List.replicate count objectId ++ owned) borrowed
          next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom (headroom + count) owned borrowed (.inc objectId count check false next)
  /-- `dec x 1 false false none; next` (`lean_dec_ref`) of the owned local `x` heading the owned
  locals, at every count, at the projection identifiers of the release header `ids`; `next` has
  the other owned locals and no borrowed one. -/
  | dec {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId}
      {next : Code .impure} {ids : CtorReleaseHeaderClight.Identifiers}
      (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom owned [] next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom (objectId :: owned) borrowed (.dec objectId 1 false false none next)
  /-- `dec x 1 false false none; next` (`lean_dec_ref`) of the owned local `x` heading the owned
  locals, at every count, lowered to the external `lean_dec_ref` declaration of the decrement
  header certificate `header`, at every projection identifiers; `next` has the other owned locals
  and no borrowed one. -/
  | decCall {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId}
      {next : Code .impure}
      (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom owned [] next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom (objectId :: owned) borrowed (.dec objectId 1 false false none next)
  /-- `inc x n c true; next`, persistent, for every count and check flag. -/
  | persistentInc {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId}
      {count : Nat} {check : Bool} {next : Code .impure}
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom owned borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed (.inc objectId count check true next)
  /-- `dec x n c true k; next`, persistent, for every count, check flag and object count, when
  the decrement and deletion steps of the primitives are the concrete relations. -/
  | persistentDec {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId}
      {count : Nat} {check : Bool} {objects : Option Nat} {next : Code .impure}
      (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom owned borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed (.dec objectId count check true objects next)
  /-- A permutation of the owned locals. -/
  | perm {headroom : Nat} {owned owned' borrowed : List FVarId} {code : Code .impure}
      (perm : owned.Perm owned')
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom headroom owned' borrowed code) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed code

/--
**The counted simulation of a run on owned locals (claim level 1).**

Every body `code` with `LocalsRunReady certified program runtime projectionIds primitives
directContext returnType finalHeadroom headroom owned borrowed code` has a counted simulation in
`lowered` from `headroom` to `finalHeadroom` at the fact `Runtime.OwnedLocalsReady owned borrowed`
whose result relation keeps the counts (`CountedReturnRecursive`), at every function and execution
continuation, root world, `reserved` blocks, root memory, join environment and source result, when
the program is the one of `certified` (`checkedProgramInput`), `directContext` targets LP64
(`directTarget`), the emitted function names of `lowered.function` are certified
(`functionNames`) and the natural literals of `directContext` fit the target (`compatibility`).
Each step keeps the fact: a projection by `OwnedLocalsReady.projection`, a constructor by
`countedReferenceConstructorLetRecursive` and `OwnedLocalsReady.allocateConstructor`, a scalar
literal by `countedScalarLiteralLetRecursive` and `OwnedLocalsReady.write`, a switch by
`countedScalarSwitchRecursive` and an `if` by `countedScalarIfRecursive`, which enter the
selected alternative at the same state, an
increment by `OwnedLocalsReady.increment` (its room comes from `CountsFit`), a decrement by
`countedDecLocalsRecursive` and `OwnedLocalsReady.release`, which split the count at run time
into the store of `rc - 1` and the cascade of `lean_dec_ref_cold`, an external contract, and an
external decrement by `countedDecCallRecursive` (`DecrementReady.of_ownedLocalsReady`), whose
cold release is the same contract. It holds for every such program, function and code.
-/
theorem LocalsRunReady.countedReturnRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom : Nat}
    {lowered : ToClight.LoweredFunction}
    {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed code)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)} :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (LeanCodegen.Runtime.OwnedLocalsReady owned borrowed) code := by
  induction ready generalizing executionContinuation with
  | «return» fvarId ready le =>
      exact LocatedEntryRelation.countedReturnRecursive fvarId ready le
  | projection projectionIds_eq certificate composites_eq valueShape objectType source fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursive certificate
          composites_eq functionNames compatibility valueShape objectType
          (fun holds read projection => holds.projection source read projection fresh)
          nextRecursive
  | constructor includes directContext_eq setterHeader valueShape reference argumentsShape room
      fresh _ nextRecursive =>
      refine
        LocatedEntryRelation.countedReferenceConstructorLetRecursive (certified := certified)
          includes checkedProgramInput directContext_eq functionNames setterHeader valueShape
          reference room
          (fun {state evaluatedState value} holds evaluation => ?_) nextRecursive
      rw [valueShape] at evaluation
      obtain ⟨values, evaluatedArguments, allocation⟩ :=
        (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
      rw [argumentsShape] at evaluatedArguments
      have read :
          ∀ {ids : List FVarId} {values : List (LeanCodegen.Runtime.model primitives).Value},
            EvalArgs (LeanCodegen.Runtime.model primitives) state (ids.map .fvar) values →
              ids.filterMap state.read = values := by
        intro ids
        induction ids with
        | nil =>
            intro values evaluation
            cases evaluation
            rfl
        | cons head rest restRead =>
            intro values evaluation
            cases evaluation with
            | cons headEvaluation restEvaluation =>
                rw [List.filterMap_cons_some (f := state.read) headEvaluation.fvar_read]
                exact congrArg _ (restRead restEvaluation)
      have allocated :=
        LeanCodegen.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
      have stateEq := (congrArg Prod.fst allocated).symm
      have valueEq := (congrArg Prod.snd allocated).symm
      subst stateEq valueEq
      exact holds.allocateConstructor (read evaluatedArguments) fresh
  | scalarLiteral directContext_eq literalRefinement valueShape scalarLiteral fresh _
      nextRecursive =>
      refine
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral
          (fun {state evaluatedState value} holds evaluation => ?_) nextRecursive
      rw [valueShape] at evaluation
      have concrete := literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation)
      have result : evaluatedState = state ∧ ∀ address, value ≠ .heap address := by
        cases scalarLiteral <;> cases concrete <;> exact ⟨rfl, nofun⟩
      obtain ⟨stateEq, scalar⟩ := result
      subst stateEq
      exact holds.write fresh scalar
  | scalarIf discriminantType route joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarIfRecursive compatibility discriminantType route
          joinPoints fun alternative member => armsRecursive alternative member
  | scalarSwitch route discriminantLookup uint8 joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarSwitchRecursive route discriminantLookup uint8
          joinPoints
          (fun alternative member armContinuation armReturn => by
            have arm := armsRecursive alternative member (executionContinuation := armContinuation)
            unfold CountedReturnRecursive at arm
            rw [armReturn] at arm
            exact arm)
  | inc includes header small source _ nextRecursive =>
      exact
        LocatedEntryRelation.countedIncRecursive (certified := certified)
          includes checkedProgramInput header directTarget functionNames small
          (fun holds read step fits =>
            holds.increment source read
              (fun address object _ _ lookup counted => by
                have room := fits address object lookup
                rw [counted] at room
                exact room)
              step)
          nextRecursive
  | dec decrementRefinement release projectionIds_eq includes objectLayout _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedDecLocalsRecursive (certified := certified)
          (fun holds => ⟨holds.1, holds.2.1⟩)
          (fun holds read => holds.single (List.mem_cons_self ..) read)
          decrementRefinement checkedProgramInput release includes objectLayout
          (by rw [checkedProgramInput]; exact certified.definitionNamesNodup) functionNames
          (fun holds read release _ _ => holds.release read release)
          nextRecursive
  | decCall decrementRefinement header includes _ nextRecursive =>
      exact
        LocatedEntryRelation.countedDecCallRecursive (certified := certified) includes
          decrementRefinement checkedProgramInput header functionNames
          (fun holds => DecrementReady.of_ownedLocalsReady holds (List.mem_cons_self ..))
          (fun holds read decrement => by
            cases decrement with
            | genericHeap _ release => exact holds.release read release)
          nextRecursive
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive nextRecursive
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentDecRecursive decrementRefinement
          nextRecursive
  | perm perm _ nextRecursive =>
      exact CountedLocatedRecursiveWith.of_cases (fun _ holds => .inl (holds.perm perm))
        nextRecursive nextRecursive


/-! ## Owned locals at the entry of a heap image -/

namespace HeapImage

/-- The number of times the object fields of the image name the object `index`. -/
def fieldRefs (image : HeapImage) (index : Nat) : Nat :=
  (image.map fun object =>
    (object.objectFields.map ImageValue.source).count (.heap index)).sum

/-- The allocations of an image add its objects to the frontier. -/
theorem next_sourceFrom :
    ∀ (image : HeapImage) (state : LeanCodegen.Runtime.State),
      (sourceFrom state image).next = state.next + image.length
  | [], _ => rfl
  | _ :: rest, state => by
      rw [sourceFrom, next_sourceFrom rest, List.length_cons]
      show state.next + 1 + rest.length = state.next + (rest.length + 1)
      exact (Nat.add_right_comm _ _ _).trans (Nat.add_assoc _ _ _)

/-- The allocations of an image add the references of its object fields to `heapRefs`. -/
theorem heapRefs_sourceFrom :
    ∀ (image : HeapImage) (state : LeanCodegen.Runtime.State) (address : Nat),
      (sourceFrom state image).heapRefs address =
        state.heapRefs address + image.fieldRefs address
  | [], _, _ => rfl
  | object :: rest, state, address => by
      rw [sourceFrom, heapRefs_sourceFrom rest, LeanCodegen.Runtime.State.allocateConstructor,
        LeanCodegen.Runtime.State.heapRefs_allocate]
      simp only [fieldRefs, List.map_cons, List.sum_cons, Nat.add_assoc]
      rfl

/--
The allocations of an image whose objects are well-formed after the `state.next` objects of
`state` keep a heap that is allocated exactly below its frontier and whose objects are
constructors of single-threaded count 1 naming only objects below the frontier.
-/
theorem sourceFrom_invariant :
    ∀ (image : HeapImage) (state : LeanCodegen.Runtime.State),
      WellFormedFrom state.next image →
      (∀ address, address < state.next ↔ (state.heap address).isSome) →
      (∀ address object, state.heap address = some object →
        object.header.references = .singleThreaded 1 ∧
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes ∧
            ∀ target, LeanCodegen.Runtime.Value.heap target ∈ objectFields →
              target < state.next) →
      (∀ address, address < (sourceFrom state image).next ↔
        ((sourceFrom state image).heap address).isSome) ∧
      (∀ address object, (sourceFrom state image).heap address = some object →
        object.header.references = .singleThreaded 1 ∧
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes ∧
            ∀ target, LeanCodegen.Runtime.Value.heap target ∈ objectFields →
              target < (sourceFrom state image).next)
  | [], _, _, allocated, objects => ⟨allocated, objects⟩
  | object :: rest, state, wellFormed, allocated, objects => by
      refine sourceFrom_invariant rest _ wellFormed.2 (fun address => ?_)
        (fun address found lookup => ?_)
      · change address < state.next + 1 ↔
          ((state.heap.insert state.next _) address).isSome
        by_cases same : address = state.next
        · subst same
          rw [LeanCodegen.Runtime.Heap.insert_self]
          exact iff_of_true (Nat.lt_succ_self _) rfl
        · rw [LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same, ← allocated]
          exact ⟨fun below => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ below) same,
            Nat.lt_succ_of_lt⟩
      · change (state.heap.insert state.next _) address = some found at lookup
        change found.header.references = .singleThreaded 1 ∧
          ∃ objectFields usizeFields scalarBytes,
            found.payload = .constructor objectFields usizeFields scalarBytes ∧
            ∀ target, LeanCodegen.Runtime.Value.heap target ∈ objectFields →
              target < state.next + 1
        by_cases same : address = state.next
        · subst same
          rw [LeanCodegen.Runtime.Heap.insert_self, Option.some.injEq] at lookup
          subst lookup
          refine ⟨rfl, _, _, _, rfl, fun target member => ?_⟩
          obtain ⟨value, field, source⟩ := List.mem_map.mp member
          cases value with
          | tagged => cases source
          | ref index =>
              cases source
              exact Nat.lt_succ_of_lt (wellFormed.1.2.2 _ field)
        · rw [LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same] at lookup
          obtain ⟨single, objectFields, usizeFields, scalarBytes, payload, below⟩ :=
            objects address found lookup
          exact ⟨single, objectFields, usizeFields, scalarBytes, payload,
            fun target member => Nat.lt_succ_of_lt (below target member)⟩

/-- The source heap of a well-formed image is allocated exactly below `image.length`, and its
objects are constructors of single-threaded count 1 naming only allocated objects. -/
theorem source_invariant {image : HeapImage} (wellFormed : image.WellFormed) :
    (∀ address, address < image.length ↔ (image.source.heap address).isSome) ∧
      (∀ address object, image.source.heap address = some object →
        object.header.references = .singleThreaded 1 ∧
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes ∧
            ∀ target, LeanCodegen.Runtime.Value.heap target ∈ objectFields →
              target < image.length) := by
  have next : image.source.next = image.length := by
    rw [source, next_sourceFrom]
    exact Nat.zero_add _
  have invariant :=
    sourceFrom_invariant image LeanCodegen.Runtime.State.empty wellFormed
      (fun address => iff_of_false (Nat.not_lt_zero address) (by simp [
        LeanCodegen.Runtime.State.empty, LeanCodegen.Runtime.Heap.empty]))
      (fun address object lookup => by
        simp [LeanCodegen.Runtime.State.empty, LeanCodegen.Runtime.Heap.empty] at lookup)
  rw [← source, next] at invariant
  exact invariant

/--
**The release invariant of a heap image.** A worklist of values whose heap objects are objects of
a well-formed image is `ReleaseReady` on the source heap of the image when every object is named
at most once by the worklist and the object fields of the image together (`once`): the objects
then form a forest whose roots the worklist names, all of count 1.
-/
theorem source_releaseReady {image : HeapImage} {worklist : List LeanCodegen.Runtime.Value}
    (wellFormed : image.WellFormed)
    (roots : ∀ address, LeanCodegen.Runtime.Value.heap address ∈ worklist →
      address < image.length)
    (once : ∀ address, worklist.count (.heap address) + image.fieldRefs address ≤ 1) :
    LeanCodegen.Runtime.ReleaseReady image.source worklist := by
  obtain ⟨allocated, objects⟩ := source_invariant wellFormed
  refine LeanCodegen.Runtime.ReleaseReady.of_allocated
    (fun address member => (allocated address).mp (roots address member))
    (fun lookup payload member => ?_) (fun address object lookup => ?_)
  · obtain ⟨_, _, _, _, payload', below⟩ := objects _ _ lookup
    rw [payload, LeanCodegen.Runtime.Payload.constructor.injEq] at payload'
    rw [payload'.1] at member
    exact (allocated _).mp (below _ member)
  · obtain ⟨single, objectFields, usizeFields, scalarBytes, payload, _⟩ :=
      objects address object lookup
    refine .inr ⟨1, objectFields, usizeFields, scalarBytes, single, payload, ?_⟩
    rw [source, heapRefs_sourceFrom]
    exact Nat.zero_add _ ▸ once address

/--
**The arguments at the entry of a heap image.** On a state with the heap and frontier of the
source heap of a well-formed image, values `arguments` are `Runtime.ArgumentsReady` when every
heap object they name is an object of the image and every object is named at most once by the
arguments and the object fields of the image together: arguments that share no object, all of
count 1.
-/
theorem argumentsReady {image : HeapImage} {state : LeanCodegen.Runtime.State}
    {arguments : List LeanCodegen.Runtime.Value} (wellFormed : image.WellFormed)
    (heap_eq : state.heap = image.source.heap) (next_eq : state.next = image.source.next)
    (roots : ∀ address, LeanCodegen.Runtime.Value.heap address ∈ arguments →
      address < image.length)
    (once : ∀ address, arguments.count (.heap address) + image.fieldRefs address ≤ 1) :
    LeanCodegen.Runtime.ArgumentsReady arguments state := by
  obtain ⟨allocated, objects⟩ := source_invariant wellFormed
  have next : image.source.next = image.length := by
    rw [source, next_sourceFrom]
    exact Nat.zero_add _
  refine LeanCodegen.Runtime.ArgumentsReady.of_heap_eq (state := image.source)
    ⟨source_releaseReady wellFormed roots once,
    fun address object lookup => ?_, fun address object lookup => ?_,
    fun lookup payload member => ?_⟩ heap_eq next_eq
  · rw [next]
    exact (allocated address).mpr (by rw [lookup]; rfl)
  · exact ⟨1, (objects address object lookup).1⟩
  · obtain ⟨_, _, _, _, payload', below⟩ := objects _ _ lookup
    rw [payload, LeanCodegen.Runtime.Payload.constructor.injEq] at payload'
    rw [payload'.1] at member
    rw [next]
    exact below _ member

end HeapImage

/--
**Owned parameters after binding.** Binding parameters with distinct names `params` to values
`arguments` that are `Runtime.ArgumentsReady` on `state` gives `OwnedLocalsReady` of all the
parameters, with no borrowed local: the entry fact of `LocalsRunReady.countedReturnRecursive`.
The fact is about counts: a parameter marked borrowed in `params` is in its owned list too.
-/
theorem _root_.LeanCodegen.Runtime.OwnedLocalsReady.of_bindParams
    {primitives : LeanCodegen.Runtime.Primitives} {params : List (Param .impure)}
    {arguments : List LeanCodegen.Runtime.Value} {state bound : LeanCodegen.Runtime.State}
    (nodup : (params.map fun param => param.fvarId.name).Nodup)
    (binding :
      bindParams (LeanCodegen.Runtime.model primitives) params arguments state = some bound)
    (entry : LeanCodegen.Runtime.ArgumentsReady arguments state) :
    LeanCodegen.Runtime.OwnedLocalsReady (params.map Param.fvarId) [] bound := by
  have reads :
      ∀ {params : List (Param .impure)} {arguments : List LeanCodegen.Runtime.Value}
        {state bound : LeanCodegen.Runtime.State},
        (params.map fun param => param.fvarId.name).Nodup →
          bindParams (LeanCodegen.Runtime.model primitives) params arguments state =
              some bound →
            (params.map Param.fvarId).filterMap bound.read = arguments ∧
              bound.heap = state.heap ∧ bound.next = state.next ∧
              ∀ fvarId : FVarId, (∀ param ∈ params, param.fvarId.name ≠ fvarId.name) →
                bound.read fvarId = state.read fvarId := by
    intro params
    induction params with
    | nil =>
        intro arguments state bound _ binding
        cases arguments with
        | nil =>
            cases Option.some.inj binding
            exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
        | cons => simp [bindParams] at binding
    | cons param rest restReads =>
        intro arguments state bound nodup binding
        cases arguments with
        | nil => simp [bindParams] at binding
        | cons value values =>
            simp only [bindParams] at binding
            rw [List.map_cons, List.nodup_cons] at nodup
            obtain ⟨restRead, heap, next, others⟩ := restReads nodup.2 binding
            have head : bound.read param.fvarId = some value := by
              rw [others param.fvarId
                (fun other member same => nodup.1 (List.mem_map.mpr ⟨other, member, same⟩))]
              simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.read_write]
            refine ⟨?_, heap, next, fun fvarId distinct => ?_⟩
            · rw [List.map_cons, List.filterMap_cons_some head, restRead]
            · rw [others fvarId
                (fun other member => distinct other (List.mem_cons_of_mem _ member))]
              exact LeanCodegen.Runtime.State.read_write_of_name_ne _ _ _ _
                (Ne.symm (distinct param List.mem_cons_self))
  obtain ⟨read, heap, next, _⟩ := reads nodup binding
  apply LeanCodegen.Runtime.OwnedLocalsReady.of_arguments
  rw [read]
  exact entry.of_heap_eq heap next


/--
**The call of a generated function whose body is a counted run on its parameters (claim level
(1)).** When the body of `callee` is a `LocalsRunReady` run from `headroom` to `finalHeadroom` on
the owned locals of all its parameters, with no borrowed local, it has a `CountedClightCallReturn`
from `headroom` to `finalHeadroom` on every run from a caller state whose arguments are
`Runtime.ArgumentsReady`, when the parameters have distinct names and the arguments their
types. The entry fact `Runtime.OwnedLocalsReady` is `OwnedLocalsReady.of_bindParams`, the body
simulation `LocalsRunReady.countedReturnRecursive`, and the call
`CountedClightCallReturn.of_countedReturnRecursive`. `HeapImage.argumentsReady` supplies the
precondition on the heap image of arguments that share no object.
-/
theorem LocalsRunReady.countedClightCallReturn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (callee : GeneratedCallee program runtime) {finalHeadroom headroom : Nat}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom headroom
        (callee.declaration.params.toList.map Param.fvarId) [] callee.code)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {arguments : List LeanCodegen.Runtime.Value}
    {state entryState bodyState : LeanCodegen.Runtime.State} {result : LeanCodegen.Runtime.Value}
    (entry : LeanCodegen.Runtime.ArgumentsReady arguments state)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (LeanCodegen.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [directContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  exact
    CountedClightCallReturn.of_countedReturnRecursive callee
      (fun _ _ _ _ _ =>
        ready.countedReturnRecursive checkedProgramInput directTarget callee.functionNames
          (Simulation.programNatLiteralTargetCompatibilityAtDeclaration certified
            directContext_eq rfl))
      bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (LeanCodegen.Runtime.OwnedLocalsReady.of_bindParams nodup bound
        (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl))
      execution

end LeanCodegen.CompCert.V318.Concrete.Runtime
