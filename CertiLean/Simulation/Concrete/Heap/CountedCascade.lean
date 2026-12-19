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
  `x`, if to a heap object, to a single-threaded one. The count decides the branch at run
  time: above 1 the store of `rc - 1` (`countedDecSharedRecursive`), at 1 the cascade
  (`countedDecCascadeRecursive`). The continuation receives `owned` `LocalsReady` on a heap
  below its frontier (`LocalsReady.release`). Uncounted (persistent) and thread-shared objects
  are excluded by premise. `LocatedEntryRelation.countedDecLocalsRecursiveWith` is the same step
  under one further entry premise kept by count writes, releases and target-only activity
  (with `countedDecRecursiveWith` for the store and `CountedLocatedRecursiveWith.of_casesWith` for
  the split); `countedDecLocalsRecursive` is its instance at `True`.

* `LocalsRunReady`, `LocalsRunReady.countedReturnRecursive`: a route of projections,
  constructors, scalar literals, boxed scalars (`lean_box(index)`), byte switches and `if`s,
  increments, decrements, persistent `rc` instructions, calls of functions of the program on
  owned locals (`countedCallLetRecursive`, at call facts that cover the calls of the primitives)
  and `return` on owned and borrowed locals, whose counted simulation keeps
  `Runtime.OwnedLocalsReady owned borrowed` at every step: owned locals are `LocalsReady` on a
  heap below its frontier whose objects are single-threaded, and borrowed locals are reached
  from the owned ones. The fact is an entry premise of the route.
* `LocalsRunReady.countedReturnRecursiveWith`: the same route beside a table of statics
  `pointers` placed at the root and a table of once cells `cells` filled at the root, which adds
  the ground read `let x := g` of a `pointers` entry (`countedGroundReadLetRecursive`) and the
  once read `let x := c` of a `cells` entry (`countedOnceReadLetRecursive`). Its counted
  simulation keeps `Runtime.OwnedPersistentReady owned borrowed []` and that the value of every
  entry of both tables is persistent; `LocalsRunReady.countedReturnRecursive` is its instance at
  the empty tables.
* `OwnedPersistentReady.writeOwned`: a new owned local of a value that is not a heap object
  keeps the fact.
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
final decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, on an object of count 1
whose worklist is `ReleaseReady` (`ready`), extends a simulation of its continuation `next` under
the entry premises `CountsReady headroom`, `nextFact` and `extra` to one of the `dec` under
`CountsReady headroom`, `fact` and `extra`, when `extra` is kept by count writes
(`KeepsDecrement`), by the erasure of a heap object with the free of its block (`KeepsRelease`)
and by target-only activity that preserves every existing block (`KeepsPreserveTarget`): the
cascade of `lean_del_core` (`DecRef.exists_decRefCascadeExecution`) carries every premise of the
first two kinds and the rest of the call preserves every existing block. The other premises are
those of `countedDecCascadeRecursive`.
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
              object.header.references = .singleThreaded 1 ∧
              CertiLean.Runtime.ReleaseReady source [.heap address])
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
  obtain ⟨cascadeMemory, finalMemory, cascadeRelation, cascadeCounts, keeps, agree, frame, _,
      ⟨⟨entryMemory, countMemory, innerCountMemory, callMemory, execution⟩⟩, preservation⟩ :=
    DecRef.exists_decRefCascadeExecution_of_certificate checkedProgramInput release includes
      objectLayout namesNodup relation counts lookup single releaseReady synchronous
      (fun freed => nomatch freed)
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
      checkedProgramInput release objectLayout namesNodup functionNames ready includes transport
      (extra := fun _ _ _ => True) (by unfold KeepsDecrement; intros; trivial)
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
non-final store (`countedDecRecursiveWith`) and the final cascade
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
          ∃ object references,
            source.heap address = some object ∧
              object.header.references = .singleThreaded references)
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
          CertiLean.Runtime.Value.heap address ∈ (objectId :: owned).filterMap source.read :=
        List.mem_filterMap.mpr ⟨objectId, List.mem_cons_self .., read⟩
      obtain ⟨found, foundLookup, counted⟩ := (ready holds).1 address (.root member)
      obtain rfl : found = object := Option.some.inj (foundLookup.symm.trans lookup)
      have positive : 1 ≤ references := by
        rcases counted with uncounted | ⟨count, single', _, bound⟩
        · rw [singleRefs] at uncounted
          cases uncounted
        · rw [singleRefs] at single'
          cases single'
          have := List.count_pos_iff.mpr member
          omega
      have unique : ∀ other, source.read objectId = some (.heap other) → other = address := by
        intro other otherRead
        rw [read] at otherRead
        exact (CertiLean.Runtime.Value.heap.inj (Option.some.inj otherRead)).symm
      rcases Nat.lt_or_ge 1 references with above | atMost
      · exact .inr ⟨holds, fun other otherRead => by
          obtain rfl := unique other otherRead
          exact ⟨found, references, lookup, singleRefs, above⟩⟩
      · exact .inl ⟨holds, fun other otherRead => by
          obtain rfl := unique other otherRead
          have one : references = 1 := by omega
          exact ⟨found, lookup, by rw [singleRefs, one]⟩⟩
    · exact .inl ⟨holds, fun address read => absurd ⟨address, read⟩ isHeap⟩
  · exact countedDecCascadeRecursiveWith (certified := certified)
      decrementRefinement checkedProgramInput release objectLayout namesNodup functionNames
      (fun holds read => by
        obtain ⟨object, lookup, singleOne⟩ := holds.2 _ read
        exact ⟨object, lookup, singleOne,
          (ready holds.1).1.releaseReady (List.mem_cons_self ..) read⟩)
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
          ∃ object references,
            source.heap address = some object ∧
              object.header.references = .singleThreaded references)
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

/-! ## Counted runs on owned locals -/

/--
`LocalsRunReady certified program runtime projectionIds primitives directContext returnType
finalHeadroom pointers cells strict headroom owned borrowed code`: `code` is a run of projections,
reference-count instructions and a final return from a source state where `owned` are the owned
locals and `borrowed` the borrowed ones (`Runtime.OwnedLocalsReady owned borrowed`), from
`headroom` at the entry to `finalHeadroom` at the return. The instructions are

* `let y := x.i` (`oproj`) with an object result type, of an owned or borrowed `x`, where `y` is
  not an owned local, at the projection identifiers of the generated-main inline header; `y`
  becomes borrowed;
* `let x := ctor ys` of a constructor with an object, `usize` or scalar field, whose arguments
  are the owned locals `ys` heading the owned locals, where `x` is not one of the other owned
  locals, on a runtime that includes the constructor layer, when the count `1` of the new object
  has room for increments by the headroom; `x` replaces `ys`;
* `let x := l` of an unboxed scalar literal (`uint8` to `usize`), where `x` is not an owned
  local, when the literal step of the primitives is the concrete relation;
* `let x := v` of a value `v` that lowers to `lean_box(index)` with `index < 2 ^ 31` (`◾`, or a
  constructor without runtime fields) at an object type, where `x` is not an owned local, at the
  header certificate of the source-stage `lean_box`, when the literal step of the primitives is
  the concrete relation; `x` holds the boxed scalar `index`, which owns no reference, and
  becomes owned;
* `cases x` on a `uint8_t` local on the general switch route, or on a `UInt8` local with two
  alternatives lowered to a C `if`, whose alternatives emit no join points and are runs on the
  same locals at the same headroom;
* `inc x n c false`, a nonpersistent increment by `n ≤ LEAN_RC_INC_MAX` of an owned or borrowed
  `x`, which uses `n` of the headroom and adds `n` owned copies of `x`;
* `dec x 1 false false none` (`lean_dec_ref`) of the owned local `x` heading the owned locals, at
  every count of its object, on a runtime that includes the reference-count layer, either to the
  Clight1 `lean_dec_ref` at the projection identifiers of a release header (`dec`) or to the
  external `lean_dec_ref` declaration of the runtime header (`decCall`), and `dec x 1 true false
  none` (`lean_dec`, which skips a tagged scalar) to the external `lean_dec` declaration
  (`decCall`); `x` is dropped and no borrowed local is kept;
* `dec x 1 c false (some n)` (`lean_dec_ref_known(x, n)`, `n < 2 ^ 32`) of the owned local `x`
  heading the owned locals, at every count of its object and every check flag `c`, to the
  external `lean_dec_ref_known` declaration of the runtime header (`decKnown`), under the same
  conditions on the locals;
* `inc x n c true` and `dec x n c true k`, persistent, which change nothing;
* `return x` with the representation of `returnType`, when `finalHeadroom ≤ headroom`, and
  when `strict` holds, of an owned local `x`;
* a permutation of the owned locals, which changes no code;
* `let x := g` (`fap g #[]`), a ground read of an entry `(g, identifier)` of the table
  `pointers` of `lean_object *` globals, where `x` is neither an owned nor a borrowed local; `x`
  holds a persistent value and is neither owned nor borrowed in `next`;
* `let x := c` (`fap c #[]`), a once read (`lean_obj_once` and its typed variants) of an entry
  `(c, type, once, slot, cell, init)` of the table `cells` of once cells, under the same
  conditions on `x`.

Unlike `CountedRunReady`, a decrement may be final, and its release may free the fields of the
object (`countedDecLocalsRecursive`, `countedDecCallRecursive`,
`countedDecKnownCallRecursiveWith` at `True`). Not covered: constructors with an
erased argument, boxes of scalars, partial applications, branches with join points, and heaps with
an uncounted (persistent) or thread-shared object, which `Runtime.OwnedLocalsReady` excludes.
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
    (finalHeadroom : Nat)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident))
    (strict : Bool) :
    Nat → List FVarId → List FVarId → Code .impure → Prop where
  /-- `return x` with the representation of `returnType`, at every headroom above
  `finalHeadroom`, of an owned `x` when `strict`. -/
  | «return» {headroom : Nat} {owned borrowed : List FVarId}
      (fvarId : FVarId)
      (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
      (le : finalHeadroom ≤ headroom)
      (owns : strict = true → fvarId ∈ owned) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed (.return fvarId)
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
          returnType finalHeadroom pointers cells strict
            headroom owned (declaration.fvarId :: borrowed) next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed (.let declaration next)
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
          returnType finalHeadroom pointers cells strict
            headroom (declaration.fvarId :: owned) borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict
          headroom (argumentIds ++ owned) borrowed (.let declaration next)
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
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed (.let declaration next)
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
            returnType finalHeadroom pointers cells strict headroom owned borrowed
              alternative.getCode) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed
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
            returnType finalHeadroom pointers cells strict headroom owned borrowed
              alternative.getCode) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed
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
          returnType finalHeadroom pointers cells strict headroom
            (List.replicate count objectId ++ owned) borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict (headroom + count) owned borrowed
          (.inc objectId count check false next)
  /-- `dec x 1 false false none; next` (`lean_dec_ref`) of the owned local `x` heading the owned
  locals, at every count, at the projection identifiers of the release header `ids`; `next` has
  the other owned locals and no borrowed one. -/
  | dec {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId}
      {next : Code .impure} {ids : CtorReleaseHeaderClight.Identifiers}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some ids.projection.objectLayout)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned [] next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom (objectId :: owned) borrowed
          (.dec objectId 1 false false none next)
  /-- `dec x 1 c false none; next` (`lean_dec` when `c`, `lean_dec_ref` otherwise) of the owned
  local `x` heading the owned locals, at every count and every check flag `c`, lowered to the
  external `lean_dec` or `lean_dec_ref` declaration of the decrement header certificate `header`,
  at every projection identifiers; `next` has the other owned locals and no borrowed one. -/
  | decCall {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId} {check : Bool}
      {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned [] next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom (objectId :: owned) borrowed
          (.dec objectId 1 check false none next)
  /-- `inc x n c true; next`, persistent, for every count and check flag. -/
  | persistentInc {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId}
      {count : Nat} {check : Bool} {next : Code .impure}
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed (.inc objectId count check true
          next)
  /-- `dec x n c true k; next`, persistent, for every count, check flag and object count, when
  the decrement and deletion steps of the primitives are the concrete relations. -/
  | persistentDec {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId}
      {count : Nat} {check : Bool} {objects : Option Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict
          headroom owned borrowed (.dec objectId count check true objects next)
  /-- A permutation of the owned locals. -/
  | perm {headroom : Nat} {owned owned' borrowed : List FVarId} {code : Code .impure}
      (perm : owned.Perm owned')
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned' borrowed code) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed code
  /-- `let x := g; next`, a ground read (`fap g #[]` at an object type, `g` not the current
  function, an ordinary declaration without parameters whose reference mode is not `closedTerm`,
  at an object signature whose C name resolves to `identifier`) of the entry `(g, identifier)` of
  `pointers`, with `x` neither an owned nor a borrowed local; the owned and borrowed locals are
  kept. -/
  | closedRead {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {name : Name} {info : Direct.FunctionInfo}
      {identifier : Clight.Ident}
      (member : (name, identifier) ∈ pointers)
      (valueShape : declaration.value = .fap name #[])
      (objectType : Direct.isObjectType declaration.type = true)
      (notCurrent : (directContext.currentFunction == name) = false)
      (infoRequired : Direct.requireFunction directContext name = .ok info)
      (callMode : info.callMode = .ordinary)
      (referenceMode : info.referenceMode ≠ .closedTerm)
      (parameters : info.signature.params = #[])
      (signatureObject : Direct.isObjectType info.signature.type = true)
      (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed (.let declaration next)
  /-- `let x := c; next`, a once read (`fap c #[]`, `c` not the current function, an ordinary
  declaration without parameters whose reference mode is `closedTerm`, read by the once read
  `onceName` of the IR type of `x`, whose C names `c`, `c_once` and `_init_c` resolve to `slot`,
  `cell` and `init`) of the entry `(c, type, once, slot, cell, init)` of `cells` at the IR type
  `type` of `x`, with `x` neither an owned nor a borrowed local; the owned and borrowed locals
  are kept. -/
  | onceRead {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {name : Name} {info : Direct.FunctionInfo} {onceName : String}
      {surface : Surface.CType} {valueType : Clight.CType} {ids : OnceHeaderClight.Identifiers}
      {slot cell init : Clight.Ident}
      (member : (name, declaration.type, ids.once, slot, cell, init) ∈ cells)
      (valueShape : declaration.value = .fap name #[])
      (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
      (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
      (readName : Direct.closedTermReadName declaration.type = some onceName)
      (notCurrent : (directContext.currentFunction == name) = false)
      (infoRequired : Direct.requireFunction directContext name = .ok info)
      (callMode : info.callMode = .ordinary)
      (referenceMode : info.referenceMode = .closedTerm)
      (parameters : info.signature.params = #[])
      (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
      (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
      (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
      (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
      (initResolution : LP64ClightContext.context.identifier info.initName = some init)
      (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
      (onceMember :
        (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
          program.input.definitions)
      (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
      (stateOffset :
        FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
          some (Offset.zero, .full))
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed (.let declaration next)
  /-- `let y := f xs; next` of a function `f` of the program on owned variables `xs`, with an
  object result type: the call consumes `xs`, and `y` is owned in `next`. Every call of
  `primitives` at `f` on arguments is one of `calls` (`covers`), each of which keeps the locals
  and, from counts with room for the headroom, the owned locals ready with room for
  `nextHeadroom` (`keeps`), is a counted run of the Clight function of `f` from the headroom to
  `nextHeadroom` from `CountedArgumentsReady` arguments of the types of `parameters` (`callRun`,
  where `parameterTypes` types the arguments of the call) and, from a heap below its next
  address, keeps every persistent value persistent (`callPersistent`); `next` runs from
  `nextHeadroom`. -/
  | call {headroom nextHeadroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {name : Name} {arguments : Array (Arg .impure)}
      {argumentIds : List FVarId} {identifier : Clight.Ident} {function : Clight.Function}
      {info : Direct.FunctionInfo} {functionSurfaceType resultSurfaceType : Surface.CType}
      {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
      {parameters : List (Param .impure)}
      (valueShape : declaration.value = .fap name arguments)
      (argumentsShape : arguments.toList = argumentIds.map Arg.fvar)
      (objectType : Direct.isObjectType declaration.type = true)
      (member : (identifier, .function (.internal function)) ∈ program.input.definitions)
      (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup)
      (argumentTypes :
        CallArgumentTypes directContext arguments.toList (function.parameters.map Prod.snd))
      (resultEmission : Direct.ofImpureType declaration.type = .ok resultSurfaceType)
      (resultTranslation :
        ToClight.ofType LP64ClightContext.context resultSurfaceType = .ok function.returnType)
      (infoRequired : Direct.requireFunction directContext name = .ok info)
      (callMode : info.callMode = .ordinary)
      (referenceMode : info.referenceMode = .ordinary)
      (parametersPresent :
        ∀ parameter ∈ info.signature.params.toList, parameter.type.isVoid = false)
      (globalEmission : Direct.functionGlobal info = .ok (.global info.cName functionSurfaceType))
      (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
      (functionTypeTranslation :
        ToClight.ofType LP64ClightContext.context functionSurfaceType =
          .ok (ClightSemantics.functionType function))
      (parameterCount : info.signature.params.size = function.parameters.length)
      (parametersNonempty : function.parameters ≠ [])
      (covers :
        ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
          {result : Runtime.Value},
          primitives.call name values state finalState result →
            values = [] ∨ calls name values state finalState result)
      (keeps : Runtime.RunCallsKeep calls name headroom nextHeadroom)
      (callRun :
        ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
          {result : Runtime.Value},
          calls name values state finalState result →
            ParametersTyped parameters values →
            Runtime.CountedArgumentsReady values state →
            CountedClightCallRun program runtime projectionIds function
              (fun value => GeneratedValueType value declaration.type) headroom nextHeadroom
              values state finalState result)
      (callPersistent :
        ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
          {result value : Runtime.Value},
          calls name values state finalState result → state.HeapBelowNext →
            state.Persistent value → finalState.Persistent value)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict nextHeadroom (declaration.fvarId :: owned)
            [] next)
      (parameterTypes : CallParameterTypes directContext arguments.toList parameters) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom (argumentIds ++ owned) []
          (.let declaration next)
  /-- `let x := v; next` of a value `v` that lowers to `lean_box(index)` with `index < 2 ^ 31`
  (`Clight1.BoxedScalarValue`: `◾` or a constructor without runtime fields) at an object type,
  with `x` not an owned local, at the header certificate `boxHeader` of the source-stage
  `lean_box`, when the literal step of the primitives is the concrete relation; `x` holds the
  boxed scalar `index`, which owns no reference, and becomes owned in `next`. -/
  | boxedScalar {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom (declaration.fvarId :: owned)
            borrowed next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed (.let declaration next)
  /-- `dec x 1 c false (some n)` (`lean_dec_ref_known(x, n)`) of the owned local `x` heading the
  owned locals, at every count of its object, every check flag `c` and every `n < 2 ^ 32`,
  lowered to the external `lean_dec_ref_known` declaration of the decrement header certificate
  `header`; `next` has the other owned locals and no borrowed one. -/
  | decKnown {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId} {check : Bool}
      {objects : Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (fit : objects < 2 ^ 32)
      (nextReady :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned [] next) :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom (objectId :: owned) borrowed
          (.dec objectId 1 check false (some objects) next)

/-- **A new owned local of a value that is not a heap object.** A write of a value that is not a
heap object to a local that is neither an owned nor a persistent local adds it in front of the
owned locals and keeps the borrowed and persistent locals: the value names no address, so the
owned locals reach and count the same objects (`ReleaseReady.append_unnamed`). -/
theorem _root_.CertiLean.Runtime.OwnedPersistentReady.writeOwned
    {owned borrowed persistent : List FVarId} {state : CertiLean.Runtime.State}
    {writtenId : FVarId} {value : CertiLean.Runtime.Value}
    (ready : CertiLean.Runtime.OwnedPersistentReady owned borrowed persistent state)
    (fresh : ∀ other ∈ owned, other.name ≠ writtenId.name)
    (freshPersistent : ∀ other ∈ persistent, other.name ≠ writtenId.name)
    (scalar : ∀ address, value ≠ .heap address) :
    CertiLean.Runtime.OwnedPersistentReady (writtenId :: owned) borrowed persistent
      (state.write writtenId value) := by
  have written := ready.write fresh freshPersistent scalar
  have head : (state.write writtenId value).read writtenId = some value := by
    rw [CertiLean.Runtime.State.read_write]
    simp
  have values : (writtenId :: owned).filterMap (state.write writtenId value).read =
      [value] ++ owned.filterMap (state.write writtenId value).read := by
    rw [List.filterMap_cons, head]
    rfl
  have unnamed : ∀ address, CertiLean.Runtime.Value.heap address ∉ [value] :=
    fun address member => scalar address (List.mem_singleton.mp member).symm
  refine ⟨?_, written.2.1, written.2.2.1, written.2.2.2.1,
    fun borrowedId member address read => ?_, written.2.2.2.2.2.1,
    fun address reaches => written.2.2.2.2.2.2 address ?_⟩
  · unfold CertiLean.Runtime.LocalsReady
    rw [values]
    exact CertiLean.Runtime.ReleaseReady.append_unnamed written.1 unnamed
  · rw [values]
    exact (written.2.2.2.2.1 borrowedId member address read).mono fun _ member =>
      List.mem_append_right _ member
  · rw [values] at reaches
    exact reaches.of_roots fun target member =>
      .root ((List.mem_append.mp member).resolve_left (unnamed target))

/-- **A known-layout decrement of the first owned local keeps the others ready.** A nonpersistent
single decrement `dec x 1 c false (some n)` of the value of the owned local `objectId` heading the
owned locals of `OwnedPersistentReady` is a synchronous release of that value
(`ReferenceDecrement.exists_release_of_known`, whose worklist is `LocalsReady.releaseReady`), and
the other owned locals stay `OwnedPersistentReady` with no borrowed local, at every count of its
object and every `n`: the release keeps the heap facts and the persistent locals, and the object
fields past `n` that an exclusive constructor leaves keep their counts, which still cover the
other owned locals (`ReleaseReady.sub`). -/
theorem _root_.CertiLean.Runtime.OwnedPersistentReady.decrementKnown
    {owned borrowed persistent : List FVarId} {state later : CertiLean.Runtime.State}
    {objectId : FVarId} {value : CertiLean.Runtime.Value} {check : Bool} {objects : Nat}
    (ready :
      CertiLean.Runtime.OwnedPersistentReady (objectId :: owned) borrowed persistent state)
    (read : state.read objectId = some value)
    (step :
      CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) state later) :
    CertiLean.Runtime.OwnedPersistentReady owned [] persistent later ∧
      ∃ rest, CertiLean.Runtime.SynchronousRelease [value] state rest later := by
  obtain ⟨rest, release⟩ := step.exists_release_of_known
    (fun _ heap => ready.1.releaseReady List.mem_cons_self (heap ▸ read)) ready.2.1
  have values : (objectId :: owned).filterMap state.read =
      [value] ++ owned.filterMap state.read := by
    simp [read]
  have reads : later.read = state.read := funext release.preserves_read
  have locals : CertiLean.Runtime.LocalsReady later owned := by
    have entry := ready.1
    unfold CertiLean.Runtime.LocalsReady at entry ⊢
    rw [values] at entry
    rw [reads]
    exact (entry.release ready.2.1 (release.append _)).sub fun item => by
      rw [List.count_append]
      exact Nat.le_add_left _ _
  refine ⟨⟨locals, release.preserves_heapBelowNext ready.2.1, release.countedHeap ready.2.2.1,
    release.fieldsBelowNext ready.2.2.2.1, (fun _ member => nomatch member),
    ready.2.2.2.2.2.1.release release,
    ready.2.2.2.2.2.2.of_shapesOf release.shapesOf locals fun address member => .root ?_⟩,
    rest, release⟩
  obtain ⟨local_, inOwned, localRead⟩ := List.mem_filterMap.mp member
  exact List.mem_filterMap.mpr ⟨local_, List.mem_cons_of_mem _ inOwned,
    by rwa [release.preserves_read] at localRead⟩

/--
**The counted simulation of a run on owned locals beside statics (claim level 1).**

Every body `code` with `LocalsRunReady certified program runtime projectionIds primitives
directContext returnType finalHeadroom pointers cells strict headroom owned borrowed code` has a
counted
simulation in `lowered` from `headroom` to `finalHeadroom` at the fact that the owned and
borrowed locals are `Runtime.OwnedPersistentReady owned borrowed []` (no persistent local is
tracked) and the value `staticValue g` of the name `g` of every entry of `pointers` and of
`cells` is persistent (`Runtime.State.Persistent`), whose result relation keeps the counts
(`CountedReturnRecursive`), at every function and execution continuation, root world,
`reserved` blocks, root memory, join environment and source result, when the program is the one
of `certified` (`checkedProgramInput`), `directContext` targets LP64 (`directTarget`), the
emitted function names of `lowered.function` are certified (`functionNames`), the natural
literals of `directContext` fit the target (`compatibility`), the table `pointers` with the
values `staticValue` is placed at the root (`placed`), every call of the name of an entry in
`primitives` leaves the state unchanged and returns its value (`reads`), and no identifier of an
entry is a parameter or variable of `lowered.function` (`notLocal`).
Each step keeps the fact: a projection by `OwnedPersistentReady.projection`, a constructor by
`countedReferenceConstructorLetRecursive` and `OwnedPersistentReady.allocateConstructor`, a
scalar literal by `countedScalarLiteralLetRecursive` and `OwnedPersistentReady.write`, a boxed
scalar by `countedBoxedScalarLetRecursive` and `OwnedPersistentReady.writeOwned`, a switch
by `countedScalarSwitchRecursive` and an `if` by `countedScalarIfRecursive`, which enter the
selected alternative at the same state, an increment by `OwnedPersistentReady.increment` (its
room comes from `CountsFit`), a decrement by `countedDecLocalsRecursive` and
`OwnedPersistentReady.release`, which split the count at run time into the store of `rc - 1` and
the cascade of `lean_dec_ref_cold`, an external contract, an external decrement by
`countedDecCallRecursive`, whose cold release is the same contract, a known-layout decrement by
`countedDecKnownCallRecursiveWith` and `OwnedPersistentReady.decrementKnown`, and a ground read by
`countedGroundReadLetRecursive` and `OwnedPersistentReady.closedRead`, and a once read by
`countedOnceReadLetRecursive` and `OwnedPersistentReady.closedRead`, when every cell of `cells`
is filled at the root with the value of its name (`filled`), at its IR type (`cellsTyped`), every
call of its name returns that value (`cellReads`), and none of its identifiers is a local of
`lowered.function` (`cellsNotLocal`), and a call of a function of the program by
`countedCallLetRecursive`, whose call facts come from the relation `calls` of the node, when no
identifier of a definition of the program is a local of `lowered.function` (`callsNotLocal`). A
persistent value stays persistent: the heap keeps every uncounted object uncounted (`State.Persistent.of_keeps`,
`State.Persistent.release`). It holds for every such program, function, table and code.
-/
theorem LocalsRunReady.countedReturnRecursiveWith
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom : Nat}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    {lowered : ToClight.LoweredFunction}
    {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    {strict : Bool}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed code)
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
    {sourceResult : ExecResult (Runtime.model primitives)}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (notLocal :
      ∀ entry ∈ pointers,
        entry.2 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (cellsTyped : ∀ entry ∈ cells, GeneratedValueType (staticValue entry.1) entry.2.1)
    (filled :
      ∀ entry ∈ cells,
        RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input rootAllocation
          (staticValue entry.1) entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2)
    (cellReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (cellsNotLocal :
      ∀ entry ∈ cells,
        ∀ identifier ∈ [entry.2.2.1, entry.2.2.2.1, entry.2.2.2.2.1, entry.2.2.2.2.2],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (root : Option LexicalRoot := none) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state => CertiLean.Runtime.OwnedPersistentReady owned borrowed [] state ∧
        ∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
          state.Persistent (staticValue name)) code root := by
  have written :
      ∀ {state : CertiLean.Runtime.State} {writtenId : FVarId}
        {value : CertiLean.Runtime.Value},
        (∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
            state.Persistent (staticValue name)) →
          ∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
            (state.write writtenId value).Persistent (staticValue name) :=
    fun statics entry member =>
      (statics entry member).of_keeps fun _ object lookup uncounted => ⟨object, lookup, uncounted⟩
  induction ready generalizing executionContinuation with
  | «return» fvarId ready le =>
      exact LocatedEntryRelation.countedReturnRecursive (root := root) fvarId ready le
  | projection projectionIds_eq certificate composites_eq valueShape objectType source fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursive certificate
          composites_eq functionNames compatibility valueShape objectType
          (fun holds read projection =>
            ⟨holds.1.projection source read projection fresh (fun _ member => nomatch member),
              written holds.2⟩)
          nextRecursive
  | constructor includes directContext_eq setterHeader valueShape reference argumentsShape room
      fresh _ nextRecursive =>
      refine
        LocatedEntryRelation.countedReferenceConstructorLetRecursive (certified := certified)
          includes checkedProgramInput directContext_eq functionNames setterHeader valueShape
          reference room
          (fun {state evaluatedState value} holds evaluation => ?_) nextRecursive
      rw [valueShape] at evaluation
      obtain ⟨values, evaluatedArguments, rfl, rfl⟩ :=
        EvalLet.referenceConstructor_eq reference evaluation
      rw [argumentsShape] at evaluatedArguments
      exact
        ⟨holds.1.allocateConstructor (EvalArgs.filterMap_read evaluatedArguments).symm fresh
            (fun _ member => nomatch member),
          written fun entry member =>
            (holds.2 entry member).of_keeps
              (CertiLean.Runtime.State.allocateConstructor_keepsUncounted holds.1.2.1)⟩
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
      exact ⟨holds.1.write fresh (fun _ member => nomatch member) scalar, written holds.2⟩
  | scalarIf discriminantType route joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarIfRecursive compatibility discriminantType route
          joinPoints (fun alternative member => armsRecursive alternative member)
          fun _ _ _ _ holds _ _ => holds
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
            ⟨holds.1.increment source read
                (fun address object _ _ lookup counted => by
                  have room := fits address object lookup
                  rw [counted] at room
                  exact room)
                step,
              fun entry member => (holds.2 entry member).of_keeps step.keepsUncounted⟩)
          nextRecursive
  | dec decrementRefinement release projectionIds_eq includes objectLayout _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedDecLocalsRecursive (certified := certified)
          decrementRefinement checkedProgramInput release objectLayout
          (by rw [checkedProgramInput]; exact certified.definitionNamesNodup) functionNames
          (fun holds => ⟨holds.1.1, holds.1.2.1⟩)
          (fun holds read =>
            holds.1.2.2.2.2.2.2 _ (.root (List.mem_filterMap.mpr ⟨_, List.mem_cons_self .., read⟩)))
          includes
          (fun holds read release _ _ =>
            ⟨holds.1.release read release,
              fun entry member => (holds.2 entry member).release release⟩)
          nextRecursive
  | decCall decrementRefinement header includes _ nextRecursive =>
      exact
        LocatedEntryRelation.countedDecCallRecursive (certified := certified) (cells := []) includes
          decrementRefinement checkedProgramInput header functionNames
          (fun holds address object read lookup final => by
            obtain ⟨found, references, foundLookup, single⟩ := holds.1.2.2.2.2.2.2 address
              (.root (List.mem_filterMap.mpr ⟨_, List.mem_cons_self .., read⟩))
            obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
            rw [single] at final
            cases final
            exact .inr ⟨single, CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mpr
              (holds.1.1.releaseReady (List.mem_cons_self ..) read)⟩)
          (fun holds read decrement => by
            cases decrement with
            | taggedChecked payload =>
                exact ⟨holds.1.release read (.tail (.tagged payload [] _) (.refl [] _)),
                  fun entry member =>
                    (holds.2 entry member).release (.tail (.tagged payload [] _) (.refl [] _))⟩
            | genericHeap _ release =>
                exact ⟨holds.1.release read release,
                  fun entry member => (holds.2 entry member).release release⟩)
          nextRecursive
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive nextRecursive
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentDecRecursive decrementRefinement
          nextRecursive
  | perm perm _ nextRecursive =>
      exact CountedLocatedRecursiveWith.of_cases
        (fun _ holds => .inl ⟨holds.1.perm perm, holds.2⟩) nextRecursive nextRecursive
  | closedRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution fresh freshBorrowed _ nextRecursive =>
      exact
        LocatedEntryRelation.countedGroundReadLetRecursive
          (statics := ⟨pointers, staticValue⟩) valueShape objectType notCurrent infoRequired
          callMode referenceMode parameters signatureObject identifierResolution
          (notLocal _ member) member placed (reads _ member)
          (fun holds =>
            ⟨(holds.1.closedRead fresh freshBorrowed
                (holds.2 _ (List.mem_append_left _
                  (List.mem_map.mpr ⟨_, member, rfl⟩)))).forgetPersistent,
              written holds.2⟩)
          nextRecursive
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution namesNodup onceMember separated stateOffset fresh
      freshBorrowed _ nextRecursive =>
      exact
        LocatedEntryRelation.countedOnceReadLetRecursive valueShape
          (cellsTyped _ member) surfaceEmission slotLowering
          readName notCurrent infoRequired callMode referenceMode parameters onceResolution
          cellIdentifiers slotResolution cellResolution initResolution (cellsNotLocal _ member)
          namesNodup onceMember separated stateOffset (filled _ member) (cellReads _ member)
          (fun holds =>
            ⟨(holds.1.closedRead fresh freshBorrowed
                (holds.2 _ (List.mem_append_right _
                  (List.mem_map.mpr ⟨_, member, rfl⟩)))).forgetPersistent,
              written holds.2⟩)
          nextRecursive
  | @call _ _ owned declaration _ name arguments argumentIds identifier function info
      functionSurfaceType resultSurfaceType calls _ valueShape argumentsShape _ member
      definitionNamesNodup argumentTypes resultEmission resultTranslation infoRequired callMode
      referenceMode parametersPresent globalEmission identifierResolution functionTypeTranslation
      parameterCount parametersNonempty covers keeps callRun callPersistent fresh notTail _
      parameterTypes nextRecursive =>
      have argumentsNonempty : argumentIds ≠ [] := by
        rintro rfl
        obtain ⟨_, _, parameters_eq⟩ := List.exists_cons_of_ne_nil parametersNonempty
        rw [argumentsShape, parameters_eq] at argumentTypes
        cases argumentTypes
      have called_of :
          ∀ {state finalState : Runtime.State} {values : List Runtime.Value}
            {result : Runtime.Value},
            EvalArgs (Runtime.model primitives) state arguments.toList values →
            primitives.call name values state finalState result →
              values = argumentIds.filterMap state.read ∧
                calls name values state finalState result := by
        intro state finalState values result evaluation called
        have values_eq := EvalArgs.filterMap_read
          (show EvalArgs _ _ (argumentIds.map Arg.fvar) _ from argumentsShape ▸ evaluation)
        refine ⟨values_eq, (covers called).resolve_left fun empty => argumentsNonempty ?_⟩
        have length := evaluation.length_eq
        simp only [empty, argumentsShape, List.length_map] at length
        exact List.eq_nil_of_length_eq_zero length.symm
      have variables : ∀ argument ∈ arguments.toList, argument ≠ .erased := by
        rw [argumentsShape]
        intro argument argumentMember
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp argumentMember
        exact fun erased => nomatch erased
      let callLet : CallLet program directContext lowered.function (fun _ => some function)
          declaration :=
        { name := name, arguments := arguments, value_eq := valueShape, identifier := identifier,
          function := function, functionLookup := rfl, member := member,
          definitionNamesNodup := definitionNamesNodup,
          identifierAbsent := callsNotLocal _ member, argumentTypes := argumentTypes,
          resultSurfaceType := resultSurfaceType, resultEmission := resultEmission,
          resultTranslation := resultTranslation, info := info, infoRequired := infoRequired,
          callMode := callMode, referenceMode := referenceMode,
          parametersPresent := parametersPresent, functionSurfaceType := functionSurfaceType,
          globalEmission := globalEmission, identifierResolution := identifierResolution,
          functionTypeTranslation := functionTypeTranslation, parameterCount := parameterCount,
          parametersNonempty := parametersNonempty }
      exact
        LocatedEntryRelation.countedCallLetRecursive (above := fun _ _ _ => True)
          (fun _ _ => trivial) callLet notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables argumentTypes variables)
          (fun holds typed evaluation called => by
            have parametersTyped := parameterTypes.parametersTyped typed evaluation
            obtain ⟨values_eq, called⟩ := called_of evaluation called
            subst values_eq
            have counted := holds.1.countedArguments
            rw [List.filterMap_append] at counted
            exact ⟨fun fvarId => congrFun (keeps called).1 fvarId,
              (callRun called parametersTyped counted.left).above⟩)
          (fun holds fits evaluation => by
            rw [valueShape] at evaluation
            obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
            obtain ⟨values_eq, called⟩ := called_of argumentsEvaluation called
            subst values_eq
            exact ⟨holds.1.call keeps called fresh fits,
              written fun entry entryMember =>
                callPersistent called holds.1.2.1 (holds.2 entry entryMember)⟩)
          nextRecursive
  | boxedScalar directContext_eq boxHeader literalRefinement valueShape fit objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader literalRefinement
          valueShape fit objectType
          (fun holds evaluation => by
            obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
            exact ⟨holds.1.writeOwned fresh (fun _ member => nomatch member) nofun,
              written holds.2⟩)
          nextRecursive
  | decKnown decrementRefinement header includes fit _ nextRecursive =>
      exact
        LocatedEntryRelation.countedOfTrueStep
          (LocatedEntryRelation.countedDecKnownCallRecursiveWith (certified := certified) includes
            decrementRefinement checkedProgramInput header directTarget functionNames fit
            (fun holds read => holds.1.1.releaseReady List.mem_cons_self read)
            (fun holds read decrement => by
              obtain ⟨ready, _, release⟩ := holds.1.decrementKnown read decrement
              exact ⟨ready, fun entry member => (holds.2 entry member).release release⟩)
            (extra := fun _ _ _ => True)
            (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
            (by unfold KeepsErase; intros; trivial) (by unfold KeepsFree; intros; trivial)
            (by unfold KeepsPreserveTarget; intros; trivial) (fun freed => nomatch freed))
          nextRecursive

/--
**The counted simulation of a run on owned locals (claim level 1).**

`LocalsRunReady.countedReturnRecursiveWith` at the empty table of statics: every body `code` with
`LocalsRunReady certified program runtime projectionIds primitives directContext returnType
finalHeadroom [] [] strict headroom owned borrowed code` has a counted simulation in `lowered` from
`headroom` to `finalHeadroom` at the fact `Runtime.OwnedLocalsReady owned borrowed`
(`OwnedPersistentReady.of_ownedLocalsReady`), whose result relation keeps the counts
(`CountedReturnRecursive`), at every function and execution continuation, root world, `reserved`
blocks, root memory, join environment and source result, when the program is the one of
`certified` (`checkedProgramInput`), `directContext` targets LP64 (`directTarget`), the emitted
function names of `lowered.function` are certified (`functionNames`) and the natural literals of
`directContext` fit the target (`compatibility`) and no identifier of a definition of the program
is a parameter or variable of `lowered.function` (`callsNotLocal`). The empty table is placed in
every memory
(`StaticValues.placed_nil`). It holds for every such program, function and code.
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
    {strict : Bool}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom [] [] strict headroom owned borrowed code)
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
    {sourceResult : ExecResult (Runtime.model primitives)}
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (CertiLean.Runtime.OwnedLocalsReady owned borrowed) code :=
  have recursive := ready.countedReturnRecursiveWith checkedProgramInput directTarget
    functionNames compatibility (executionContinuation := executionContinuation)
    (staticValue := fun _ => .tagged 0) (StaticValues.placed_nil _ _ _ _ _)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member) callsNotLocal
  CountedLocatedRecursiveWith.of_cases
    (fun _ holds =>
      .inl ⟨CertiLean.Runtime.OwnedPersistentReady.of_ownedLocalsReady holds,
        fun _ member => by simp at member⟩)
    recursive recursive


/-! ## Owned locals at the entry of a heap image -/

namespace HeapImage

/-- The number of times the object fields of the image name the object `index`. -/
def fieldRefs (image : HeapImage) (index : Nat) : Nat :=
  (image.map fun object =>
    (object.objectFields.map ImageValue.source).count (.heap index)).sum

/-- The allocations of an image add its objects to the frontier. -/
theorem next_sourceFrom :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State),
      (sourceFrom state image).next = state.next + image.length
  | [], _ => rfl
  | _ :: rest, state => by
      rw [sourceFrom, next_sourceFrom rest, List.length_cons]
      show state.next + 1 + rest.length = state.next + (rest.length + 1)
      exact (Nat.add_right_comm _ _ _).trans (Nat.add_assoc _ _ _)

/-- The allocations of an image add the references of its object fields to `heapRefs`. -/
theorem heapRefs_sourceFrom :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State) (address : Nat),
      (sourceFrom state image).heapRefs address =
        state.heapRefs address + image.fieldRefs address
  | [], _, _ => rfl
  | object :: rest, state, address => by
      rw [sourceFrom, heapRefs_sourceFrom rest, CertiLean.Runtime.State.heapRefs_allocate]
      simp only [fieldRefs, List.map_cons, List.sum_cons, Nat.add_assoc]
      rfl

/--
The allocations of an image whose objects are well-formed after the `state.next` objects of
`state` keep a heap that is allocated exactly below its frontier and whose objects are
constructors of single-threaded count 1 naming only objects below the frontier.
-/
theorem sourceFrom_invariant :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State),
      WellFormedFrom state.next image →
      (∀ address, address < state.next ↔ (state.heap address).isSome) →
      (∀ address object, state.heap address = some object →
        object.header.references = .singleThreaded 1 ∧
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes ∧
            ∀ target, CertiLean.Runtime.Value.heap target ∈ objectFields →
              target < state.next) →
      (∀ address, address < (sourceFrom state image).next ↔
        ((sourceFrom state image).heap address).isSome) ∧
      (∀ address object, (sourceFrom state image).heap address = some object →
        object.header.references = .singleThreaded 1 ∧
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes ∧
            ∀ target, CertiLean.Runtime.Value.heap target ∈ objectFields →
              target < (sourceFrom state image).next)
  | [], _, _, allocated, objects => ⟨allocated, objects⟩
  | object :: rest, state, wellFormed, allocated, objects => by
      refine sourceFrom_invariant rest _ wellFormed.2 (fun address => ?_)
        (fun address found lookup => ?_)
      · change address < state.next + 1 ↔
          ((state.heap.insert state.next _) address).isSome
        by_cases same : address = state.next
        · subst same
          rw [CertiLean.Runtime.Heap.insert_self]
          exact iff_of_true (Nat.lt_succ_self _) rfl
        · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same, ← allocated]
          exact ⟨fun below => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ below) same,
            Nat.lt_succ_of_lt⟩
      · change (state.heap.insert state.next _) address = some found at lookup
        change found.header.references = .singleThreaded 1 ∧
          ∃ objectFields usizeFields scalarBytes,
            found.payload = .constructor objectFields usizeFields scalarBytes ∧
            ∀ target, CertiLean.Runtime.Value.heap target ∈ objectFields →
              target < state.next + 1
        by_cases same : address = state.next
        · subst same
          rw [CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
          subst lookup
          refine ⟨rfl, _, _, _, rfl, fun target member => ?_⟩
          obtain ⟨value, field, source⟩ := List.mem_map.mp member
          cases value with
          | tagged => cases source
          | ref index =>
              cases source
              exact Nat.lt_succ_of_lt (wellFormed.1.2.2.1 _ field)
        · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at lookup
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
            ∀ target, CertiLean.Runtime.Value.heap target ∈ objectFields →
              target < image.length) := by
  have next : image.source.next = image.length := by
    rw [source, next_sourceFrom]
    exact Nat.zero_add _
  have invariant :=
    sourceFrom_invariant image CertiLean.Runtime.State.empty wellFormed
      (fun address => iff_of_false (Nat.not_lt_zero address) (by simp [
        CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty]))
      (fun address object lookup => by
        simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup)
  rw [← source, next] at invariant
  exact invariant

/--
**The release invariant of a heap image.** A worklist of values whose heap objects are objects of
a well-formed image is `ReleaseReady` on the source heap of the image when every object is named
at most once by the worklist and the object fields of the image together (`once`): the objects
then form a forest whose roots the worklist names, all of count 1.
-/
theorem source_releaseReady {image : HeapImage} {worklist : List CertiLean.Runtime.Value}
    (wellFormed : image.WellFormed)
    (roots : ∀ address, CertiLean.Runtime.Value.heap address ∈ worklist →
      address < image.length)
    (once : ∀ address, worklist.count (.heap address) + image.fieldRefs address ≤ 1) :
    CertiLean.Runtime.ReleaseReady image.source worklist := by
  obtain ⟨allocated, objects⟩ := source_invariant wellFormed
  refine CertiLean.Runtime.ReleaseReady.of_allocated
    (fun address member => (allocated address).mp (roots address member))
    (fun lookup named => ?_) (fun address object lookup => ?_)
  · obtain ⟨_, _, _, _, payload, below⟩ := objects _ _ lookup
    rw [payload] at named
    simp only [CertiLean.Runtime.Payload.refsTo] at named
    exact (allocated _).mp (below _ (List.count_pos_iff.mp named))
  · obtain ⟨single, objectFields, usizeFields, scalarBytes, payload, _⟩ :=
      objects address object lookup
    refine .inr ⟨1, single, .inl ⟨objectFields, usizeFields, scalarBytes, payload⟩, ?_⟩
    rw [source, heapRefs_sourceFrom]
    exact Nat.zero_add _ ▸ once address

/--
**The arguments at the entry of a heap image.** On a state with the heap and frontier of the
source heap of a well-formed image, values `arguments` are `Runtime.ArgumentsReady` when every
heap object they name is an object of the image and every object is named at most once by the
arguments and the object fields of the image together: arguments that share no object, all of
count 1.
-/
theorem argumentsReady {image : HeapImage} {state : CertiLean.Runtime.State}
    {arguments : List CertiLean.Runtime.Value} (wellFormed : image.WellFormed)
    (heap_eq : state.heap = image.source.heap) (next_eq : state.next = image.source.next)
    (roots : ∀ address, CertiLean.Runtime.Value.heap address ∈ arguments →
      address < image.length)
    (once : ∀ address, arguments.count (.heap address) + image.fieldRefs address ≤ 1) :
    CertiLean.Runtime.ArgumentsReady arguments state := by
  obtain ⟨allocated, objects⟩ := source_invariant wellFormed
  have next : image.source.next = image.length := by
    rw [source, next_sourceFrom]
    exact Nat.zero_add _
  refine CertiLean.Runtime.ArgumentsReady.of_heap_eq (state := image.source)
    ⟨source_releaseReady wellFormed roots once,
    fun address object lookup => ?_, fun address object lookup => ?_,
    fun lookup named => ?_⟩ heap_eq next_eq
  · rw [next]
    exact (allocated address).mpr (by rw [lookup]; rfl)
  · exact ⟨1, (objects address object lookup).1⟩
  · obtain ⟨_, _, _, _, payload, below⟩ := objects _ _ lookup
    rw [payload] at named
    simp only [CertiLean.Runtime.Payload.refsTo] at named
    rw [next]
    exact below _ (List.count_pos_iff.mp named)

end HeapImage

/--
**Parameters after binding.** Binding parameters with distinct names `params` to values
`arguments` reads the arguments back from the parameters in order, keeps the heap and the
allocation frontier, and keeps every local whose name is no parameter's.
-/
theorem _root_.CertiLean.Runtime.State.filterMap_read_of_bindParams
    {primitives : CertiLean.Runtime.Primitives} :
    ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
      {state bound : CertiLean.Runtime.State},
      (params.map fun param => param.fvarId.name).Nodup →
        bindParams (CertiLean.Runtime.model primitives) params arguments state =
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
            simp [CertiLean.Runtime.model, CertiLean.Runtime.State.read_write]
          refine ⟨?_, heap, next, fun fvarId distinct => ?_⟩
          · rw [List.map_cons, List.filterMap_cons_some head, restRead]
          · rw [others fvarId
              (fun other member => distinct other (List.mem_cons_of_mem _ member))]
            exact CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
              (Ne.symm (distinct param List.mem_cons_self))

/--
**Owned parameters after binding.** Binding parameters with distinct names `params` to values
`arguments` that are `Runtime.ArgumentsReady` on `state` gives `OwnedLocalsReady` of all the
parameters, with no borrowed local: the entry fact of `LocalsRunReady.countedReturnRecursive`.
The fact is about counts: a parameter marked borrowed in `params` is in its owned list too.
-/
theorem _root_.CertiLean.Runtime.OwnedLocalsReady.of_bindParams
    {primitives : CertiLean.Runtime.Primitives} {params : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state bound : CertiLean.Runtime.State}
    (nodup : (params.map fun param => param.fvarId.name).Nodup)
    (binding :
      bindParams (CertiLean.Runtime.model primitives) params arguments state = some bound)
    (entry : CertiLean.Runtime.ArgumentsReady arguments state) :
    CertiLean.Runtime.OwnedLocalsReady (params.map Param.fvarId) [] bound := by
  obtain ⟨read, heap, next, _⟩ :=
    CertiLean.Runtime.State.filterMap_read_of_bindParams nodup binding
  apply CertiLean.Runtime.OwnedLocalsReady.of_arguments
  rw [read]
  exact entry.of_heap_eq heap next


/--
**The call of a generated function whose body is a counted run on its parameters (claim level
(1)).** When the body of `callee` is a `LocalsRunReady` run from `headroom` to `finalHeadroom` on
the owned locals of all its parameters, with no borrowed local, it has a `CountedClightCallReturn`
from `headroom` to `finalHeadroom` on every run from a caller state whose arguments are
`Runtime.ArgumentsReady`, when the parameters have distinct names, the arguments their
types, and no identifier of a definition of the program is a local of the function
(`callsNotLocal`). The entry fact `Runtime.OwnedLocalsReady` is `OwnedLocalsReady.of_bindParams`, the body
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
    {strict : Bool}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom [] [] strict headroom
        (callee.declaration.params.toList.map Param.fvarId) [] callee.code)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (entry : CertiLean.Runtime.ArgumentsReady arguments state)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst) :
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
    (CountedClightCallReturn.of_countedReturnRecursive callee
      (fun _ _ _ _ _ =>
        ready.countedReturnRecursive checkedProgramInput directTarget callee.functionNames
          (Simulation.programNatLiteralTargetCompatibilityAtDeclaration certified
            directContext_eq rfl) callsNotLocal)
      bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (CertiLean.Runtime.OwnedLocalsReady.of_bindParams nodup bound
        (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl))
      execution).allArguments (bindParams_length_eq_of_some bound) callee.parameters_length

end CertiLean.CompCert.V318.Concrete.Runtime
