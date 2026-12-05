/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Data.Release
import LeanCodegen.Simulation.Concrete.Heap.Run

/-!
# The counted final release of a constructor whose fields stay alive

`countedDecRecursive` (`Heap/Run.lean`) is the non-final `lean_dec_ref(x)`: it needs a floor
`0 < floor x` below the count of `x`. This module states the final one, at count 1, as a counted
step at every result relation, with no floor:

* `LocatedEntryRelation.countedDecReleaseRecursive`: a nonpersistent single decrement
  `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, where at every state with the fact
  `fact` the value of `x` is a constructor of single-threaded count 1 whose object fields the
  source release keeps alive (each tagged, an uncounted object, or a single-threaded object whose
  count is above the number of times the fields name it), extends a counted simulation of its
  continuation. The source release erases the object and decrements its heap fields; the target
  runs `lean_dec_ref`, whose `lean_dec_ref_cold` drops the fields and frees the block
  (`exists_finalDecRefStep`). The release writes only counts of heap objects and frees the
  object's block, so it keeps every reserved block of the caller.
* `LocatedEntryRelation.countedCheckedDecReleaseRecursive`: the same for the checked
  `dec x 1 true false none`, emitted as `lean_dec(x)`, where `x` may also be tagged; on a tagged
  value the target runs the scalar path of `lean_dec` and the source state is unchanged
  (`exists_finalDecStep`).

The release of a field whose count reaches zero (the cascade of `lean_del_core` over its
worklist) is not covered. All results are operational refinement statements (claim level (1)).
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

namespace LocatedEntryRelation

/--
The final counterpart of `countedDecRecursive`, at every result relation `resultRelation`: a
nonpersistent single decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, extends a
counted simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of
`dec x 1 false false none; next` at `headroom` and the fact `fact`, when at every state with
`fact` the value of `x` is a constructor at `address` of single-threaded count 1 whose object
fields the source release keeps alive (`cascade`), and every source release of that value from a
state with `fact` reaches a state with `nextFact` (`transport`). The runtime includes the
reference-count layer (`includes`); the other premises are those of `countedDecRecursive`. The
step is `exists_finalDecRefStep`.
-/
theorem countedDecReleaseRecursive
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
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (cascade :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object objectFields usizeFields scalarBytes,
            source.heap address = some object ∧
              object.header.references = .singleThreaded 1 ∧
              object.payload = .constructor objectFields usizeFields scalarBytes ∧
              LeanCodegen.Runtime.KeptFields source objectFields)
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
  obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload, kept⟩ :=
    cascade holds valueRead
  obtain ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, _, extend⟩ :=
    exists_finalDecRefStep (certified := certified)
      (executionContinuation := executionContinuation) decrementRefinement
      checkedProgramInput release includes objectLayout namesNodup functionNames located
      counts (CountsAbove.zero sourceState) sourceTyped valueRead decrementStep lookup single
      payload kept
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterCounts (transport holds valueRead synchronous) laterTyped
      (rootExtension.trans extension)
      (rootFrame.trans
        (callFrame reserved
          (fun block member => rootFrame.validBlock (reservedValid block member))
          allocationAvoids))
      nextExecution
  exact extend child

/--
The checked counterpart of `countedDecReleaseRecursive`, at every result relation
`resultRelation`, on the concrete model whose runtime includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.extend base`) and the reference-count layer (`includes`): a nonpersistent
single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`, extends a counted
simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of
`dec x 1 true false none; next` at `headroom` and the fact `fact`. At every state with `fact`
the value of `x` is either tagged, and then the state has `nextFact` (`taggedTransport`), or a
constructor at `address` of single-threaded count 1 whose object fields the source release keeps
alive (`cascade`), and then every source release of it reaches a state with `nextFact`
(`transport`). The other premises are those of `countedDecReleaseRecursive`. The step is
`exists_finalDecStep`.
-/
theorem countedCheckedDecReleaseRecursive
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
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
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
    (cascade :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object objectFields usizeFields scalarBytes,
            source.heap address = some object ∧
              object.header.references = .singleThreaded 1 ∧
              object.payload = .constructor objectFields usizeFields scalarBytes ∧
              LeanCodegen.Runtime.KeptFields source objectFields)
    (taggedTransport :
      ∀ {source : Runtime.State} {payload : Nat},
        fact source → source.read objectId = some (.tagged payload) → nextFact source)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          LeanCodegen.Runtime.SynchronousRelease [.heap address] source [] later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives ids.projection
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom
        nextFact next) :
    CountedLocatedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives ids.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 true false none next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨heapFields, cascadeValue, laterHolds⟩ :
      ∃ heapFields : Nat,
        (∀ address, value = .heap address →
          ∃ object objectFields usizeFields scalarBytes,
            sourceState.heap address = some object ∧
              object.header.references = .singleThreaded 1 ∧
              object.payload = .constructor objectFields usizeFields scalarBytes ∧
              LeanCodegen.Runtime.KeptFields sourceState objectFields ∧
              LeanCodegen.Runtime.heapCount objectFields ≤ heapFields) ∧
          nextFact laterState := by
    cases decrementRefinement.decrement decrementStep with
    | taggedChecked payload =>
      exact ⟨0, (fun _ equal => by cases equal), taggedTransport holds valueRead⟩
    | genericHeap _ synchronous =>
      obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload, kept⟩ :=
        cascade holds valueRead
      exact
        ⟨LeanCodegen.Runtime.heapCount objectFields,
          (fun _ equal => by
            cases equal
            exact ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload, kept,
              Nat.le_refl _⟩),
          transport holds valueRead synchronous⟩
  obtain ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, _, extend⟩ :=
    exists_finalDecStep (certified := certified)
      (executionContinuation := executionContinuation) (floor := fun _ => 0)
      decrementRefinement checkedProgramInput release includes objectLayout namesNodup
      functionNames located counts (CountsAbove.zero sourceState) sourceTyped valueRead
      decrementStep cascadeValue
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterCounts laterHolds laterTyped (rootExtension.trans extension)
      (rootFrame.trans
        (callFrame reserved
          (fun block member => rootFrame.validBlock (reservedValid block member))
          allocationAvoids))
      nextExecution
  exact extend child

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
