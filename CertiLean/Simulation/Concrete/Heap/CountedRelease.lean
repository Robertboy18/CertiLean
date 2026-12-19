/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Data.Release
import CertiLean.Simulation.Concrete.Data.DecExternalCalls
import CertiLean.Simulation.Concrete.Data.ReleaseMpz
import CertiLean.Simulation.Concrete.Heap.Run

/-!
# The counted final release of a constructor whose fields stay alive or of a big number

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
  `dec x 1 true false none`, emitted as `lean_dec(x)`, where `x` may also be tagged and the
  constructor may have any count; on a tagged value the target runs the scalar path of `lean_dec`
  and the source state is unchanged (`exists_finalDecStep`).
* `LocatedEntryRelation.countedCheckedDecFreeableRecursiveWith`: the checked decrement split at
  run time, under one further entry premise `extra` that count writes, releases and target-only
  activity keep: at every entry an object of a final count (single-threaded or thread-shared 1)
  that `x` reads is one that the final `lean_dec` frees (`Freeable`: a constructor whose object
  fields stay alive, or a big number whose block has the header of a big number); the source
  decrement gives the object. At a single-threaded count above 1 the step is the store of `rc - 1`
  (`exists_nonfinalDecStep`); at 1, on an uncounted object, whose count 0 makes `lean_dec_ref`
  return at once, on a stuck object, which `lean_dec_ref_cold` keeps, and at a thread-shared count
  above 1, whose count word `lean_dec_ref_cold` raises by one, it is `exists_finalDecStep`; the
  count word excludes a count 0.
  `countedCheckedDecReleaseRecursive` is its instance at `extra = True`.
* `LocatedEntryRelation.countedCheckedDecMpzRecursiveWith`: its instance for a local that reads
  only big numbers, at an `extra` that ties the source heap to a headed ghost (`MpzGhost.headed`,
  Data/ReleaseMpz.lean), whose tie gives the header of the block of each big number.

The release of a field whose count reaches zero (the cascade of `lean_del_core` over its
worklist) is not covered. All results are operational refinement statements (claim level (1)).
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
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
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
              CertiLean.Runtime.KeptFields source objectFields)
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
      (.dec objectId 1 false false none next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨address, rfl, synchronous⟩ :
      ∃ address, value = .heap address ∧
        CertiLean.Runtime.SynchronousRelease [.heap address] sourceState [] laterState := by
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

/-- A checked decrement can use the inline release chain or the internal
`lean_dec` of an unsigned conversion with an external heap helper. -/
inductive _root_.CertiLean.CompCert.V318.Concrete.Runtime.DecRef.CheckedRoute
    (program : CheckedProgram) (header : Program.HeaderBoundary)
    (ids : CtorReleaseHeaderClight.Identifiers) : ProjectionHeaderClight.Identifiers → Type where
  | internal (release : GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
      LP64ClightContext.context header ids)
      (layout : program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout) :
      CheckedRoute program header ids ids.projection
  | external {projectionIds : ProjectionHeaderClight.Identifiers}
      (site : DecRef.CheckedSite program ids) (helper : DecRef.ExternalHeader program ids) :
      CheckedRoute program header ids projectionIds

/-- Recursive simulation of a single drop for either checked implementation.
The continuation is shared, including the source release and reserved-block frame. -/
theorem countedCheckedDecFreeableRecursiveOver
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
    (heapCase :
      ∀ {reservedBlocks : Block → Prop} {allocation : BlockAllocation}
        {source : Runtime.State} {memory : Memory.State} {address : SourceAddress}
        {object : Runtime.HeapObject},
        AllocationStateRelation projectionIds reservedBlocks allocation source memory →
          fact source → extra allocation source memory →
            source.read objectId = some (.heap address) → source.heap address = some object →
              object.header.references.Final →
                ∃ heapFields, Freeable allocation source memory heapFields address object)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
        (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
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
  have laterHolds := transport holds valueRead (decrementRefinement.decrement decrementStep)
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  by_cases shared :
      ∃ address object references, value = .heap address ∧
        sourceState.heap address = some object ∧
          object.header.references = .singleThreaded references ∧ 1 < references
  · obtain ⟨address, object, references, rfl, lookup, single, above⟩ := shared
    have countsAbove :
        CountsAbove (fun y => if y.name = objectId.name then 1 else 0) sourceState := by
      intro fvarId other positive read
      by_cases equal : fvarId.name = objectId.name
      · obtain rfl : fvarId = objectId := by
          cases fvarId
          cases objectId
          cases equal
          rfl
        obtain rfl : other = address :=
          CertiLean.Runtime.Value.heap.inj (Option.some.inj (read.symm.trans valueRead))
        exact ⟨object, references, lookup, single, by simpa using above⟩
      · simp [equal] at positive
    cases route
    case' internal release objectLayout =>
      obtain ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, keeps, extend⟩ :=
        exists_nonfinalDecStep (certified := certified)
          (executionContinuation := executionContinuation)
          (floor := fun y => if y.name = objectId.name then 1 else 0) decrementRefinement
          checkedProgramInput release objectLayout namesNodup functionNames (by simp) located
          counts countsAbove sourceTyped valueRead decrementStep
    case' external site helper =>
      obtain ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, keeps, extend⟩ :=
        exists_nonfinalDecStepWith (lowered := lowered)
          (executionContinuation := executionContinuation)
          (floor := fun y => if y.name = objectId.name then 1 else 0)
          decrementRefinement site
          (fun valid count above written =>
            helper.shared (IsScalarRuntimeLayer.includes_extend base) includes
              valid count above written)
          namesNodup functionNames (by simp) located counts countsAbove sourceTyped
          valueRead decrementStep
    all_goals
      obtain ⟨child⟩ :=
        nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
          laterCounts laterHolds (keeps extra extraDecrement extraPreserve extraHolds) laterTyped
          (rootExtension.trans extension)
          (rootFrame.trans
            (callFrame reserved
              (fun block member => rootFrame.validBlock (reservedValid block member))
              allocationAvoids))
          nextExecution
      exact extend child
  · obtain ⟨heapFields, cascadeValue⟩ :
        ∃ heapFields : Nat, ∀ address, value = .heap address →
          ∃ object,
            sourceState.heap address = some object ∧
              (((object.header.references = .uncounted ∨ object.header.references = .stuck) ∨
                  ∃ references, object.header.references = .multiThreaded (references + 2)) ∨
                object.header.references.Final ∧
                  Freeable allocation sourceState targetMemory heapFields address object) := by
      by_cases isHeap : ∃ address, value = .heap address
      · obtain ⟨address, rfl⟩ := isHeap
        obtain ⟨object, lookup⟩ : ∃ object, sourceState.heap address = some object := by
          cases decrementRefinement.decrement decrementStep with
          | genericHeap _ synchronous =>
              cases synchronous with
              | tail step _ =>
                  cases step with
                  | uncounted found _ | nonfinal found _ | final found _ _ => exact ⟨_, found⟩
        obtain kept | ⟨references, kind⟩ :
            (object.header.references = .uncounted ∨ object.header.references = .stuck) ∨
              ∃ references,
                object.header.references = .singleThreaded references ∨
                  object.header.references = .multiThreaded references := by
          cases object.header.references with
          | uncounted => exact .inl (.inl rfl)
          | stuck => exact .inl (.inr rfl)
          | singleThreaded references => exact .inr ⟨references, .inl rfl⟩
          | multiThreaded references => exact .inr ⟨references, .inr rfl⟩
        · exact ⟨0, fun _ equal => by
            cases equal
            exact ⟨object, lookup, .inl (.inl kept)⟩⟩
        have positive : references ≠ 0 := by
          rintro rfl
          obtain ⟨_, _, encodes⟩ := (counts address object lookup).1
          rcases kind with single | multi
          · rw [single] at encodes
            exact Nat.lt_irrefl 0 encodes.1
          · rw [multi] at encodes
            exact Nat.lt_irrefl 0 encodes.1
        rcases Nat.lt_or_ge 1 references with above | atMost
        · rcases kind with single | multi
          · exact absurd ⟨address, object, references, rfl, lookup, single, above⟩ shared
          · obtain ⟨count, rfl⟩ : ∃ count, references = count + 2 := ⟨references - 2, by omega⟩
            exact ⟨0, fun _ equal => by
              cases equal
              exact ⟨object, lookup, .inl (.inr ⟨count, multi⟩)⟩⟩
        obtain rfl : references = 1 := by omega
        have final : object.header.references.Final := by
          rcases kind with single | multi
          · rw [single]
            exact .singleThreaded
          · rw [multi]
            exact .multiThreaded
        obtain ⟨heapFields, freeable⟩ :=
          heapCase located.entry.invariant.state.runtime holds extraHolds valueRead lookup final
        exact ⟨heapFields, fun _ equal => by
          cases equal
          exact ⟨object, lookup, .inr ⟨final, freeable⟩⟩⟩
      · exact ⟨0, fun address equal => absurd ⟨address, equal⟩ isHeap⟩
    cases route
    case' internal release objectLayout =>
      obtain ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, keeps, extend⟩ :=
        exists_finalDecStep (certified := certified)
          (executionContinuation := executionContinuation) (floor := fun _ => 0)
          decrementRefinement checkedProgramInput release includes objectLayout namesNodup
          functionNames located counts (CountsAbove.zero sourceState) sourceTyped valueRead
          decrementStep cascadeValue
    case' external site helper =>
      obtain ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, keeps, extend⟩ :=
        exists_finalDecStepWith (lowered := lowered)
          (executionContinuation := executionContinuation) (floor := fun _ => 0)
          decrementRefinement site
          (fun valid count =>
            helper.retained (IsScalarRuntimeLayer.includes_extend base) includes
              valid count (by decide))
          (fun locals temps {_ _ _ _} valid count cold nonzero frontier drop =>
            helper.released (IsScalarRuntimeLayer.includes_extend base) includes
              valid count cold nonzero frontier drop locals temps)
          namesNodup functionNames located counts (CountsAbove.zero sourceState)
          sourceTyped valueRead decrementStep cascadeValue
    all_goals
      obtain ⟨child⟩ :=
        nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
          laterCounts laterHolds
          (keeps extra extraDecrement extraRelease extraPreserve extraHolds) laterTyped
          (rootExtension.trans extension)
          (rootFrame.trans
            (callFrame reserved
              (fun block member => rootFrame.validBlock (reservedValid block member))
              allocationAvoids))
          nextExecution
      exact extend child

/--
**The checked decrement of the counted route, split at run time, with one further entry premise
`extra`.** A nonpersistent single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`,
extends a simulation of its continuation `next` under the entry premises `CountsReady headroom`,
`nextFact` and `extra` to one of the `dec` under `CountsReady headroom`, `fact` and `extra`, at
every result relation, on the concrete model whose runtime includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.extend base`) and the reference-count layer (`includes`). At every entry
with `fact` and `extra`, an object of a final count (`RefCount.Final`: single-threaded or
thread-shared 1) that `x` reads is one that the final `lean_dec` frees (`heapCase`, `Freeable`: a
constructor whose object fields the source release keeps alive, or a big number whose block has
the header of a big number). No other count needs a premise: the source decrement of a heap value
looks its object up, and its count word (`CountsReady`) excludes a count 0 of either kind;
every source decrement of the value of `x` from a state with `fact` reaches a state with
`nextFact` (`transport`); and `extra` is kept by count writes (`KeepsDecrement`), by the erasure
of a heap object with the free of its block (`KeepsRelease`) and by target-only activity that
preserves every existing block (`KeepsPreserveTarget`). The count of the object decides the branch
in each state: at a single-threaded count above 1 it is the store of `rc - 1`
(`exists_nonfinalDecStep`); on a tagged value, on an uncounted or stuck object, at a thread-shared
count above 1 and at count 1 it is `exists_finalDecStep`. The other premises
are those of `countedCheckedDecReleaseRecursive`. It holds for every program, function and
continuation.
-/
theorem countedCheckedDecFreeableRecursiveWith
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
    (heapCase :
      ∀ {reservedBlocks : Block → Prop} {allocation : BlockAllocation}
        {source : Runtime.State} {memory : Memory.State} {address : SourceAddress}
        {object : Runtime.HeapObject},
        AllocationStateRelation ids.projection reservedBlocks allocation source memory →
          fact source → extra allocation source memory →
            source.read objectId = some (.heap address) → source.heap address = some object →
              object.header.references.Final →
                ∃ heapFields, Freeable allocation source memory heapFields address object)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
        (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId 1 true false none next)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  exact countedCheckedDecFreeableRecursiveOver (certified := certified)
    decrementRefinement checkedProgramInput (.internal release objectLayout) includes namesNodup
    functionNames heapCase transport extraDecrement extraRelease extraPreserve nextRecursive

/--
**The checked decrement of a big number on the counted route.**
`countedCheckedDecFreeableRecursiveWith` where every heap object that `x` reads at a state with
`fact` is a big number (`bigCells`) and the further entry premise `extra` ties the source heap to
the headed ghost of `ghost` (`ties`, `MpzGhost.headed`): the tie gives the header of the block of
every big number of the source heap (`MpzGhost.Ties.mpzHeader`), so an object of a final count
that `x` reads is `Freeable`. `MpzTied ghost.headed entry`, the tie of the contract route at the
headed ghost of a framed ghost, is such an `extra` (`ties := fun tied => tied.2`), and it is kept
by count writes, releases and target-only activity (`MpzGhost.Framed.keepsDecrement`,
`MpzGhost.Framed.keepsRelease`, `MpzGhost.Framed.keepsPreserveTarget` of `ghost.headed`). It holds
for every program, function, continuation and result relation.
-/
theorem countedCheckedDecMpzRecursiveWith
    {ghost : MpzGhost}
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
    (ties :
      ∀ {allocation : BlockAllocation} {source : Runtime.State} {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (bigCells :
      ∀ {source : Runtime.State} {address : SourceAddress} {object : Runtime.HeapObject},
        fact source → source.read objectId = some (.heap address) →
          source.heap address = some object → ∃ value, object.payload = .mpz value)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
        (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId 1 true false none next)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedCheckedDecFreeableRecursiveWith (certified := certified) decrementRefinement
    checkedProgramInput release includes objectLayout namesNodup functionNames
    (fun relation holds extraHolds read lookup _ => by
      obtain ⟨value, payload⟩ := bigCells holds read lookup
      exact ⟨0, .inr ⟨⟨value, payload⟩,
        (ties extraHolds).mpzHeader (relation.heapAddressBelow lookup) lookup payload⟩⟩)
    transport extraDecrement extraRelease extraPreserve nextRecursive

/--
The checked counterpart of `countedDecReleaseRecursive`, at every result relation
`resultRelation`, on the concrete model whose runtime includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.extend base`) and the reference-count layer (`includes`): a nonpersistent
single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`, extends a counted
simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of
`dec x 1 true false none; next` at `headroom` and the fact `fact`. At every state with `fact`
the value of `x` is either tagged, and then the state has `nextFact` (`taggedTransport`), or a
constructor at `address`, of any count, whose object fields the source release keeps alive
(`cascade`), and then every source release of it reaches a state with `nextFact`
(`transport`). The other premises are those of `countedDecReleaseRecursive`. It is
`countedCheckedDecFreeableRecursiveWith` at the further entry premise `True`
(`countedOfTrueStep`).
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
    (cascade :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object objectFields usizeFields scalarBytes,
            source.heap address = some object ∧
              object.payload = .constructor objectFields usizeFields scalarBytes ∧
              CertiLean.Runtime.KeptFields source objectFields)
    (taggedTransport :
      ∀ {source : Runtime.State} {payload : Nat},
        fact source → source.read objectId = some (.tagged payload) → nextFact source)
    (transport :
      ∀ {source later : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          CertiLean.Runtime.SynchronousRelease [.heap address] source [] later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives ids.projection
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom
        nextFact next) :
    CountedLocatedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives ids.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 true false none next) :=
  countedOfTrueStep
    (countedCheckedDecFreeableRecursiveWith (certified := certified) decrementRefinement
      checkedProgramInput release includes objectLayout namesNodup functionNames
      (extra := fun _ _ _ => True)
      (fun _ holds _ read found _ => by
        obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, payload, kept⟩ :=
          cascade holds read
        obtain rfl := Option.some.inj (found.symm.trans lookup)
        exact ⟨CertiLean.Runtime.heapCount objectFields,
          .inl ⟨objectFields, usizeFields, scalarBytes, payload, kept, Nat.le_refl _⟩⟩)
      (fun holds read decrement => by
        cases decrement with
        | taggedChecked => exact taggedTransport holds read
        | genericHeap _ synchronous => exact transport holds read synchronous)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial))
    nextRecursive

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
