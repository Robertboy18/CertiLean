/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Heap.Call
import LeanCodegen.Simulation.Concrete.Data.ProjLetFact

/-!
# Counted simulations that keep the counts to the return

`CountedFramedLocatedRecursive` (`Heap/Counted.lean`) carries the count premise `CountsReady` from
the entry of a body to each of its steps, but its result relation `ResultRelation`
keeps only `AllocationStateRelation` after the return. `CountedLocatedRecursiveWith … resultRelation
headroom fact code` (`Heap/Counted.lean`) has its premises at every result relation
`resultRelation`. This module adds a result relation that keeps the counts and further steps at
every result relation:

* `CountedResultRelation … finalHeadroom`: `ResultRelation` on returns, with
  `CountsReady finalHeadroom` between the returned source state and the final memory in the final
  world. `CountedReturnRecursive … headroom finalHeadroom fact code` is
  `CountedLocatedRecursiveWith` at the framed form of this relation;
* the steps, at every result relation, besides `countedIncRecursive`, `countedDecRecursive` and
  `countedCheckedDecRecursive` of `Heap/Counted.lean`: `countedIncRecursive_zero` (the
  increment at headroom 0, for every count; `framedIncRecursive_zero` is its framed instance),
  `countedPersistentIncRecursive` and `countedPersistentDecRecursive` (the persistent steps of
  `Heap/Counted.lean` for counted simulations), `countedDecSharedRecursive`
  and `countedCheckedDecSharedRecursive` (the non-final `dec` steps with no floor, when the object
  that `x` reads has a single-threaded count above `1` at every state of the fact), and
  `countedProjectionLetRecursive` (`let y := x.i`, whose source step keeps the heap and whose
  target call keeps every existing block), `countedScalarLiteralLetRecursive` (`let x := literal`
  of an unboxed scalar literal, whose target step assigns the destination local, whose block holds
  no heap object: `CountsReady.assignLocation`), and `countedScalarSwitchRecursive` (a `cases` on a
  `uint8_t` local by the general switch route, whose dispatch enters the selected alternative at the
  same world, memory and source state), and `countedScalarIfRecursive` (an optimized two-arm
  scalar `cases` lowered to a Clight `if`, `scalarIfSimulation`, likewise);
* `countedReturnRecursive`: `return x` at headroom `headroom` and every final headroom below it.
  The return frees only the blocks of the callee's locals, and no heap object lies in one of them
  (`CountsReady.freeLocals`);
* `CountedClightCallReturn.of_countedReturnRecursive`,
  `CountedClightCallRun.of_countedReturnRecursive`: the internal call of a generated callee whose
  body has a `CountedReturnRecursive` simulation is a `CountedClightCallReturn` at the top level
  and a `CountedClightCallRun` from every caller frame, with no condition on the kinds of the
  objects of the caller's heap. The first is `GeneratedCallee.returning_of_bodyRecursiveWith`
  (`Call/Callee.lean`) at the counts after the return.

All results are operational refinement statements (claim level (1)).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.OwnershipIncrement
open LeanCodegen.EmitC.OwnershipIncrementExecution
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-! ## Counts after the return -/

/--
Freeing the blocks of the local environment `targetLocals` keeps `CountsReady headroom` in the
same world. The relation to the source state avoids the local blocks (`LocalBlock targetLocals`),
so no heap object lies in a freed block, and `Memory.State.freeList` keeps every other block.
-/
theorem CountsReady.freeLocals
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory freed : Memory.State}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids (LocalBlock targetLocals) allocation source memory)
    (freeLocals :
      (clightModel program runtime).freeLocals
        ((clightModel program runtime).blocksOfLocals targetLocals) memory freed) :
    CountsReady headroom allocation source freed := by
  have freedEquation :
      memory.freeList (blocksOfLocals program.composites targetLocals) = some freed :=
    freeLocals
  exact counts.of_agreesAt relation (BlockAllocation.Extends.refl _) fun address _ lookup =>
    Memory.State.freeList_agreesAt_of_blocks_ne
      (fun _ member equal =>
        relation.heapBlock_not_reserved lookup
          (by rw [equal]; exact localBlock_of_mem_blocksOfLocals member))
      freedEquation

/--
An assignment to the block of a local of `targetLocals` keeps `CountsReady headroom` in the same
world, for a later source state `later` with the same heap: the relation to `later` avoids the
local blocks (`LocalBlock targetLocals`), so no heap object lies in the assigned block, and the
assignment, at every offset and bitfield, keeps every other block and every access right.
-/
theorem CountsReady.assign
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source later : Runtime.State}
    {memory assigned : Memory.State}
    {identifier : Clight.Ident}
    {block : Block}
    {type localType : Clight.CType}
    {value : (clightModel program runtime).Value}
    {offset : (clightModel program runtime).Offset}
    {bitfield : (clightModel program runtime).Bitfield}
    (counts : CountsReady headroom allocation source memory)
    (heap_eq : later.heap = source.heap)
    (laterRelation :
      AllocationStateRelation ids (LocalBlock targetLocals) allocation later assigned)
    (lookup : targetLocals identifier = some (block, localType))
    (assignment :
      Memory.assign program.composites type memory block offset bitfield value assigned) :
    CountsReady headroom allocation later assigned := by
  intro address object laterLookup
  have lookupSource := laterLookup
  rw [heap_eq] at lookupSource
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := counts address object lookupSource
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.heapBlock_not_reserved laterLookup
      (by rw [equal]; exact ⟨identifier, localType, lookup⟩)
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← (Memory.assignLocation_agreesAt_of_ne different assignment).load]
    exact count
  · rw [Memory.validAccess_assignLocation assignment]
    exact writable

/--
`CountsReady.assign` at the zero offset and the full bitfield: an assignment to the block of a
local of `targetLocals` keeps `CountsReady headroom` in the same world, for a later source state
`later` with the same heap.
-/
theorem CountsReady.assignLocation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source later : Runtime.State}
    {memory assigned : Memory.State}
    {identifier : Clight.Ident}
    {block : Block}
    {type : Clight.CType}
    {value : (clightModel program runtime).Value}
    (counts : CountsReady headroom allocation source memory)
    (heap_eq : later.heap = source.heap)
    (laterRelation :
      AllocationStateRelation ids (LocalBlock targetLocals) allocation later assigned)
    (lookup : targetLocals identifier = some (block, type))
    (assignment :
      Memory.assign program.composites type memory block
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
        value assigned) :
    CountsReady headroom allocation later assigned :=
  counts.assign heap_eq laterRelation lookup assignment

/--
`CountedResultRelation program runtime primitives projectionIds returnContinuation targetLocals
rootAllocation headroom`: `ResultRelation` on returns, with the counts. A returned source
value and state are related to a Clight `returning` state exactly when its continuation is
`returnContinuation` and some world extending `rootAllocation` relates the source state to the final
memory by `AllocationStateRelation` and `CountsReady headroom`, and the source value to the returned C
value. No other pair is related.
-/
def CountedResultRelation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (returnContinuation : ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (headroom : Nat) :
    ExecResult (Runtime.model primitives) → ClightSemantics.State (clightModel program runtime) →
      Prop
  | .returned sourceValue sourceState, .returning targetValue continuation finalMemory =>
      continuation = returnContinuation ∧
        ∃ finalAllocation,
          rootAllocation.Extends finalAllocation ∧
            AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation sourceState
              finalMemory ∧
            CountsReady headroom finalAllocation sourceState finalMemory ∧
            finalAllocation.ValueRelation sourceValue targetValue
  | _, _ => False

/--
`CountedReturnRecursive … reserved rootMemory returnType sourceJoins sourceResult headroom
finalHeadroom fact code` is `CountedLocatedRecursiveWith` at the result relation
`FramedResultRelation reserved rootMemory returnType (CountedResultRelation … finalHeadroom)`:
from `CountsReady headroom` and `fact` at the entry, a return ends with the reserved blocks of
`rootMemory` kept, a returned value of the generated type `returnType`, and `AllocationStateRelation`,
`CountsReady finalHeadroom` and the value relation in a world extending `rootAllocation`.
-/
abbrev CountedReturnRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (returnType : Expr)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (headroom finalHeadroom : Nat)
    (fact : Runtime.State → Prop)
    (code : Code .impure) : Prop :=
  CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
    sourceJoins sourceResult
    (FramedResultRelation reserved rootMemory returnType
      (CountedResultRelation program runtime primitives projectionIds
        executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
    headroom fact code

namespace LocatedEntryRelation

/--
`countedIncRecursive` at headroom 0, at every result relation `resultRelation`, whose count premise
`CountsReady 0` asks no room (`RefCount.Encodes.incrementFits_zero`): a nonpersistent increment
`inc x n c false` by any `n ≤ LEAN_RC_INC_MAX` extends a counted simulation of its continuation
`next` at headroom 0 and the fact `nextFact` to one of `inc x n c false; next` at headroom 0 and the
fact `fact`, for every count of the object, when every source increment by `n` of the value of `x`
from a state satisfying `fact` reaches a state satisfying `nextFact` (`transport`). No room is
asked: on a count without room for `n` the source increment gives `RefCount.stuck` and the word
enters the drop band, which encodes it, so `CountsReady 0` holds after the call
(`exists_incrementStep`, `CountsReady.increment_zero`). The other premises are those of
`countedIncRecursive`.
-/
theorem countedIncRecursive_zero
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
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {fact nextFact : Runtime.State → Prop}
    (small : count ≤ 0x10000)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          LeanCodegen.Runtime.Increment value count check false source later → nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation 0 nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation 0 fact
      (.inc objectId count check false next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨sourceValue, laterState, valueRead, incrementStep, nextExecution⟩ :=
    (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp sourceExecution
  have step :
      LeanCodegen.Runtime.Increment sourceValue count check false sourceState
        laterState :=
    incrementStep
  obtain ⟨_, childLocated, laterZero, laterTyped, callFrame, _, extend⟩ :=
    exists_incrementStep (certified := certified)
      (executionContinuation := executionContinuation) includes checkedProgramInput header
      directTarget functionNames small located counts sourceTyped valueRead step
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterZero (transport holds valueRead step) laterTyped rootExtension
      (rootFrame.trans (callFrame reserved allocationAvoids)) nextExecution
  exact extend child

/--
`countedIncRecursive` at headroom 0, at the framed result relation, whose count premise `CountsReady 0` asks no room
(`RefCount.Encodes.incrementFits_zero`): a nonpersistent increment `inc x n c false` by any
`n ≤ LEAN_RC_INC_MAX` extends a counted framed simulation of its continuation `next` at headroom 0
and the fact `nextFact` to one of `inc x n c false; next` at headroom 0 and the fact `fact`, for
every count of the object, when every source increment by `n` of the value of `x` from a state
satisfying `fact` reaches a state satisfying `nextFact` (`transport`). No room is asked: on a count
without room for `n` the source increment gives `RefCount.stuck` and the word enters the drop band,
which encodes it, so `CountsReady 0` holds after the call (`exists_incrementStep`,
`CountsReady.increment_zero`). The other premises are those of `countedIncRecursive`; the proof
is `countedIncRecursive_zero` at the framed result relation.
-/
theorem framedIncRecursive_zero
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
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {fact nextFact : Runtime.State → Prop}
    (small : count ≤ 0x10000)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          LeanCodegen.Runtime.Increment value count check false source later → nextFact later)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult 0 nextFact next) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult 0 fact
      (.inc objectId count check false next) :=
  countedIncRecursive_zero (certified := certified) includes checkedProgramInput header
    directTarget functionNames small transport nextRecursive

/--
`countedDecRecursive` with no floor: a nonpersistent single decrement `dec x 1 false false none`,
emitted as `lean_dec_ref(x)`, extends a counted simulation of its continuation `next` at
`headroom` and the fact `nextFact` to one of `dec x 1 false false none; next` at `headroom` and
the fact `fact`, at every result relation, when at every state with `fact` the heap object that
`x` reads has a single-threaded count above `1` (`shared`) and every non-final source decrement of
the value of `x` from a state with `fact` reaches a state with `nextFact` (`transport`). The
floor of `countedDecRecursive` is `1` at `x` and `0` elsewhere.
-/
theorem countedDecSharedRecursive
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
    (shared :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object references,
            source.heap address = some object ∧
              object.header.references = .singleThreaded references ∧ 1 < references)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          LeanCodegen.Runtime.DecrementNonfinal value false false none source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 false false none next) :=
  countedDecRecursive (certified := certified)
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
        simpa using shared holds read
      · simp [equal] at positive)
    transport nextRecursive

/--
`countedCheckedDecRecursive` with no floor: a nonpersistent single decrement
`dec x 1 true false none`, emitted as `lean_dec(x)`, extends a counted simulation of its
continuation `next` at `headroom` and the fact `nextFact` to one of `dec x 1 true false none; next`
at `headroom` and the fact `fact`, at every result relation, on the concrete model whose runtime
includes the adapted `lean_is_scalar` (`IsScalarRuntimeLayer.extend base`), under the `shared` and
`transport` premises of `countedDecSharedRecursive` for `lean_dec`.
-/
theorem countedCheckedDecSharedRecursive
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
    (shared :
      ∀ {source : Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object references,
            source.heap address = some object ∧
              object.header.references = .singleThreaded references ∧ 1 < references)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          LeanCodegen.Runtime.DecrementNonfinal value true false none source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
        ids.projection directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
        headroom nextFact next) :
    CountedLocatedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
      ids.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      headroom fact (.dec objectId 1 true false none next) :=
  countedCheckedDecRecursive (certified := certified)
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
        simpa using shared holds read
      · simp [equal] at positive)
    transport nextRecursive

/--
`persistentIncRecursive` for counted simulations, at every result relation `resultRelation`: a
persistent increment `inc x n c true` extends a counted simulation of `next` at `headroom` and
`fact` to one of `inc x n c true; next` at the same headroom and fact, since the source state and
the target memory do not change.
-/
theorem countedPersistentIncRecursive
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
    {fact : Runtime.State → Prop}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom fact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.inc objectId count check true next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, step, nextExecution⟩ :=
    (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain rfl := LeanCodegen.Runtime.model_persistent_increment_state_eq primitives step
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved
      (located.afterPersistent (.inl ⟨objectId, count, check, rfl⟩)) counts holds sourceTyped
      rootExtension rootFrame nextExecution
  exact ⟨child.persistentIncrement valueRead step⟩

/--
`persistentDecRecursive` for counted simulations, at every result relation `resultRelation`: a
persistent decrement `dec x n c true k` extends a counted simulation of `next` at `headroom` and
`fact` to one of `dec x n c true k; next` at the same headroom and fact, when the source decrement
is the concrete reference decrement (`decrementRefinement`), since the source state and the target
memory do not change.
-/
theorem countedPersistentDecRecursive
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
    {fact : Runtime.State → Prop}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom fact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId count check true objects next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, step, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain rfl := decrementRefinement.persistent_state_eq step
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved
      (located.afterPersistent (.inr ⟨objectId, count, check, objects, rfl⟩)) counts holds
      sourceTyped rootExtension rootFrame nextExecution
  exact ⟨child.persistentDecrement valueRead step⟩

/--
`projectionLetFactRecursive` with the frame, at every result relation `resultRelation`: a
`let y := x.i` (`oproj`) whose result type is an object type extends a counted simulation of its
continuation `next` at `headroom` and the fact `nextFact` to one of the `let` at the same headroom
and the fact `fact`, at the projection identifiers of the generated-main inline header, when
`transport` gives `nextFact` after the projection and the write of `y` from `fact` before it. The
call of `lean_ctor_get` keeps every existing block and the assignment writes the destination local,
whose block is not reserved; the counts carry over by `LetCallOutcome.countsReady`.
`certificate`, `composites_eq`, `functionNames` and `compatibility` are the premises of
`projectionLetFactRecursive`.
-/
theorem countedProjectionLetRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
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
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source : Runtime.State} {object result : Runtime.Value},
        fact source → source.read objectId = some object →
          LeanCodegen.Runtime.ObjectProjection index object source source result →
          nextFact (source.write declaration.fvarId result))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  exact projectionLetSimulation certificate composites_eq functionNames compatibility valueShape
    objectType located sourceTyped sourceExecution
    fun outcome sourceRead projection _ preservation childLocated childTyped nextExecution =>
      nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
        (outcome.countsReady preservation counts rfl) (transport holds sourceRead projection)
        childTyped (rootExtension.trans outcome.allocationExtension)
        ((rootFrame.trans
            (preservation.preservesReservedBlocks fun block member =>
              rootFrame.validBlock (reservedValid block member))).assignLocation
          (assignedMemory := outcome.finalMemory)
          (localsUnreserved outcome.destinationLookup) outcome.assignment)
        nextExecution

/--
`LocatedRecursiveWith.scalarLet` (`StraightLine.lean`) for the counted simulations, at every result
relation `resultRelation`: a `let` of an unboxed scalar literal extends a counted simulation of its
continuation `next` at `headroom` and the fact `nextFact` to one of the `let` at `headroom` and
the fact `fact`, when every evaluation of the `let` from a state with `fact`, followed by the
write of `x`, reaches a state with `nextFact` (`transport`). The source step keeps the state and
the target step assigns the literal to the destination local, whose block holds no heap object,
so the counts carry over (`CountsReady.assignLocation`). `literalRefinement` states that every
literal step of the primitive set is a step of the concrete literal relation.
-/
theorem countedScalarLiteralLetRecursive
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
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
    (environment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_literal valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have childHolds := transport holds valueStep
  have literalStep := valueStep
  rw [valueShape] at literalStep
  have concrete :=
    literalRefinement _ _ _ _ (EvalLet.literal_inv literalStep)
  have sourceResult_eq :
      evaluatedState = sourceState ∧
        value = scalarLiteralSourceValue literal := by
    cases scalarLiteral <;> cases concrete <;> exact ⟨rfl, rfl⟩
  obtain ⟨evaluatedState_eq, value_eq⟩ := sourceResult_eq
  subst evaluatedState
  subst value
  obtain ⟨edge⟩ :=
    environment.scalarLiteralEdge program runtime primitives
      projectionIds located scalarLiteral valueShape valueStep notTail
      literalRefinement
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have literalReady : LiteralTypeReady declaration.type literal :=
    CodeReady.letDecl_literalType lexicalEntry.ready valueShape
  have childTyped :
      SourceStateTyped directContext
        (sourceState.write declaration.fvarId
          (scalarLiteralSourceValue literal)) :=
    sourceTyped.afterLet
      ⟨edge.destination.destinationSurfaceType,
        edge.destination.typeEmission,
        edge.destination.localEmission⟩
      (by rw [valueShape]; cases scalarLiteral <;> exact literalReady)
      literalRefinement valueStep
  have childFrame :
      rootMemory.PreservesReservedBlocks reserved
        edge.execution.targetExecution.finalMemory :=
    rootFrame.assignLocation
      (localsUnreserved edge.execution.targetExecution.destinationLookup)
      edge.execution.targetExecution.assignment
  have childCounts :
      CountsReady headroom allocation
        (sourceState.write declaration.fvarId (scalarLiteralSourceValue literal))
        edge.execution.targetExecution.finalMemory :=
    counts.assignLocation (by rw [LeanCodegen.Runtime.State.write_heap])
      edge.execution.targetExecution.finalRelation.runtime
      edge.execution.targetExecution.destinationLookup
      edge.execution.targetExecution.assignment
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved edge.child childCounts
      childHolds childTyped rootExtension childFrame nextExecution
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail
        edge.execution.lowering.prefixEmission
        child.simulation.emission)
      edge.execution.lowering.statementLowering
      (edge.execution.targetSteps
        (functionEntry := Clight1FunctionEntry program runtime)
        lowered.function
        (.sequence
          (Clight.Statement.sourceSeq
            (child.simulation.clightStatements ++ []))
          executionContinuation))
      (by simp [scalarLiteralClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
**The counted switch on a byte (claim level 1).**

`framedScalarSwitchRecursive` (`Call/Framed.lean`) for the counted simulations: a `cases` on a
`uint8_t` local that takes the general switch route has a counted simulation at headroom
`headroom` and fact `fact`, at every result relation, when every alternative emits no join points
and has a counted simulation at the same headroom, fact and result relation under every execution
continuation with the same call continuation. The dispatch `scalarSwitchSimulation` enters the
selected alternative at the same world, memory and source state, so `CountsReady headroom` and
`fact` carry over unchanged.
-/
theorem countedScalarSwitchRecursive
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
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    (route : caseAlternativesUseSwitch alternatives = true)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
    (joinPoints :
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints directContext alternative.getCode = .ok [])
    (arms :
      ∀ alternative ∈ alternatives,
        ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation armContinuation targetLocals rootAllocation reserved
            rootMemory sourceJoins sourceResult resultRelation headroom fact
            alternative.getCode) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  exact
    scalarSwitchSimulation
      (functionEntry := Clight1FunctionEntry program runtime)
      (executionContinuation := executionContinuation)
      located route discriminantLookup uint8 sourceTyped sourceExecution
      (by
        intro armLoweringState armContinuation armTail tag armCode selection
          armJoins armLocated armExecution armReturn
        obtain ⟨alternative, membership, code_eq⟩ := selectAlt?_mem selection
        subst code_eq
        have armTail_eq : armTail = [] := by
          obtain ⟨surfaceJoins, initialState, finalState, emission, lowering⟩ := armJoins
          have surfaceJoins_eq : surfaceJoins = [] :=
            Except.ok.inj (emission.symm.trans (joinPoints alternative membership))
          subst surfaceJoins_eq
          rw [ToClight.lowerStatements] at lowering
          exact
            (congrArg Prod.fst
              (Except.ok.inj
                (show Except.ok ([], initialState) = _ from lowering))).symm
        subst armTail_eq
        exact
          arms alternative membership armContinuation armReturn reservedValid rootAvoids
            rootBelow localsUnreserved armLocated counts holds sourceTyped rootExtension
            rootFrame armExecution)

/--
`LocatedRecursiveWith.scalarIf` (`Cases/If.lean`) for the counted simulations, at every result
relation `resultRelation`: a `cases` block on a discriminant of LCNF type `UInt8` whose alternatives
the emitter lowers to a C `if` (`caseAlternativesUseSwitch alternatives = false`) has a counted
simulation at `headroom` and `fact` when every arm emits no nested join point and has one at the
same headroom, fact and continuations (`scalarIfSimulation`). The dispatch enters the selected arm
at the same world, memory and source state, so `CountsReady headroom` and `fact` carry over.
-/
theorem countedScalarIfRecursive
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
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory sourceJoins sourceResult resultRelation headroom fact alt.getCode) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame execution
  obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
  exact scalarIfSimulation shape compatibility discriminantType armsJoins located sourceTyped
    execution fun alt mem _ armLocated armExecution =>
      armsRecursive alt mem reservedValid rootAvoids rootBelow localsUnreserved armLocated
        counts holds sourceTyped rootExtension rootFrame armExecution

end LocatedEntryRelation

namespace AllocationEntryRelation

/--
`returnLeafResourcesOf` at the result relation `CountedResultRelation … headroom`: the concrete
resources of a terminal return when `CountsReady headroom` holds at the entry. The return reads one
generated local, casts it to the generated function-result type and frees every automatic local
block; the counts carry over (`CountsReady.freeLocals`).
-/
theorem countedReturnLeafResources
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {functionEntry :
      ClightSemantics.FunctionEntry (clightModel program runtime)}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {fvarId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    {headroom : Nat}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        lowered.function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.return fvarId))
    (counts : CountsReady headroom allocation sourceState targetMemory)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceRead : sourceState.read fvarId = some sourceValue) :
    Nonempty
      (ReturnLeafResources
        (CountedResultRelation program runtime primitives projectionIds
          continuation.callContinuation targetLocals rootAllocation headroom)
        directContext LP64ClightContext.context loweringState functionEntry
        lowered continuation targetLocals targetTemps targetMemory sourceJoins
        sourceState fvarId sourceValue) :=
  entry.returnLeafResourcesOf sourceTyped sourceRead fun cleanup valueRelated =>
    ⟨rfl, allocation, rootExtension, cleanup.state,
      counts.freeLocals entry.invariant.state.runtime cleanup.freeLocals, valueRelated⟩

end AllocationEntryRelation

namespace LocatedEntryRelation

/-- A `return` of a local with the representation of `returnType` (`ReturnReady`) has a counted
simulation at headroom `headroom`, every final headroom `finalHeadroom ≤ headroom` and every fact,
under every execution continuation (`CountedReturnRecursive`). The return frees only the blocks of
the callee's locals, so the reserved blocks are kept and, as no heap object lies in a local block,
the counts of the entry are those after the return (`countedReturnLeafResources`); the returned
value has the generated type `returnType`. -/
theorem countedReturnRecursive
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
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    {fact : Runtime.State → Prop}
    (fvarId : FVarId)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult headroom finalHeadroom fact
      (.return fvarId) := by
  intro _ _ _ localsUnreserved loweringState targetTemps allocation targetMemory sourceState located
    counts _ sourceTyped rootExtension rootFrame sourceExecution
  obtain ⟨sourceValue, sourceRead, rfl⟩ :=
    (Exec.return_iff _ _ _ _ _).mp sourceExecution
  rcases
      located.entry.countedReturnLeafResources (primitives := primitives)
        (functionEntry := Clight1FunctionEntry program runtime)
        (continuation := executionContinuation) (counts.mono le) sourceTyped rootExtension
        sourceRead with
    ⟨resources⟩
  have frame :
      rootMemory.PreservesReservedBlocks reserved resources.targetMemory :=
    rootFrame.freeList (ranges := blocksOfLocals program.composites targetLocals)
      (memory := targetMemory) (freed := resources.targetMemory)
      (fun range member => by
        obtain ⟨_, _, lookup⟩ := localBlock_of_mem_blocksOfLocals member
        exact localsUnreserved lookup)
      resources.freeLocals
  have typed : GeneratedValueType sourceValue returnType := by
    obtain ⟨localType, _, lookup, localEmission, returnEmission⟩ := ready
    obtain ⟨sourceType, sourceLookup, sourceValueTyped⟩ := sourceTyped sourceRead
    rw [lookup] at sourceLookup
    cases sourceLookup
    exact sourceValueTyped.ofSameEmission (returnEmission.trans localEmission.symm)
  exact
    ⟨ReturnLeafResources.recursive
      (resultRelation :=
        FramedResultRelation reserved rootMemory returnType
          (CountedResultRelation program runtime primitives
            projectionIds executionContinuation.callContinuation targetLocals rootAllocation
            finalHeadroom))
      { resources with
        resultRelated := ⟨resources.resultRelated, fun _ _ _ returning => by
          cases returning
          exact frame, fun _ _ returned => by
          cases returned
          exact typed⟩ }
      []⟩

end LocatedEntryRelation

/-! ## Counted calls without conditions on object kinds -/

/--
**The top-level call of a generated function whose body keeps the counts to the return (claim
level (1)).**

Let `callee` be a generated function whose body `callee.code` has a counted simulation called with
`stop` from `headroom` to `finalHeadroom` and the fact `fact` (`CountedReturnRecursive`), for every
entry locals allocated by the function entry of `callee.lowered.function`, root world, `reserved`
blocks and root memory, of the source run to `.returned result bodyState`, with returned values of
the declaration's result type. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has a `CountedClightCallReturn` from `headroom` to
`finalHeadroom` from `state` to `Source.Model.leave state bodyState` with `result`, which has the
generated type `callee.declaration.type`. The heap of the caller can hold objects of every kind:
the counts of the caller's memory reach the callee's entry, as the function entry preserves every
existing block and binding the parameters keeps the heap (`CountsReady.of_bindParams`), and the
counts after the return are those of the body's result relation, as leaving the frame keeps the
heap. It is `GeneratedCallee.returning_of_bodyRecursiveWith` at the entry premise
`CountsReady headroom` and the counts `CountsReady finalHeadroom` after the return.
-/
theorem CountedClightCallReturn.of_countedReturnRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          CountedReturnRecursive program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
            headroom finalHeadroom fact callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues relation counts =>
    callee.returning_of_bodyRecursiveWith
      (final := fun finalAllocation finalMemory =>
        CountsReady finalHeadroom finalAllocation (Source.Model.leave state bodyState) finalMemory)
      recursive
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨rfl, finalAllocation, extension, finalRelation, finalCounts, valueRelated⟩ :=
              resultRelated
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
                fun address object lookup => finalCounts address object lookup, valueRelated⟩
        | _ => cases resultRelated)
      bound typed entryFact execution reserved allocation memory argumentValues relation
      fun _ _ => counts.of_bindParams relation bound

/--
**The internal call of a generated function whose body keeps the counts to the return (claim
level (1)).** The `CountedClightCallRun` of `CountedClightCallReturn.of_countedReturnRecursive`,
by `CountedClightCallReturn.callRun`.
-/
theorem CountedClightCallRun.of_countedReturnRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          CountedReturnRecursive program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
            headroom finalHeadroom fact callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  (CountedClightCallReturn.of_countedReturnRecursive callee recursive bound typed entryFact
    execution).callRun

end LeanCodegen.CompCert.V318.Concrete.Runtime
