/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Boundary

/-!
# Counted calls

`ClightCallRun` relates the caller state at the call and the state after the return by
`AllocationStateRelation` only. A callee can change the counts of caller objects (it can store an
argument in a new object, or release it), so the count facts `CountsReady` of the caller are not
carried through a call by `ClightCallRun`. This module adds them at both ends:

* `CountedClightCallRun`: a `ClightCallRun` from `CountsReady headroom` at the call to
  `CountsReady finalHeadroom` after the return;
* `CountedClightCallRun.mono`: a weaker result predicate, more headroom at the call, less after
  the return;
* `CountedClightCallReturn`: the top-level form, a call with the continuation `stop` that steps
  to a returning state; it gives `CountedClightCallRun` (`CountedClightCallReturn.callRun`) and
  the returning state at every call continuation (`CountedClightCallReturn.returning`);
* `ReadyCallRun … ready function …`: a `ClightCallRun` from the callers whose world, source state
  and memory also satisfy `ready`, with no fact after the return; every `ClightCallRun` is one at
  every premise (`ClightCallRun.readyCallRun`), and every `ClightCallRunBetween pre post` one at
  `pre` (`ClightCallRunBetween.readyCallRun`);
* `EntryCountedCallRun`: `ReadyCallRun` at the counts `CountsReady headroom`; every `ClightCallRun`
  is one at every headroom (`ClightCallRun.entryCountedCallRun`);
* `EntryCountedCallRun.counted_of_constructors`: when the final heap holds only constructors whose
  counts have room for `finalHeadroom`, every `EntryCountedCallRun` at `headroom` is a
  `CountedClightCallRun` from `headroom`, and every `ClightCallRun` one from every headroom
  (`ClightCallRun.counted_of_constructors`);
* `CountedClightCallRun.heapBoundary`: if the call is a shape step in the source, a counted call
  that starts in the caller's `HeapBoundary` returns to the caller in the `HeapBoundary` at
  `finalHeadroom`.

All results are operational refinement statements (claim level (1)).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (HeapBoundary HeapInvariant ShapeContext ShapeStep)

/--
`CountedClightCallRun program runtime projectionIds function resultTyped headroom finalHeadroom
arguments state finalState result` is `ClightCallRun` with count facts at both ends. Take any set
`reserved` of caller blocks, world `allocation` and memory `memory` such that `AllocationStateRelation` and
`CountsReady headroom` hold between `state` and `memory`, every `reserved` block is valid in
`memory`, and the argument values are related to `arguments` and fixed by the cast to the
parameter types of `function`. Then for every caller frame, the call of `function` steps back to
the caller's frame with the result in the temporary. It ends in a memory `finalMemory` that keeps
the contents and permissions of the `reserved` blocks, in a world extending `allocation`, with
`AllocationStateRelation` and `CountsReady finalHeadroom` between `finalState` and `finalMemory`. The
result value is related to `result`, and `result` satisfies `resultTyped`: `ClightCallRunBetween`
from `CountsReady headroom` to `CountsReady finalHeadroom`.
-/
def CountedClightCallRun
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (headroom finalHeadroom : Nat)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ClightCallRunBetween (CountsReady headroom) (CountsReady finalHeadroom) program runtime
    projectionIds function resultTyped arguments state finalState result

/-- A `CountedClightCallRun` also holds with a weaker result predicate, more headroom at the call
and less headroom after the return (`ClightCallRunBetween.mono`). -/
theorem CountedClightCallRun.mono
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : Runtime.Value → Prop} {headroom finalHeadroom larger smaller : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (weaken : resultTyped result → weaker result)
    (entry : headroom ≤ larger) (final : smaller ≤ finalHeadroom)
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result) :
    CountedClightCallRun program runtime projectionIds function weaker larger smaller arguments
      state finalState result :=
  ClightCallRunBetween.mono weaken (·.mono entry) (·.mono final) run

/--
`CountedClightCallReturn program runtime projectionIds function resultTyped headroom finalHeadroom
arguments state finalState result` is the top-level form of `CountedClightCallRun`: under the same
premises at the call, the call of `function` with the continuation `stop` steps to a state that
returns the result value to `stop`, with the same conclusions on the final memory and world.
Rebasing onto a caller frame gives `CountedClightCallRun` (`CountedClightCallReturn.callRun`), and
onto every call continuation the returning state of `Source.Claim.clightRun`
(`CountedClightCallReturn.returning`). Claim level (1).
-/
def CountedClightCallReturn
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (headroom finalHeadroom : Nat)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    AllocationStateRelation projectionIds reserved allocation state memory →
    CountsReady headroom allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues .stop memory)
        traces (.returning resultValue .stop finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      CountsReady finalHeadroom finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- **A top-level counted call returns to every caller frame (claim level (1)).** A
`CountedClightCallReturn` is a `CountedClightCallRun`, by `ClightSemantics.Steps.callReturn`. -/
theorem CountedClightCallReturn.callRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallReturn program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result) :
    CountedClightCallRun program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation counts valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, finalCounts, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues relation counts valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, _,
    steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
    frame, finalRelation, finalCounts, valueRelated, typed⟩

/-- **A top-level counted call returns at every call continuation (claim level (1)).** Under the
premises of `CountedClightCallReturn` at the call, the call of `function` with a call continuation
`continuation` (`stop` or a caller frame) steps to a state that returns the result value to
`continuation.callContinuation`, which is the returning state of `Source.Claim.clightRun`, with a
result value related to `result` in a world extending `allocation`. -/
theorem CountedClightCallReturn.returning
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallReturn program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    (call : continuation.IsCall)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counts : CountsReady headroom allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues continuation memory)
        traces (.returning resultValue continuation.callContinuation finalMemory) ∧
      allocation.Extends finalAllocation ∧
      finalAllocation.ValueRelation result resultValue := by
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, -, -,
      valueRelated, -⟩ :=
    run reserved allocation memory argumentValues relation counts valid related casted
  refine ⟨resultValue, finalMemory, finalAllocation, traces, ?_, extension, valueRelated⟩
  rw [ClightSemantics.Continuation.callContinuation_of_isCall call]
  exact steps.rebase call

/--
`ReadyCallRun program runtime projectionIds ready function resultTyped arguments state finalState
result`: `ClightCallRun` from the callers whose world, source state `state` and memory also satisfy
`ready`, with no fact after the return. For every set `reserved` of caller blocks, world
`allocation` and memory `memory` with `AllocationStateRelation` between `state` and `memory` in
`allocation` avoiding `reserved` and `ready allocation state memory`, every `reserved` block valid
in `memory`, argument values related to `arguments` in `allocation` and fixed by the cast to the
parameter type of `function` at their position, and every caller frame, the call of `function`
steps from the calling state to the caller's frame with the result in the temporary, in a memory
`finalMemory` with the contents and permissions of every `reserved` block of `memory`, related to
`finalState` in a world extending `allocation`, with the result value related to `result` in that
world, and `result` satisfies `resultTyped`.
-/
def ReadyCallRun
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (ready : BlockAllocation → Runtime.State → Memory.State → Prop)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    AllocationStateRelation projectionIds reserved allocation state memory →
    ready allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/-- A `ClightCallRunBetween pre post` is a `ReadyCallRun` at the premise `pre`: the same run without
the fact `post` after the return. -/
theorem ClightCallRunBetween.readyCallRun
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      ClightCallRunBetween pre post program runtime projectionIds function resultTyped arguments
        state finalState result) :
    ReadyCallRun program runtime projectionIds pre function resultTyped arguments state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, -, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
    valueRelated, typed⟩

/-- A `ClightCallRun` is a `ReadyCallRun` at every premise: it ignores the premise. -/
theorem ClightCallRun.readyCallRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (ready : BlockAllocation → Runtime.State → Memory.State → Prop)
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
        result) :
    ReadyCallRun program runtime projectionIds ready function resultTyped arguments state
      finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation temporary
      relation _ =>
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation

/--
`EntryCountedCallRun program runtime projectionIds function resultTyped headroom arguments state
finalState result` is `ReadyCallRun` at the premise `CountsReady headroom`: `ClightCallRun` from the
callers whose memory also has the counts of `state` with room for `headroom` more increments (the
`relation` and `counts` fields of a `HeapBoundary` give both premises), with no count facts after
the return.
-/
abbrev EntryCountedCallRun
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (headroom : Nat)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ReadyCallRun program runtime projectionIds (CountsReady headroom) function resultTyped arguments
    state finalState result

/-- A `ClightCallRun` is an `EntryCountedCallRun` at every headroom: `ClightCallRun.readyCallRun`
at `CountsReady headroom`. -/
theorem ClightCallRun.entryCountedCallRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (headroom : Nat)
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
        result) :
    EntryCountedCallRun program runtime projectionIds function resultTyped headroom arguments
      state finalState result :=
  run.readyCallRun (CountsReady headroom)

/--
If every object of the final heap is a counted constructor (not `.uncounted`) whose count has room
for increments by `finalHeadroom`, an `EntryCountedCallRun` at `headroom` is a
`CountedClightCallRun` from `headroom` to `finalHeadroom`. The final `AllocationStateRelation`
fixes the count word of every constructor block and, for a counted object, makes it writable
(`CountsReady.of_constructors`, `AllocationStateRelation.countWritable`).
-/
theorem EntryCountedCallRun.counted_of_constructors
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      EntryCountedCallRun program runtime projectionIds function resultTyped headroom arguments
        state finalState result)
    (constructors :
      ∀ address object, finalState.heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes) ∧
          object.header.references.IncrementFits finalHeadroom ∧
            object.header.references ≠ .uncounted) :
    CountedClightCallRun program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation counts valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts valid related casted
  refine ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
    CountsReady.of_constructors finalRelation fun address object lookup => ?_, valueRelated,
    typed⟩
  obtain ⟨⟨objectFields, usizeFields, scalarBytes, payload⟩, fits, counted⟩ :=
    constructors address object lookup
  exact ⟨⟨objectFields, usizeFields, scalarBytes, payload⟩, fits,
    finalRelation.countWritable lookup payload counted⟩

/--
If every object of the final heap is a counted constructor whose count has room for increments by
`finalHeadroom`, a `ClightCallRun` is a `CountedClightCallRun` from every headroom to
`finalHeadroom`: it is an `EntryCountedCallRun` at every headroom
(`ClightCallRun.entryCountedCallRun`, `EntryCountedCallRun.counted_of_constructors`).
-/
theorem ClightCallRun.counted_of_constructors
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
        result)
    (constructors :
      ∀ address object, finalState.heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes) ∧
          object.header.references.IncrementFits finalHeadroom ∧
            object.header.references ≠ .uncounted) :
    CountedClightCallRun program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result :=
  (run.entryCountedCallRun headroom).counted_of_constructors constructors

/--
**The heap boundary through a counted call.** Suppose the `HeapBoundary` holds at `headroom`
between the caller state `state` and `memory` in `allocation`, every `reserved` block is valid, and the
argument values are related to `arguments` and fixed by the cast to the parameter types of
`function`. Then a counted call that is a shape step in the source (`ShapeStep state finalState`)
steps from the calling state to the caller's frame with the result in the temporary. The
`HeapBoundary` under the same shapes holds again at `finalHeadroom` between `finalState` and the
final memory, in a world extending `allocation`. The `reserved` blocks are kept, the result value is
related to `result`, and `result` satisfies `resultTyped`.
-/
theorem CountedClightCallRun.heapBoundary
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    {reserved : Block → Prop} {shapes : ShapeContext} {allocation : BlockAllocation}
    {memory : Memory.State} {argumentValues : List Value} {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {temporary : Clight.Ident}
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result)
    (boundary : HeapBoundary projectionIds reserved shapes headroom allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues)
    (shapeStep : ShapeStep state finalState) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      HeapBoundary projectionIds reserved shapes finalHeadroom finalAllocation finalState
        finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result := by
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      finalCounts, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary boundary.relation boundary.counts valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
    ⟨boundary.invariant.step shapeStep, finalRelation, finalCounts⟩, valueRelated, typed⟩

/--
**The heap boundary through a returned counted call.** `CountedClightCallRun.heapBoundary` with
the source shape step derived from the run of the callee body (`ShapeStep.leave`). Suppose the
arguments bind in the fresh frame of the caller state `state` to `entryState`, and the callee body
returns from `entryState` in `bodyState`, keeping the shapes of the heap and ending with its
objects below `next` (`ReturnShaped`, which `HeapInvariant.exec` gives for a body accepted by
`codeShapeOk`). Then a counted call run from `state` to `Source.Model.leave state bodyState` (as
`lower_countedCallRun` gives), from the caller's `HeapBoundary` at `headroom`, every `reserved`
block valid and the argument values related to `arguments` and fixed by the cast to the parameter
types of `function`, steps from the calling state to the caller's frame with the result in the
temporary. The `HeapBoundary` under the caller's shapes holds again at `finalHeadroom` between
`Source.Model.leave state bodyState` and the final memory, in a world extending `allocation`; the
`reserved` blocks are kept, the result value is related to `result`, and `result` satisfies
`resultTyped`.
-/
theorem CountedClightCallRun.heapBoundary_of_returned
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result value : Runtime.Value} {primitives primitives' : CertiLean.Runtime.Primitives}
    {parameters : List (Param .impure)}
    {resultShape : Option CertiLean.Simulation.Concrete.Heap.ObjectShape}
    {reserved : Block → Prop} {shapes : ShapeContext} {allocation : BlockAllocation}
    {memory : Memory.State} {argumentValues : List Value} {caller : Clight.Function}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {temporary : Clight.Ident}
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state (CertiLean.Source.Model.leave state bodyState) result)
    (boundary : HeapBoundary projectionIds reserved shapes headroom allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) parameters arguments
        (CertiLean.Source.Model.enter state) = some entryState)
    (returned :
      CertiLean.Simulation.Concrete.Heap.ReturnShaped (primitives := primitives') resultShape
        entryState (.returned value bodyState)) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      HeapBoundary projectionIds reserved shapes finalHeadroom finalAllocation
        (CertiLean.Source.Model.leave state bodyState) finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result :=
  run.heapBoundary boundary valid related casted
    (CertiLean.Simulation.Concrete.Heap.ShapeStep.leave bound returned)

end CertiLean.CompCert.V318.Concrete.Runtime
