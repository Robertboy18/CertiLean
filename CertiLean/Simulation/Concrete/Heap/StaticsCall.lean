/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Counted.Cascade

/-!
# Counted calls from caller worlds with placed statics

`CountedClightCallReturn` (`Heap/Call.lean`) is a counted call from every caller world. A body
that reads a static global needs the global to hold the static's value in the caller's world, so
its call holds only from caller worlds where the table of statics is placed. This module states
the counted call under such a premise on the caller world:

* `CountedClightCallReturnAt premise`: `CountedClightCallReturn` from every caller world that
  satisfies `premise`.
* `CountedClightCallReturnAt.allArguments`: the call from the non-void entries of the arguments
  (`nonvoidEntries`) is the call from all the arguments when the parameters and the arguments have
  the same length and the function has one parameter per non-void parameter.
* `CountedClightCallReturnAt.entries_of_countedReturnRecursive`: a generated function whose body has
  a counted simulation under a third entry premise at every root world that extends a caller world
  with `premise`, where the caller world gives the third premise at the callee's entry, has the
  call from the arguments that it takes, the non-void entries
  (`GeneratedCallee.returning_of_bodyRecursiveAt`);
  `CountedClightCallReturnAt.of_countedReturnRecursive` is the call from all the arguments of a
  `CountedReturnRecursive` body simulation.
* `OwnedPersistentReady.of_bindParams`: binding parameters with distinct names to
  `CountedArgumentsReady` arguments gives the entry fact of a run beside statics.
* `LocalsRunReady.countedClightCallReturnAt`: a generated function whose body is a
  `LocalsRunReady` run on its parameters beside a table of statics `pointers` has the call from
  every caller world where the table is placed (`StaticValues.PlacedAt`), when the static values
  are persistent in the caller's heap, every call of a static's name returns its value and no
  global of the table is a local of the function. `LocalsRunReady.countedClightCallReturn` is the
  case of the empty table without that premise.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`CountedClightCallReturnAt premise program runtime projectionIds function resultTyped headroom
finalHeadroom arguments state finalState result`: `CountedClightCallReturn` from every caller world
whose `reserved` blocks, world `allocation` and memory `memory` satisfy `premise`. The call of
`function` on argument values related to `arguments` and fixed by the cast to its parameter types,
from a memory that `allocation` relates to `state` with `CountsReady headroom` and whose `reserved`
blocks are valid, returns to `stop` in a memory that keeps the `reserved` blocks, in a world
extending `allocation` that relates `finalState` to it with `CountsReady finalHeadroom`, with a
returned value related to `result`, which satisfies `resultTyped`.
-/
def CountedClightCallReturnAt
    (premise : (Block → Prop) → BlockAllocation → Memory.State → Prop)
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
    premise reserved allocation memory →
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

/-- A `CountedClightCallReturnAt` from the non-void entries of `arguments` at `parameters`
(`nonvoidEntries`) is one from all of `arguments` when `parameters` has the length of `arguments`
(`length`) and `function` has one parameter per non-void parameter (`filtered`): the related and
cast argument values are those of the non-void entries (`ArgumentsRelation.nonvoid`). -/
theorem CountedClightCallReturnAt.allArguments
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {parameters : List (Param .impure)} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (run :
      CountedClightCallReturnAt premise program runtime projectionIds function resultTyped headroom
        finalHeadroom (nonvoidEntries parameters arguments) state finalState result) :
    CountedClightCallReturnAt premise program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result :=
  fun reserved allocation memory argumentValues relation counts valid holds related casted =>
    run reserved allocation memory argumentValues relation counts valid holds
      (related.nonvoid length filtered casted) casted

/--
**The counted call of a generated function from caller worlds with a premise (claim level
(1)).** Let the body of `callee` have a counted simulation from `headroom` to `finalHeadroom` under
the entry premises `CountsReady headroom`, `fact` and `extra`, at the entry locals of every function
entry, the root memory and `reserved` blocks of every caller world that satisfies `premise` and
every root world extending that caller world, and let such a caller world with the allocation state
relation give `extra` at every world and memory of the callee's entry (`extraEntry`). When
`bindParams` binds the parameters to `arguments` in the frame `Source.Model.enter state`, giving a
typed source state with `fact`, and the body runs from it to `result` in `bodyState`, the call has a
`CountedClightCallReturnAt premise` to `Source.Model.leave state bodyState` from the arguments that
the lowered function takes, the non-void entries of `arguments` (`nonvoidEntries`). It is
`GeneratedCallee.returning_of_bodyRecursiveAt` at the entry premise `CountsReady headroom ∧ extra`,
whose first part the caller's counts give at the callee's entry (`CountsReady.of_bindParams`). With
`extra` the premise that always holds, a `CountedReturnRecursive` simulation of the body is such a
simulation (`append_entryPremises`).
-/
theorem CountedClightCallReturnAt.entries_of_countedReturnRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        premise reserved allocation memory →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              callee.lowered.function entryLocals →
          ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
            LocatedRecursiveWith (some ⟨reserved, memory, default⟩) none program runtime
              primitives projectionIds callee.directContext callee.lowered .stop .stop entryLocals
              rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved memory callee.declaration.type
                (CountedResultRelation program runtime primitives projectionIds
                  (ClightSemantics.Continuation.stop :
                    ClightSemantics.Continuation (clightModel program runtime)).callContinuation
                  entryLocals rootAllocation finalHeadroom))
              callee.code [] none
              (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState,
                extra]))
    (extraEntry :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        premise reserved allocation memory →
        AllocationStateRelation projectionIds reserved allocation state memory →
        ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
          memory.PreservesExistingBlocks entryMemory → extra entryAllocation entryState entryMemory)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt premise program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory _ relation counts reservedValid holds related casted =>
    callee.returning_of_bodyRecursiveAt
      (ready := fun entryAllocation sourceState entryMemory =>
        CountsReady headroom entryAllocation sourceState entryMemory ∧
          extra entryAllocation sourceState entryMemory)
      (final := fun finalAllocation finalMemory =>
        CountsReady finalHeadroom finalAllocation (Source.Model.leave state bodyState) finalMemory)
      (fun entryLocals entry rootAllocation extension valid avoids below unreserved _ _ _ _ _
          located ready entryHolds sourceTyped rootExtension preserved run =>
        recursive reserved allocation memory holds entryLocals entry rootAllocation extension valid
          avoids below unreserved located ready.1 entryHolds ready.2 sourceTyped rootExtension
          preserved run)
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨rfl, finalAllocation, extension, finalRelation, finalCounts, valueRelated⟩ :=
              resultRelated
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
                fun address object lookup => finalCounts address object lookup, valueRelated⟩
        | _ => cases resultRelated)
      bound typed entryFact execution relation
      (fun entryAllocation entryMemory extension preservation =>
        ⟨counts.of_bindParams relation bound extension preservation,
          extraEntry reserved allocation memory holds relation entryAllocation entryMemory extension
            preservation⟩)
      reservedValid related casted

/-- **The counted call of a generated function from caller worlds with a premise, from all the
arguments (compiler IR → C refinement).** `CountedClightCallReturnAt.entries_of_countedReturnRecursive` from
all the arguments (`CountedClightCallReturnAt.allArguments`): the parameters bind to the
arguments, so they have their length, and the lowered function has one parameter per non-void
parameter. -/
theorem CountedClightCallReturnAt.of_countedReturnRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        premise reserved allocation memory →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              callee.lowered.function entryLocals →
          ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
            CountedReturnRecursive program runtime primitives projectionIds
              callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
              memory callee.declaration.type JoinEnv.empty (.returned result bodyState)
              headroom finalHeadroom fact callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt premise program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  (CountedClightCallReturnAt.entries_of_countedReturnRecursive callee (extra := fun _ _ _ => True)
    (fun reserved allocation memory holds entryLocals entry rootAllocation extension =>
      (recursive reserved allocation memory holds entryLocals entry rootAllocation
        extension).append_entryPremises [fun _ _ _ => True])
    (fun _ _ _ _ _ _ _ _ _ => trivial) bound typed entryFact execution).allArguments
      (bindParams_length_eq_of_some bound) callee.parameters_length

/--
**Owned parameters after binding, beside persistent values.** Binding parameters with distinct
names `params` to values `arguments` that are `Runtime.CountedArgumentsReady` on `state` gives
`OwnedPersistentReady` of all the parameters, with no borrowed and no persistent local.
-/
theorem _root_.CertiLean.Runtime.OwnedPersistentReady.of_bindParams
    {primitives : CertiLean.Runtime.Primitives} {params : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state bound : CertiLean.Runtime.State}
    (nodup : (params.map fun param => param.fvarId.name).Nodup)
    (binding :
      bindParams (CertiLean.Runtime.model primitives) params arguments state = some bound)
    (entry : CertiLean.Runtime.CountedArgumentsReady arguments state) :
    CertiLean.Runtime.OwnedPersistentReady (params.map Param.fvarId) [] [] bound := by
  obtain ⟨read, heap, next, _⟩ :=
    CertiLean.Runtime.State.filterMap_read_of_bindParams nodup binding
  apply CertiLean.Runtime.OwnedPersistentReady.of_countedArguments
  rw [read]
  exact entry.of_heap_eq heap next

/--
**The counted call of a generated function whose body is a run beside statics (compiler IR → C refinement).**
When the body of `callee` is a `LocalsRunReady` run from `headroom` to `finalHeadroom` beside the
table of statics `pointers` on the owned locals of all its parameters, with no borrowed local, it
has a `CountedClightCallReturnAt` from every caller world where the table with the values
`staticValue` is placed (`StaticValues.PlacedAt` at the callee's direct context), on every run from
a caller state whose arguments are `Runtime.CountedArgumentsReady` (`Runtime.ArgumentsReady.counted`
on a single-threaded heap) and in whose heap the value of every table entry is persistent
(`persistent`), when the parameters have distinct names and the arguments their types, every call of
the name of an entry in `primitives` leaves the state unchanged and returns its value (`reads`) and
no global of the table is a parameter or variable of `callee.lowered.function` (`notLocal`). The
same holds beside a table of once cells `cells` when the caller world also has every cell filled
with the value of its name (`RootFrame.OnceFilled`), the cell values are typed and persistent,
every call of a cell's name returns its value and no identifier of a cell is a local, and when no
identifier of a definition of the program is a local (`callsNotLocal`). The
body simulation is `LocalsRunReady.countedReturnRecursiveWith`, at the placement passed from the
caller world to the root world (`StaticValues.PlacedAt.transport`), and the call
`CountedClightCallReturnAt.of_countedReturnRecursive`. It holds for every such program, function and
table.
-/
theorem LocalsRunReady.countedClightCallReturnAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (callee : GeneratedCallee program runtime) {finalHeadroom headroom : Nat}
    {pointers : List (Name × Clight.Ident)} {staticValue : Name → SourceValue}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    {strict : Bool}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom pointers cells strict headroom
        (callee.declaration.params.toList.map Param.fvarId) [] callee.code)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (notLocal :
      ∀ entry ∈ pointers,
        entry.2 ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst)
    (cellsTyped : ∀ entry ∈ cells, GeneratedValueType (staticValue entry.1) entry.2.1)
    (cellReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (cellsNotLocal :
      ∀ entry ∈ cells,
        ∀ identifier ∈ [entry.2.2.1, entry.2.2.2.1, entry.2.2.2.2.1, entry.2.2.2.2.2],
        identifier ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (entry : CertiLean.Runtime.CountedArgumentsReady arguments state)
    (persistent : ∀ entry ∈ pointers, state.Persistent (staticValue entry.1))
    (cellsPersistent : ∀ entry ∈ cells, state.Persistent (staticValue entry.1))
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt
      (fun reserved allocation memory =>
        (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input
          reserved allocation memory ∧
        ∀ entry ∈ cells,
          RootFrame.OnceFilled (some ⟨reserved, memory, default⟩) program.input allocation
            (staticValue entry.1) entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2)
      program runtime projectionIds callee.lowered.function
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
  have heap_eq := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  exact
    CountedClightCallReturnAt.of_countedReturnRecursive callee
      (fun _ _ _ ⟨placed, filled⟩ _ _ _ extension =>
        ready.countedReturnRecursiveWith checkedProgramInput directTarget callee.functionNames
          (Simulation.programNatLiteralTargetCompatibilityAtDeclaration certified
            directContext_eq rfl)
          (placed.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
          reads notLocal cellsTyped
          (fun entry member _ _ extended preserves =>
            filled entry member (extension.trans extended) preserves)
          cellReads cellsNotLocal callsNotLocal)
      bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      ⟨CertiLean.Runtime.OwnedPersistentReady.of_bindParams nodup bound
          (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl),
        fun _ member => by
          rcases List.mem_append.mp member with member | member <;>
            obtain ⟨entry, found, rfl⟩ := List.mem_map.mp member
          · exact (persistent entry found).of_keeps fun _ object lookup uncounted =>
              ⟨object, by rw [heap_eq]; exact lookup, uncounted⟩
          · exact (cellsPersistent entry found).of_keeps fun _ object lookup uncounted =>
              ⟨object, by rw [heap_eq]; exact lookup, uncounted⟩⟩
      execution

end CertiLean.CompCert.V318.Concrete.Runtime
