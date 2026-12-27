/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing
public import CertiLean.Contract.Counted.Module
public import CertiLean.EndToEnd.Closing.Warm.Module
public import CertiLean.Simulation.Concrete.Call.EntriesKnot

/-!
# The contract module route with once reads

The contract module route (`ReadyCallee.closedCallRunAt_at`, Simulation/Contract/Route.lean) runs
the members of a module `P` under a kept predicate `good` of the world, the source state and the
memory, for bodies with no once read. The contract route with once reads
(`ContractOnceCallRefinesOver`, Contract/Closing.lean) runs one declaration from the
caller worlds whose once cells are warm. This file states the module route with once reads, at a
premise `warm` of the reserved blocks, the world and the memory with the laws of
`WarmTransport` and `WarmMono`, without count steps (`counted = false`) and with them
(`counted = true`, under the counts of every heap object, `WithCounts 0`):

* `bodiesRefineAtWarm_of_calls`, `bodiesRefineAtWarm_of_ready`: when every declaration of `P` has a
  generated callee whose body is certified with the ground reads of a table `pointers` and the
  once reads of a table `cells` (`CalleeBodyReadyWith … counted pointers cells`), at whose context
  the statics are placed in every world of `warm` (`StaticValues.PlacedAt`), the bodies of `P`
  refine at `ClightCallRunAtWarm good warm` (at `WithCounts 0 good` with count steps), at one call
  relation whose calls of the `Array` table refine, and at every call relation within the closed
  calls over the primitives, where none runs; the body simulation is
  `CalleeBodyReadyWith.framedLocatedRecursive_within` (with count steps
  `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn`) at the warm caller worlds of the frame
  (`RootFrame.WarmWithin`, `ClightCallRunAtWarm.within`), whose cells are filled at the root
  (`RootFrame.OnceFilled.of_warm`), and the call is `ClightCallRunAt.of_locatedRecursive_warm`;
* `bodiesRefineAtWarm_withArrayCalls`: the same over the primitives with the `Array` calls, when
  their calls refine;
* `closedCallRunAtWarm_of_ready`: with the calls of `P` closed (`callsRefineWith_closeCalls`
  at `ClightCallRunAtWarm good warm`), every terminating run of a member's body is a
  `ClightCallRunAtWarm good warm` of its function, when the primitive calls refine under `good`
  (the same at `WithCounts 0 good` with count steps);
* `EndToEnd.ContractWarmModuleCallRefinesOver`: the claim of the contract module route over
  stored values `stored` from the caller worlds of a premise `warm`;
  `EndToEnd.ContractOnceModuleCallRefinesOver` is it over the warm once cells of a table
  (`OnceStatics.Warm`), which at `counted = false` and `P = [declaration]` is
  `ContractOnceCallRefinesOver` by definition;
* `EndToEnd.contractWarmModuleCallRefinesOver_of_ready`: the claim at the tie of the ghost
  `MpzGhost.withWord entry entryHeap` (`MpzGhost.Framed.keeps`, with count steps also
  `.keepsIncrementZero`, `.keepsReplaceStore`, `.keepsPreserveTarget`), over the primitives that
  read the stored values: the bodies are certified over them
  (`CalleeBodyReadyWith.withWarmCells`), a closed call of the name of a ground static or a cell
  returns its stored value (`closedCall_read`, `Primitives.withWarmCells_call_eq`) and the
  primitive calls refine there (`CallsRefineWith.withWarmCells`);
  `EndToEnd.contractOnceModuleCallRefinesOver_of_ready` is it with no ground static at the warm
  cells of a table.
* `Closing.Input.CalleeEntryReady.onceCallee`: the premise `callees` of the claim at the
  declaration of an input whose body is certified with the once reads of `cells`.
* `Closing.Input.CalleeEntryReady.contractOnceModuleCallRefinesTied_linked`: the claim at every
  runtime that includes the `lean_is_scalar` layer, with the primitive calls of the contract module
  route (`CalleeEntryReady.contractModulePrimitivesRefineAt`) at the function map without the cells
  (`Closing.Input.contractModuleCellFunctions`); `EndToEnd.HeaderContractOnceModuleCallRefines` is
  the claim at the data runtime layers over `dispatcherBase` at the generated-main projection
  identifiers, the runtime of the inline-closure header, and `EndToEnd.ContractOnceModuleCallRefines`
  is it at the runtime of the closed theorems `dispatcher program`, whose `lean_is_scalar` layer is
  `dataRuntimeIncludes_dispatcher`.

The reads of every member read the ground statics of one table `pointers` and the cells of one
table `cells`. The claim with once reads has no ground static (`pointers = []`), as the contract
route with once reads of one declaration.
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
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/--
**The bodies of a module with ground and once reads refine from warm caller worlds under a kept
predicate, at one call relation.**

For a checked program assembled from `certified` (`checkedProgramInput`), a module `P` each of whose
declarations `d` has a generated callee of `d`, emitted in the context of the function section
`resolved`, whose lowered function `functions` maps the name of `d` to, with a body certified over
`primitives` at `counted` with the ground reads of the table `pointers` and the once reads of the
table `cells`, at whose context the statics of `pointers` are placed with the values `value` in
every world of `warm` (`callees`), that passes `ContractLine.check excluded checked`
(`ContractLine.checkCounted excluded checked` at `counted = true`, `lines`), a predicate `good` with
the laws of `TieKeeps`, with count steps also those of an increment, a scalar store and target
activity that keeps every block (`counts`), and a premise `warm` that passes to later worlds
(`transport`) and to larger sets of reserved blocks (`mono`): if every world that satisfies `warm`
warms the cells of `cells` with values `value` of their types (`cellsWarm`, `valueTyped`), then at
every call relation `R` within the closed calls of `P` over `primitives` with the `Array` calls
(`closed`) whose calls of the operations of the `Array` table refine under `good` (under
`WithCounts 0 good` with count steps, `arrays`), whose every call of the name of a ground static
(`staticReads`) or of a cell (`onceReads`) leaves the state unchanged and returns its value, and
whose typed calls of the declarations of `P` refine at `ClightCallRunAtWarm good warm` from the
arguments that their C functions take (`refined`), every run of the body of a declaration of `P`
under `R` refines at `ClightCallRunAtWarm good warm`, at `ClightCallRunAtWarm (WithCounts 0 good)
warm` with count steps, from the arguments of its parameters that are not void.

A call runs from a caller world that satisfies `good` and `warm` at reserved blocks valid in its
memory (`ClightCallRunAt.of_locatedRecursive_warm`); the body simulation is
`CalleeBodyReadyWith.framedLocatedRecursive_within` at the root of the callee, where `warm` holds
by transport from the caller, the statics are placed and every cell is filled
(`RootFrame.OnceFilled.of_warm`), at the
warm caller worlds of the frame (`RootFrame.WarmWithin`), from which the calls of `P` refine
under `good` (`ClightCallRunAtWarm.within`). The entry and the return keep `good` as in
`ReadyCallee.bodiesRefineAt_of_calls` (`TieKeeps.preserve`, `TieKeeps.heap`). The calls of `P`
refine from the arguments of the parameters that are not void (`EntriesRun`); the body simulation
takes them from all arguments (`CallsRefineWith.ofEntries`, `ClightCallRunAt.allArguments`) and
the line checks from those entries; the calls of the `Array` table are those of `arrays`. With
count steps the body simulation is `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` without
invariant, and the counts reach the entry of the callee (`CountsReady.of_bindParams`).
-/
theorem bodiesRefineAtWarm_of_calls
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {counted : Bool}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CalleeBodyReadyWith certified program runtime projectionIds P primitives functions
            callee counted pointers cells false false callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        (bif counted then ContractLine.checkCounted excluded checked code
          else ContractLine.check excluded checked code) = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (counts :
      counted = true →
        KeepsIncrementZero good ∧ KeepsReplaceStore good ∧ KeepsPreserveTarget good)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    (arrays :
      ∀ directContext caller,
        TableCallsRefineAt Source.Model.ArrayOp.table (bif counted then WithCounts 0 good else good)
          program runtime projectionIds P primitives directContext caller R)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result → finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result → finalState = state ∧ result = value entry.1)
    (refined :
      CallsRefineWith
        (fun name => EntriesRun
          (ClightCallRunAtWarm (bif counted then WithCounts 0 good else good) warm program runtime
            projectionIds) P name) P functions R) :
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAtWarm (bif counted then WithCounts 0 good else good) warm program runtime
          projectionIds function (GeneratedValueType · d.type)
          (nonvoidEntries d.params.toList arguments) state (Source.Model.leave state bodyState)
          result := by
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length := fun d member _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _, _⟩ := callees d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  intro d member code isCode function mapped arguments state entryState result
    bodyState typed bound execution reserved allocation memory argumentValues caller callerLocals
    callerTemps continuation temporary relation holds reservedValid warmed related casted
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, placed, ready⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases isCode.symm.trans callee.value
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  cases counted with
  | false =>
    exact
      ClightCallRunAt.of_locatedRecursive_warm callee (primitives := { primitives with call := R })
        (warm := fun reserved allocation memory =>
          warm reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
        (fun reserved _ memory _ ⟨callerWarm, valid⟩ entryLocals _ rootAllocation extension =>
          have rootWarm : warm reserved rootAllocation memory :=
            transport _ _ _ _ _ callerWarm extension (Memory.State.PreservesReservedBlocks.refl _ _)
          have warmEntries :=
            CallsRefineWith.imp
              (run' := fun name => EntriesRun (ClightCallRunAt
                  (fun callAllocation callState callMemory =>
                    good callAllocation callState callMemory ∧
                      RootFrame.WarmWithin warm reserved memory callee.declaration.type
                        entryLocals rootAllocation callAllocation callState callMemory)
                  program runtime projectionIds) P name)
              refined fun _ _ _ _ _ _ _ entries =>
                entries.imp fun _ run => ClightCallRunAtWarm.within transport mono run
          have warmRefined :=
            CallsRefineWith.ofEntries
              (run := fun function resultTyped arguments =>
                ClightCallRunAt _ program runtime projectionIds function resultTyped arguments)
              (fun _ _ _ _ _ _ _ length filtered ran =>
                ClightCallRunAt.allArguments length filtered ran)
              length warmEntries
          CalleeBodyReadyWith.framedLocatedRecursive_within checkedProgramInput baseContext_eq
            closed
            keeps
            (within := RootFrame.WarmWithin warm reserved memory callee.declaration.type entryLocals
              rootAllocation)
            warmRefined
            (warmEntries.imp fun _ _ _ _ _ _ _ entries _ => entries)
            (arrays _ _)
            ready (lines _ member _ callee.value) callee.returnTypesReady
            (placed rootWarm)
            (fun entry entryMember => fun call =>
              staticReads entry entryMember call)
            (value := value) valueTyped
            (fun member => fun initSymbol =>
              RootFrame.OnceFilled.of_warm (cellsWarm rootWarm)
                (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) valid
                initSymbol)
            (fun entry member => fun call => onceReads entry member call)
            (fun _ _ _ _ _ _ extension existing within =>
              RootFrame.WarmWithin.existing extension existing within)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ lookup assignment within =>
              RootFrame.WarmWithin.assign lookup assignment within)
            (fun _ _ _ premises extension preserved => ⟨premises, rootWarm, extension, preserved⟩))
        ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
          bound)
        (SourceStateTyped.of_bindParams callee.parameterTypes typed
          (SourceStateTyped.enter callee.directContext state) bound)
        (fun _ _ _ _ _ relation tied extension preserved =>
          keeps.heap (keeps.preserve tied relation extension preserved) boundHeap)
        execution (fun _ _ tied => keeps.heap tied rfl) reserved allocation memory argumentValues
        caller callerLocals callerTemps continuation temporary relation holds reservedValid
        ⟨warmed, reservedValid⟩
        related casted
  | true =>
    obtain ⟨keepsIncrement, keepsStore, keepsPreserve⟩ := counts rfl
    exact
      ClightCallRunAt.of_locatedRecursive_warm callee (primitives := { primitives with call := R })
        (warm := fun reserved allocation memory =>
          warm reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
        (fun reserved _ memory _ ⟨callerWarm, valid⟩ entryLocals _ rootAllocation extension =>
          have rootWarm : warm reserved rootAllocation memory :=
            transport _ _ _ _ _ callerWarm extension (Memory.State.PreservesReservedBlocks.refl _ _)
          have warmEntries :=
            CallsRefineWith.imp
              (run' := fun name => EntriesRun (ClightCallRunAt
                  (fun callAllocation callState callMemory =>
                    WithCounts 0 good callAllocation callState callMemory ∧
                      RootFrame.WarmWithin warm reserved memory callee.declaration.type
                        entryLocals rootAllocation callAllocation callState callMemory)
                  program runtime projectionIds) P name)
              refined fun _ _ _ _ _ _ _ entries =>
                entries.imp fun _ run => ClightCallRunAtWarm.within transport mono run
          have warmRefined :=
            CallsRefineWith.ofEntries
              (run := fun function resultTyped arguments =>
                ClightCallRunAt _ program runtime projectionIds function resultTyped arguments)
              (fun _ _ _ _ _ _ _ length filtered ran =>
                ClightCallRunAt.allArguments length filtered ran)
              length warmEntries
          CalleeBodyReadyWith.countedFramedLocatedRecursiveOn checkedProgramInput baseContext_eq
            closed
            keeps keepsIncrement keepsStore keepsPreserve (invariant := none)
            (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
            (within := RootFrame.WarmWithin warm reserved memory callee.declaration.type entryLocals
              rootAllocation)
            (CallsRefineAt.on (pre := fun _ _ _ => True) warmRefined)
            (arrays _ _)
            ready (lines _ member _ callee.value)
            (warmEntries.imp fun _ _ _ _ _ _ _ entries _ => entries)
            (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
            (fun dropping => nomatch dropping)
            callee.returnTypesReady
            (placed rootWarm)
            (fun entry entryMember => fun call =>
              staticReads entry entryMember call)
            (value := value) valueTyped
            (fun member => fun initSymbol =>
              RootFrame.OnceFilled.of_warm (cellsWarm rootWarm)
                (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) valid
                initSymbol)
            (fun entry member => fun call => onceReads entry member call)
            (fun _ _ _ _ _ _ extension existing within =>
              RootFrame.WarmWithin.existing extension existing within)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ lookup assignment within =>
              RootFrame.WarmWithin.assign lookup assignment within)
            (fun _ _ _ premises extension preserved => ⟨premises, rootWarm, extension, preserved⟩))
        ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
          bound)
        (SourceStateTyped.of_bindParams callee.parameterTypes typed
          (SourceStateTyped.enter callee.directContext state) bound)
        (fun _ _ _ _ _ relation both extension preserved =>
          ⟨both.1.of_bindParams relation bound extension preserved,
            keeps.heap (keeps.preserve both.2 relation extension preserved) boundHeap⟩)
        execution (fun _ _ both => ⟨both.1, keeps.heap both.2 rfl⟩) reserved allocation memory
        argumentValues caller callerLocals callerTemps continuation temporary relation holds
        reservedValid ⟨warmed, reservedValid⟩
        related casted


/--
**The bodies of a module with ground and once reads refine from warm caller worlds under a kept
predicate.**

Under the premises of `bodiesRefineAtWarm_of_calls` on the callees, the bodies, `good` and `warm`,
if every closed call of `P` of the name of a ground static (`staticReads`) or of a cell
(`onceReads`) leaves the state unchanged and returns its value, then the bodies of `P` refine at
`ClightCallRunAtWarm good warm`, at `ClightCallRunAtWarm (WithCounts 0 good) warm` with count
steps, from the arguments of their parameters that are not void (`BodiesRefineEntriesWith`): it is
`bodiesRefineAtWarm_of_calls` at every call relation within the closed calls over `primitives`,
which is within those with the `Array` calls (`closedCall_withArrayCalls`) and where no call of
the table runs (`TableCallsRefineAt.of_closedCall`).
-/
theorem bodiesRefineAtWarm_of_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {counted : Bool}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CalleeBodyReadyWith certified program runtime projectionIds P primitives functions
            callee counted pointers cells false false callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        (bif counted then ContractLine.checkCounted excluded checked code
          else ContractLine.check excluded checked code) = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (counts :
      counted = true →
        KeepsIncrementZero good ∧ KeepsReplaceStore good ∧ KeepsPreserveTarget good)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1) :
    BodiesRefineEntriesWith
      (ClightCallRunAtWarm (bif counted then WithCounts 0 good else good) warm program runtime
        projectionIds) P primitives functions :=
  fun _ closed refined =>
    bodiesRefineAtWarm_of_calls checkedProgramInput value callees lines keeps counts transport mono
      valueTyped cellsWarm
      (fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
      (fun _ _ => TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
      (fun entry member _ _ _ _ call => staticReads entry member (closed _ _ _ _ _ call))
      (fun entry member _ _ _ _ call => onceReads entry member (closed _ _ _ _ _ call)) refined

/--
**The bodies of a module with ground and once reads refine from warm caller worlds at the source
model with the `Array` calls.**

Under the premises of `bodiesRefineAtWarm_of_calls` on the callees, the bodies, `good` and `warm`,
if at every call relation within the closed calls of `P` over `primitives` with the `Array` calls
the calls of the operations of the table refine under `good` (under `WithCounts 0 good` with count
steps, `arrays`) and every such closed call of the name of a ground static (`staticReads`) or of
a cell (`onceReads`) leaves the state unchanged and returns its value, then the bodies of `P`
refine at `ClightCallRunAtWarm good warm` (`ClightCallRunAtWarm (WithCounts 0 good) warm` with
count steps) over `primitives.withArrayCalls` (`BodiesRefineEntriesWith`): the call relations within
the closed calls over `primitives.withArrayCalls` are within those of the model of `primitives`
with the same calls (`Source.bindParams_withCall`), where `bodiesRefineAtWarm_of_calls` applies.
-/
theorem bodiesRefineAtWarm_withArrayCalls
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {counted : Bool}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CalleeBodyReadyWith certified program runtime projectionIds P primitives functions
            callee counted pointers cells false false callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        (bif counted then ContractLine.checkCounted excluded checked code
          else ContractLine.check excluded checked code) = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (counts :
      counted = true →
        KeepsIncrementZero good ∧ KeepsReplaceStore good ∧ KeepsPreserveTarget good)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (arrays :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table
            (bif counted then WithCounts 0 good else good) program runtime projectionIds P
            primitives directContext caller R)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call Source.Model.enter Source.Model.leave entry.1 arguments
            state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call Source.Model.enter Source.Model.leave entry.1 arguments
            state finalState result →
          finalState = state ∧ result = value entry.1) :
    BodiesRefineEntriesWith
      (ClightCallRunAtWarm (bif counted then WithCounts 0 good else good) warm program runtime
        projectionIds) P primitives.withArrayCalls functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    primitives.withArrayCalls.call
  intro R closed refined d member code isCode function mapped arguments state entryState result
    bodyState typed bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code isCode _ _ _ _ _ bound =>
        body d member code isCode _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  exact
    bodiesRefineAtWarm_of_calls checkedProgramInput value callees lines keeps counts transport mono
      valueTyped cellsWarm closedAt (arrays R closedAt)
      (fun entry member _ _ _ _ call => staticReads entry member (closedAt _ _ _ _ _ call))
      (fun entry member _ _ _ _ call => onceReads entry member (closedAt _ _ _ _ _ call)) refined d
      member code isCode function mapped arguments state entryState result bodyState typed
      ((bindParams_eq _ _ _).symm.trans bound) execution

/--
**The members of a module with ground and once reads run from warm caller worlds with the calls
of the module closed.**

Under the premises of `bodiesRefineAtWarm_of_ready` over the primitives with the partial
applications at the arities of `P`, when no primitive call is at the name of a declaration of `P`
(`outside`) and the typed calls of the primitives refine under `good` (under `WithCounts 0 good`
with count steps, `primitiveRuns`), every terminating run of the body
`code` of a declaration `d` of `P` in the model of `primitives.closeCalls P`, entered with arguments
of the parameter types of `d`, bound in the frame `Source.Model.enter state`, is a
`ClightCallRunAtWarm good warm` of the function that `functions` maps the name of `d` to (at
`WithCounts 0 good` with count steps), from `state` to `Source.Model.leave state bodyState`, with a
result of the generated type of the result type of `d`. The calls of the module are closed from
the arguments of the parameters that are not void (`BodiesRefineEntriesWith.closedRun`), from the
primitive calls, which refine from every warm caller world (`CallsRefineWith.imp`) and, being at no
name of `P`, at the entries (`CallsRefineWith.entries`), and the bodies of
`bodiesRefineAtWarm_of_ready`.
-/
theorem closedCallRunAtWarm_of_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {counted : Bool}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CalleeBodyReadyWith certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee counted pointers
            cells false false callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        (bif counted then ContractLine.checkCounted excluded checked code
          else ContractLine.check excluded checked code) = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (counts :
      counted = true →
        KeepsIncrementZero good ∧ KeepsReplaceStore good ∧ KeepsPreserveTarget good)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      CallsRefineAt (bif counted then WithCounts 0 good else good) program runtime projectionIds P
        functions primitives.call)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (isCode : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) d.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRunAtWarm (bif counted then WithCounts 0 good else good) warm program runtime
        projectionIds function (GeneratedValueType · d.type) arguments state
        (Source.Model.leave state bodyState) result :=
  (bodiesRefineAtWarm_of_ready checkedProgramInput value callees lines keeps counts transport mono
      valueTyped cellsWarm staticReads onceReads).closedRun
    (fun _ _ _ _ _ _ _ weaken run reserved allocation memory argumentValues caller callerLocals
        callerTemps continuation temporary relation holds reservedValid warmed related casted =>
      let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
          finalGood, valueRelated, resultTyped⟩ :=
        run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
          temporary relation holds reservedValid warmed related casted
      ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        finalGood, valueRelated, weaken resultTyped⟩)
    (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAtWarm.allArguments length filtered ran)
    (fun d member _ mapped => by
      obtain ⟨callee, rfl, _, functionLookup, _, _⟩ := callees d member
      cases Option.some.inj (functionLookup.symm.trans mapped)
      exact callee.parameters_length)
    (CallsRefineWith.entries
      (run := ClightCallRunAtWarm (bif counted then WithCounts 0 good else good) warm program
        runtime projectionIds)
      outside
      (CallsRefineWith.imp
        (run := fun _ function resultTyped arguments =>
          ClightCallRunAt (bif counted then WithCounts 0 good else good) program runtime
            projectionIds function resultTyped arguments)
        primitiveRuns fun _ _ _ _ _ _ _ run reserved allocation memory argumentValues caller
            callerLocals callerTemps continuation temporary relation holds reservedValid _ related
            casted =>
          run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
            temporary relation holds reservedValid related casted))
    member isCode mapped

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/--
The claim of the contract module route at bodies that read stored values: for every entry world
`entry` and entry heap `entryHeap`, in the model of the top-half primitives whose calls of the
names with a stored value in `stored` read it (`Primitives.withWarmCells stored`) and whose calls of
the declarations of the module `P` run their bodies (`Primitives.closeCalls P`), every terminating
run of the body `code` of `declaration` entered with arguments of the parameter types of
`declaration`, bound in the frame `Source.Model.enter state`, to `result` in `bodyState` is a
`ClightCallRunAtWarm (MpzTied (MpzGhost.withWord entry entryHeap) entry) warm` (with count steps
at `WithCounts 0` of the tie) of `function` in `clightModel program (ContractLayer.extend (base
ghost) ghost)` at the ghost `ghost = MpzGhost.withWord entry entryHeap`, from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result type
of `declaration`: the run from every caller world that extends `entry`, whose memory the ghost ties
to the source heap of the caller (`MpzTied`) and that satisfies `warm` at the reserved blocks; with
count steps every heap object of the caller world has its count (`CountsReady 0`).
-/
def ContractWarmModuleCallRefinesOver (counted : Bool) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (stored : Name → Option SourceValue) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))
        .empty entryState code (.returned result bodyState) →
    ClightCallRunAtWarm
      (bif counted then WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)
        else MpzTied (MpzGhost.withWord entry entryHeap) entry)
      warm program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/--
The claim of the contract module route at bodies that read closed terms through their once cells:
`ContractWarmModuleCallRefinesOver` over the stored values of `statics` (`statics.stored`), from the
caller worlds in which the once cells of `statics` are warm at the reserved blocks
(`OnceStatics.Warm`). At `counted = false` and `P = [declaration]` it is
`ContractOnceCallRefinesOver base program projectionIds statics` by definition.
-/
def ContractOnceModuleCallRefinesOver (counted : Bool) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (statics : OnceStatics) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractWarmModuleCallRefinesOver counted base program projectionIds (statics.Warm program.input)
    statics.stored P function declaration code

/--
**The members of a module that read stored values refine under the closed calls of the module and
the contracts from the caller worlds of a premise `warm`.**

For a checked program assembled from `certified` (`checkedProgramInput`), a base runtime `base`
of every ghost, projection identifiers `projectionIds`, a module `P`, a function map `functions`,
a table `pointers` of ground statics and a table `cells` of once cells `(c, type, slot, cell)`, a
premise `warm` that passes to later worlds (`transport`) and to larger sets of reserved blocks
(`mono`) and warms the cells with the values `value` (`cellsWarm`), and stored values `stored` that
hold the value of the name of every entry of both tables (`storedPointers`, `storedCells`), where
no declaration of `P` has a stored name (`undeclared`) and `functions` maps none (`unmapped`): if
for every entry world and entry heap every declaration `d` of `P` has a generated callee at the
runtime `ContractLayer.extend (base ghost) ghost` of the ghost `MpzGhost.withWord entry entryHeap`,
emitted in the context of the function section `resolved`, whose lowered function `functions` maps
the name of `d` to, whose context calls no stored name as a standard extern, at whose context the
statics are placed with the values `value` in every world of `warm` (`StaticValues.PlacedAt`), with
a body certified with the ground reads of `pointers` and the once reads of `cells` at `counted`
over the top-half primitives with the partial applications at the arities of `P` (`callees`), every
body passes `ContractLine.check excluded checked` (`ContractLine.checkCounted excluded checked` at
`counted = true`, `lines`) and the primitive calls refine under the tie of the ghost at `functions`
(with count steps under `WithCounts 0` of the tie, `primitiveRuns`), and no declaration of `P`
has the name of a modeled extern (`notExtern`), then for values of the generated types of the cells
(`valueTyped`) the function that `functions` maps the name of a declaration of `P` to refines its
body under the closed calls of the module and the contracts over the stored values from the caller
worlds of `warm` (`ContractWarmModuleCallRefinesOver counted base`).

It is `closedCallRunAtWarm_of_ready` at the tie `MpzTied (MpzGhost.withWord entry entryHeap)
entry` (`MpzGhost.withWord_framed`, `MpzGhost.Framed.keeps`, `.keepsIncrementZero`,
`.keepsReplaceStore`, `.keepsPreserveTarget`), over the primitives that read the stored values:
the bodies are certified over them (`CalleeBodyReadyWith.withWarmCells`), a closed call of the name
of an entry is a primitive call (`closedCall_read`), which returns its stored value
(`Primitives.withWarmCells_call_eq`), and the primitive calls refine there
(`CallsRefineWith.withWarmCells`), since `functions` maps no stored name.
-/
theorem contractWarmModuleCallRefinesOver_of_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {counted : Bool}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm) (value : Name → SourceValue)
    {stored : Name → Option SourceValue}
    (storedPointers : ∀ entry ∈ pointers, stored entry.1 = some (value entry.1))
    (storedCells : ∀ entry ∈ cells, stored entry.1 = some (value entry.1))
    (undeclared : ∀ name, (stored name).isSome = true → ∀ d ∈ P, d.name ≠ name)
    (unmapped : ∀ name, (stored name).isSome = true → functions name = none)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap), ∀ d ∈ P,
        ∃ callee : GeneratedCallee program
            (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
              (MpzGhost.withWord entry entryHeap)),
          callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
            functions d.name = some callee.lowered.function ∧
            (∀ name, (stored name).isSome = true → ∀ info cName,
              Direct.requireFunction callee.directContext name = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
              (StaticValues.mk pointers value).PlacedAt callee.directContext program.input
                reserved allocation memory) ∧
            CalleeBodyReadyWith certified program
              (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee
              counted pointers cells false false callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        (bif counted then ContractLine.checkCounted excluded checked code
          else ContractLine.check excluded checked code) = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (primitiveRuns :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineAt
          (bif counted then WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)
            else MpzTied (MpzGhost.withWord entry entryHeap) entry) program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))
          projectionIds P functions Source.Model.prims.call)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractWarmModuleCallRefinesOver counted base program projectionIds warm stored P function
      declaration code := by
  intro entry entryHeap
  have framed := MpzGhost.withWord_framed entry entryHeap
  exact closedCallRunAtWarm_of_ready
    (primitives := Source.Model.prims.withWarmCells stored) checkedProgramInput value
    (fun d dMember =>
      let ⟨callee, named, baseContext_eq, functionLookup, externs, placed, ready⟩ :=
        callees entry entryHeap d dMember
      ⟨callee, named, baseContext_eq, functionLookup, placed,
        CalleeBodyReadyWith.withWarmCells (stored := stored)
          (fun name info cName found required => externs name found info cName required)
          unmapped ready⟩)
    lines (framed.keeps projectionIds entry)
    (fun _ => ⟨framed.keepsIncrementZero entry, framed.keepsReplaceStore entry,
      framed.keepsPreserveTarget entry⟩)
    transport mono valueTyped cellsWarm
    (fun pointer pointerMember => fun call =>
      closedCall_read
        (primitives :=
          (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P))
        (fun primitive =>
          CertiLean.Runtime.Primitives.withWarmCells_call_eq
            (storedPointers pointer pointerMember) primitive)
        (undeclared pointer.1
          (Option.isSome_iff_exists.mpr ⟨_, storedPointers pointer pointerMember⟩)) call)
    (fun cellEntry cellMember => fun call =>
      closedCall_read
        (primitives :=
          (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P))
        (fun primitive =>
          CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedCells cellEntry cellMember)
            primitive)
        (undeclared cellEntry.1
          (Option.isSome_iff_exists.mpr ⟨_, storedCells cellEntry cellMember⟩)) call)
    (fun name _ _ _ _ call d dMember same => by
      cases found : stored name with
      | none =>
        rw [CertiLean.Runtime.Primitives.withWarmCells_call_other found] at call
        exact primsCall_outside notExtern _ _ _ _ _ call d dMember same
      | some _ => exact undeclared name (by rw [found]; rfl) d dMember same)
    (CallsRefineWith.withWarmCells
      (run := fun _ function resultTyped arguments =>
        ClightCallRunAt
          (bif counted then WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)
            else MpzTied (MpzGhost.withWord entry entryHeap) entry) program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))
          projectionIds function resultTyped arguments)
      (primitiveRuns entry entryHeap)
      fun name _ found => unmapped name (Option.isSome_iff_exists.mpr ⟨_, found⟩))
    member isCode mapped

/--
**The members of a module with once reads refine under the closed calls of the module and the
contracts from warm caller worlds.**

For a checked program assembled from `certified` (`checkedProgramInput`), a base runtime `base`
of every ghost, projection identifiers `projectionIds`, a module `P`, a function map `functions`
and a table `cells` of once cells `(c, type, slot, cell)`, none of whose names is a declaration
of `P` (`undeclared`) or is mapped by `functions` (`unmapped`): if for every entry world and entry
heap every declaration `d` of `P` has a generated callee at the runtime
`ContractLayer.extend (base ghost) ghost` of the ghost `MpzGhost.withWord entry entryHeap`, emitted
in the context of the function section `resolved`, whose lowered function `functions` maps the
name of `d` to, whose context calls no cell's name as a standard extern, with a body certified
with the once reads of `cells` at `counted` over the top-half primitives with the partial
applications at the arities of `P` (`callees`), every body passes `ContractLine.check excluded
checked` (`ContractLine.checkCounted excluded checked` at `counted = true`, `lines`) and the
primitive calls refine under the tie of the ghost at `functions` (with count steps under
`WithCounts 0` of the tie, `primitiveRuns`), then for
every value `value` of the generated type of each cell (`valueTyped`) the function that
`functions` maps the name of a declaration of `P` to refines its body under the closed calls of
the module and the contracts over the warm cells with the stored values `value`
(`ContractOnceModuleCallRefinesOver counted base`).

It is `contractWarmModuleCallRefinesOver_of_ready` with no ground static (`pointers = []`,
`StaticValues.placed_nil`) at the premise that the cells are warm (`OnceStatics.Warm.warmTransport`,
`OnceStatics.Warm.warmMono`) and their stored values (`OnceStatics.stored_of_mem`), whose names are
those of the cells (`OnceStatics.exists_mem_of_stored`).
-/
theorem contractOnceModuleCallRefinesOver_of_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {counted : Bool} (undeclared : ∀ entry ∈ cells, ∀ d ∈ P, d.name ≠ entry.1)
    (unmapped : ∀ entry ∈ cells, functions entry.1 = none)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap), ∀ d ∈ P,
        ∃ callee : GeneratedCallee program
            (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
              (MpzGhost.withWord entry entryHeap)),
          callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
            functions d.name = some callee.lowered.function ∧
            (∀ cellEntry ∈ cells, ∀ info cName,
              Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            CalleeBodyReadyWith certified program
              (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee
              counted [] cells false false callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        (bif counted then ContractLine.checkCounted excluded checked code
          else ContractLine.check excluded checked code) = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (primitiveRuns :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineAt
          (bif counted then WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)
            else MpzTied (MpzGhost.withWord entry entryHeap) entry) program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))
          projectionIds P functions Source.Model.prims.call)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractOnceModuleCallRefinesOver counted base program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ P function declaration code := by
  let statics : OnceStatics := ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩
  have cellOf :
      ∀ name, (statics.stored name).isSome = true → ∃ cellEntry ∈ cells, cellEntry.1 = name := by
    intro name stored
    obtain ⟨_, _, found⟩ := OnceStatics.exists_mem_of_stored stored
    obtain ⟨cellEntry, cellMember, same⟩ := List.mem_map.mp found
    exact ⟨cellEntry, cellMember, congrArg Prod.fst same⟩
  exact contractWarmModuleCallRefinesOver_of_ready (pointers := []) checkedProgramInput
    (OnceStatics.Warm.warmTransport _ statics) (OnceStatics.Warm.warmMono _ statics) value
    (fun _ static => nomatch static)
    (fun cellEntry cellMember => by
      obtain ⟨name, type, slot, cell⟩ := cellEntry
      exact OnceStatics.stored_of_mem (statics := statics)
        (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) cellMember))
    (fun name stored d dMember => by
      obtain ⟨cellEntry, cellMember, rfl⟩ := cellOf name stored
      exact undeclared cellEntry cellMember d dMember)
    (fun name stored => by
      obtain ⟨cellEntry, cellMember, rfl⟩ := cellOf name stored
      exact unmapped cellEntry cellMember)
    (fun _ _ _ warmed => warmed)
    (fun entry entryHeap d dMember =>
      let ⟨callee, named, baseContext_eq, functionLookup, externs, ready⟩ :=
        callees entry entryHeap d dMember
      ⟨callee, named, baseContext_eq, functionLookup,
        fun name stored info cName required => by
          obtain ⟨cellEntry, cellMember, rfl⟩ := cellOf name stored
          exact externs cellEntry cellMember info cName required,
        fun _ _ _ _ => StaticValues.placed_nil _ _ _ _ _, ready⟩)
    lines notExtern primitiveRuns valueTyped member isCode mapped

/-- The claim of the contract module route with once reads:
`ContractOnceModuleCallRefinesOver false` at the base runtime `dispatcher program` of every ghost
and `dispatcherIds`, whose runs are in `clightModel program (contractRuntime program entry
entryHeap)` from the caller worlds where the once cells of `statics` are warm. At
`P = [declaration]` it is `ContractOnceCallRefines program statics` by definition. -/
def ContractOnceModuleCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractOnceModuleCallRefinesOver false (fun _ => dispatcher program) program dispatcherIds
    statics P function declaration code

/-- `ContractOnceModuleCallRefines` at the inline-closure header:
`ContractOnceModuleCallRefinesOver false` at the base runtime of `HeaderContractModuleCallRefines`,
the data runtime layers over `dispatcherBase` at the generated-main projection identifiers, whose
runs are in `clightModel program (headerContractRuntime program entry entryHeap)` from the caller
worlds where the once cells of `statics` are warm. At `P = [declaration]` it is
`HeaderContractOnceCallRefines program statics` by definition. -/
def HeaderContractOnceModuleCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractOnceModuleCallRefinesOver false
    (fun _ => DataRuntime dispatcherBase program
      Program.GeneratedMainInlineHeader.identifiers.projection)
    program Program.GeneratedMainInlineHeader.identifiers.projection statics P function declaration
    code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

/-- A member of a module certified with the once reads of a table `cells` gives the premise
`callees` of `EndToEnd.contractOnceModuleCallRefinesOver_of_ready` at its
declaration: the callee `CalleeEntryReady.calleeWith` of the input, as in
`CalleeEntryReady.readyCallee`, whose body is certified with the once reads of `cells` at `counted`
(`bodyReady`) over a function map that maps the
declaration to the function of the input (`lookup`), and whose emitter context calls no cell as a
standard extern (`externs`, which `Closing.Input.of_onceCellsCheck` gives). -/
theorem CalleeEntryReady.onceCallee (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {counted : Bool}
    (lookup : functions input.declaration.name = some input.function)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) counted [] cells
        false false input.code) :
    ∃ callee : GeneratedCallee program runtime, callee.declaration = input.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      functions input.declaration.name = some callee.lowered.function ∧
      (∀ cellEntry ∈ cells, ∀ info cName,
        Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
          info.callMode ≠ .standardExtern cName) ∧
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions callee counted [] cells false false callee.code :=
  ⟨ready.calleeWith body program runtime partialApplicationsReady, rfl, rfl, lookup, externs,
    bodyReady⟩

variable (input) in
/-- `input.contractModuleFunctions members links selection intSelected intIds` at the names other
than those of the entries of the table `cells` of once cells, and none at those: the function map
of `CalleeEntryReady.contractOnceModuleCallRefinesTied_linked`, whose members read the cells through
`Primitives.withWarmCells`. -/
def contractModuleCellFunctions (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if cells.any (·.1 == name) then none
    else input.contractModuleFunctions members links selection intSelected intIds name

/--
**The members of a module with once reads refine under its closed calls and the contracts over
the warm cells, over a runtime that includes the `lean_is_scalar` layer (compiler IR → C refinement under the
contract scope).**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
a runtime `runtime` that includes the `lean_is_scalar` layer (`isScalar`), projection identifiers
`projectionIds`, the slices of the selected contracts, a module `members` none of whose names is a
modeled extern (`notExtern`) and a table `cells` of once cells, none of whose names is a declaration
of the module (`undeclared`): if at every entry world and entry heap every declaration `d` of the
module has a generated callee at `ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)`,
emitted in the context of the function section of `input`, whose lowered function
`input.contractModuleCellFunctions … cells` maps the name of `d` to, whose context calls no cell's
name as a standard extern, with a body certified with the once reads of `cells` over the top-half
primitives with the partial applications at the arities of the module (`callees`), and every body
passes `ContractLine.check excluded []` (`lines`), then for every value `value` of the generated
type of each cell (`valueTyped`) every member refines under the closed calls of the module and the
contracts over the warm cells with the stored values `value`
(`ContractOnceModuleCallRefinesOver false (fun _ => runtime)`).

`contractOnceModuleCallRefinesOver_of_ready` at the base runtime `runtime` of every ghost and at
the primitive calls of `CalleeEntryReady.contractModulePrimitivesRefineAt`, which refine at the map
without the cells since it maps a name only where `input.contractModuleFunctions` maps it to the
same function.
-/
theorem CalleeEntryReady.contractOnceModuleCallRefinesTied_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared : ∀ entry ∈ cells, ∀ d ∈ members.map Input.declaration, d.name ≠ entry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleCellFunctions members links selection intSelected intIds cells
                  d.name = some callee.lowered.function ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)) projectionIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleCellFunctions members links selection intSelected intIds
                  cells)
                callee false [] cells false false callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleCellFunctions members links selection intSelected intIds cells
        declaration.name = some function) :
    ContractOnceModuleCallRefinesOver false (fun _ => runtime) input.program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ (members.map Input.declaration)
      function declaration code := by
  have restricts : ∀ name function,
      input.contractModuleCellFunctions members links selection intSelected intIds cells name =
          some function →
        input.contractModuleFunctions members links selection intSelected intIds name =
          some function := by
    intro name function mapped
    unfold contractModuleCellFunctions at mapped
    split at mapped
    · cases mapped
    · exact mapped
  exact contractOnceModuleCallRefinesOver_of_ready (base := fun _ => runtime) rfl
    undeclared
    (fun entry cellMember => by
      unfold contractModuleCellFunctions
      have named : (cells.any fun cellEntry => cellEntry.1 == entry.1) = true :=
        List.any_eq_true.mpr ⟨entry, cellMember, beq_self_eq_true entry.1⟩
      simp only [named, ↓reduceIte])
    callees lines
    (fun _ found => by
      obtain ⟨member, memberIn, rfl⟩ := List.mem_map.mp found
      exact notExtern member memberIn)
    (fun entry entryHeap name arguments state finalState result typed function found =>
      ready.contractModulePrimitivesRefineAt notExtern links linked isScalar sliced intSliced
        (MpzGhost.withWord_framed entry entryHeap) (fun _ => ⟨entryHeap, rfl⟩) name arguments
        state finalState result typed function (restricts name function found))
    value valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
