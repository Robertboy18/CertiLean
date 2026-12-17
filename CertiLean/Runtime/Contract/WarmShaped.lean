/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.CountedShaped
import CertiLean.Simulation.Concrete.Call.WarmLet
import CertiLean.Simulation.Concrete.Call.EntriesKnot

/-!
# The contract claim of a shaped body without self tail calls that reads statics and once cells

`SelfTailCallee.countedShapedOnCallRefinesAt` (`Runtime/Contract/CountedShaped.lean`) closes a
counted shaped body into a contract claim from every caller world, but only for a body certified
with no ground static and no once cell (`CountedShapedReadyOn`): its self tail calls restart the
body at every root frame, where no once cell need be filled. This module states the claim of a
body certified with a table of ground statics and a table of once cells
(`CountedShapedReadyAt … statics.pointers cells … false`, so its arms make no self tail call),
from the caller worlds whose statics are placed and whose once cells are warm:

* `GeneratedCallee.warmShapedCallRefinesAt`: in the model of the closed calls of
  `[callee.declaration]` over primitives whose calls of the names of both tables keep the state
  and return the stored values, every terminating run of the body from shaped arguments is a
  `ClightCallRunAtWarm (WithCounts 0 good)` of the generated function, at the premise that the
  statics are placed (`StaticValues.PlacedAt`) and the cells are warm (`OnceStatics.Warm`). The
  body simulation is `CountedShapedReadyAt.countedRecursiveAt` at the root frame of the caller
  world, where the cells are filled (`RootFrame.OnceFilled.of_warm`), and the call is
  `ClightCallRunAt.of_locatedRecursiveOn_warm`.

It holds for every program, every table of statics, every table of once cells and every stored
value of the types of the cells.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

section WarmShaped

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- A call of the closed calls of `[declaration]` over `primitives`, restricted to shaped
arguments, of a name other than the declaration's is a call of `primitives`. -/
theorem shapedCalls_closeCalls_of_ne {declaration : Decl .impure} {signature : ShapeSignature}
    {name : Name} (fresh : name ≠ declaration.name) {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      shapedCalls [declaration] signature (primitives.closeCalls [declaration]).call name
        arguments state finalState result) :
    primitives.call name arguments state finalState result :=
  (Source.closedCall_cases call.1).resolve_right fun ⟨_, member, named, _⟩ =>
    fresh (by rw [← List.mem_singleton.1 member]; exact named.symm)

/--
**The contract claim of a counted shaped body without self tail calls that reads ground statics
and once cells.** A body of the generated function of `callee` certified by
`CountedShapedReadyAt … statics.pointers cells claims … false` (no self tail call; its `body`
arms may read the ground statics of `statics` and the once cells of `cells`) for the module
`[callee.declaration]` over `primitives` with the partial applications at its arity and the
function map `functions`, whose `body` arms pass `ContractLine.checkCounted excluded checked`, at
the parameter shapes of the declaration under `signature` (`ready`), in a module whose bodies pass
the shape check (`module`) and whose primitives preserve the shapes (`primitiveShaped`, `literal`,
`boxing`), when the primitive calls of the names of `statics` and `cells` are not calls of the
declaration and keep the state and return the stored values (`staticReads`, `onceReads`), every
stored value of a cell has the type of the cell (`valueTyped`) and the `lean_obj_tag` callee runs
on the discriminant of every object `cases` at every claimed shape (`tagRuns`): every terminating
run of the body from arguments of the parameter types and shapes, bound in the frame
`Source.Model.enter state` of a state below its heap frontier, in the model of the closed calls of
`[callee.declaration]` over `primitives`, gives a `ClightCallRunAtWarm (WithCounts 0 good)` of the
generated function from `state` to `Source.Model.leave state bodyState`, from every caller world
whose statics are placed (`StaticValues.PlacedAt`) and whose cells hold their stored values
(`OnceStatics.Warm`), for every `good` with the laws of the contract line (`keeps`,
`keepsIncrement`, `keepsStore`, `keepsPreserve`, `keepsLet`), when the closed calls of every call
relation refine under `WithCounts 0 good` (`refined`) and the map does not map the declaration
(`unmapped`).

The body is `CountedShapedReadyAt.countedRecursiveAt` at the root frame of the caller world,
whose statics are placed there by `StaticValues.PlacedAt.transport` and whose cells are filled by
`RootFrame.OnceFilled.of_warm`; a call of a name of the tables is a primitive call
(`shapedCalls_closeCalls_of_ne`). The call is `ClightCallRunAt.of_locatedRecursiveOn_warm` under
the shaped closed calls (`HeapInvariant.exec_shapedCalls`), whose entry premise holds after the
binding of the parameters (`CountsReady.of_bindParams`, `TieKeeps.preserve`). It holds for every
program, every pair of tables and every stored value.
-/
theorem GeneratedCallee.warmShapedCallRefinesAt (callee : GeneratedCallee program runtime)
    {claims : ObjectShape → Prop}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])))
    (primitiveShaped : CallsShaped [callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])).call)
    (module : ModuleShaped [callee.declaration] signature)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])))
            [callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CallsRefineAt (WithCounts 0 good) program runtime projectionIds [callee.declaration]
            functions R)
    (unmapped : functions callee.declaration.name = none)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    {statics : StaticValues} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue}
    (staticReads :
      ∀ entry ∈ statics.pointers, entry.1 ≠ callee.declaration.name ∧
        ∀ {arguments state finalState result}, primitives.call entry.1 arguments state finalState
          result → finalState = state ∧ result = statics.value entry.1)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (onceReads :
      ∀ entry ∈ cells, entry.1 ≠ callee.declaration.name ∧
        ∀ {arguments state finalState result}, primitives.call entry.1 arguments state finalState
          result → finalState = state ∧ result = value entry.1)
    {excluded : List Name} {checked : List (Decl .impure)}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds [callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) functions
        callee statics.pointers cells claims (signature.locals callee.declaration.name) false
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) callee.code) :
    ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState bodyState : CertiLean.Runtime.State)
      (result : CertiLean.Runtime.Value),
      ParametersTyped callee.declaration.params.toList arguments →
      ParametersShaped (signature.locals callee.declaration.name) state.heap
        callee.declaration.params.toList arguments →
      state.HeapBelowNext →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls [callee.declaration]))
          callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls [callee.declaration])) JoinEnv.empty
          entryState callee.code (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good)
        (fun reserved allocation memory =>
          statics.PlacedAt callee.directContext program.input reserved allocation memory ∧
            (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
              program.input reserved allocation memory)
        program runtime projectionIds callee.lowered.function
        (GeneratedValueType · callee.declaration.type) arguments state
        (Source.Model.leave state bodyState) result := by
  intro arguments state entryState bodyState result typedArguments shaped below bound execution
  have restricted :=
    HeapInvariant.exec_shapedCalls
      (primitives := primitives.closeCalls [callee.declaration])
      (result := signature.result callee.declaration.name) literal ⟨boxing.box, boxing.unbox⟩
      (closedCall_callsShaped literal boxing primitiveShaped module) execution
      (module _ (List.mem_singleton.mpr rfl) _ callee.value)
      (HeapInvariant.bindParams_enter shaped below bound)
  have boundHeap := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid warmed related casted
  exact ClightCallRunAt.of_locatedRecursiveOn_warm callee
    (primitives :=
      { primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]) with
        call := shapedCalls [callee.declaration] signature
          (primitives.closeCalls [callee.declaration]).call })
    (good := WithCounts 0 good) (pre := WithCounts 0 good) (premise := WithCounts 0 good)
    (warm := fun reserved allocation memory =>
      (statics.PlacedAt callee.directContext program.input reserved allocation memory ∧
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
          program.input reserved allocation memory) ∧
        ∀ block, reserved block → memory.validBlock block)
    (invariant := some (HeapInvariant (signature.locals callee.declaration.name)))
    (fun _ _ _ _ ⟨⟨placed, cellsWarm⟩, valid⟩ _ allocated _ extension =>
      ready.countedRecursiveAt checkedProgramInput baseContext_eq
        (fun _ _ _ _ _ call => Source.Model.closedCall_withArrayCalls call.1)
        keeps keepsIncrement keepsStore keepsPreserve keepsLet
        (refined _ fun _ _ _ _ _ call => call.1)
        (CallsRefineWith.entries_of_unmapped
          (run := ClightCallRunAt (WithCounts 0 good) program runtime projectionIds)
          (fun _ member => by rw [List.mem_singleton.1 member]; exact unmapped)
          (refined _ fun _ _ _ _ _ call => call.1))
        (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) fun _ _ _ _ _ call => call.1)
        tagRuns callee.returnTypesReady allocated
        (placed.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
        (fun entry member _ _ _ _ call =>
          (staticReads entry member).2
            (shapedCalls_closeCalls_of_ne (staticReads entry member).1 call))
        valueTyped
        (fun member _ _ initSymbol =>
          RootFrame.OnceFilled.of_warm
            (cellsWarm.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
            (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) valid
            initSymbol)
        (fun entry member _ _ _ _ call =>
          (onceReads entry member).2
            (shapedCalls_closeCalls_of_ne (onceReads entry member).1 call))
        (fun tails => nomatch tails))
    ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])))
        (shapedCalls [callee.declaration] signature
          (primitives.closeCalls [callee.declaration]).call) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])))
        (primitives.closeCalls [callee.declaration]).call _ _ _).symm.trans bound))
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (fun _ _ _ _ _ => HeapInvariant.bindParams_enter shaped below bound)
    (fun _ _ _ _ _ entryRelation both extension preserved =>
      ⟨both.1.of_bindParams entryRelation bound extension preserved,
        keeps.heap (keeps.preserve both.2 entryRelation extension preserved) boundHeap⟩)
    restricted (fun _ _ both => ⟨both.1, keeps.heap both.2 rfl⟩) reserved allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary relation holds
    reservedValid ⟨warmed, reservedValid⟩
    (related.nonvoid (bindParams_length_eq_of_some bound) callee.parameters_length casted) casted

/--
**The counted shaped bodies of a module with ground and once reads refine from warm caller
worlds.** Let every declaration `d` of `P` have a generated callee whose function `functions` maps
`d` to, whose ground statics `pointers` are placed at every warm caller world, and whose body is
certified by `CountedShapedReadyAt … pointers cells claims (signature.locals d.name) false` (no
self tail call; its `body` arms pass `ContractLine.checkCounted excluded checked` and may read the
ground statics and the once cells of `cells`), at a predicate `warm` of the caller worlds that
later worlds keep (`transport`, `mono`) and at which the cells hold their stored values
(`cellsWarm`) of their types (`valueTyped`). Then, for every `good` with the laws of the contract
line, at every call relation `R` within the closed calls of `P` over `primitives` with the `Array`
calls (`closed`) whose calls of the operations of the table refine (`arrays`), whose calls of the
names of both tables keep the state and return the stored values (`staticReads`, `onceReads`),
and whose typed calls of the declarations of `P` refine at `ClightCallRunAtWarm (WithCounts 0 good)
warm` from the arguments that their C functions take (`refined`), when the `lean_obj_tag` callee
runs on the discriminant of every object `cases` at every claimed shape (`tagRuns`): every
terminating run of the body of a declaration of `P` under `R`, from arguments of the parameter
types and of the parameter shapes of `signature`, bound in the frame `Source.Model.enter state` of
a state below its heap frontier, refines at `ClightCallRunAtWarm (WithCounts 0 good) warm` from
the arguments of its parameters that are not void.

The body simulation is `CountedShapedReadyAt.countedRecursiveAtWithin` at the root of the callee, at
the warm caller worlds of the frame (`RootFrame.WarmWithin`, with its laws
`RootFrame.WarmWithin.existing` and `.assign`), from which the calls of `P` refine
(`ClightCallRunAtWarm.within`, `CallsRefineWith.ofEntries`); the cells are filled there
(`RootFrame.OnceFilled.of_warm`). The call is `ClightCallRunAt.of_locatedRecursiveOn_warm` on the
states of `HeapInvariant (signature.locals d.name)`, which holds at the entry
(`HeapInvariant.bindParams_enter`), with the counts at the entry (`CountsReady.of_bindParams`) as
in `bodiesRefineAtWarm_of_calls`. It holds for every program, every module, every pair of tables
and every such `warm`.
-/
theorem bodiesRefineShapedAtWarm_of_calls
    (checkedProgramInput : program.input = certified.program) {P : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    {claims : ObjectShape → Prop} {signature : ShapeSignature}
    {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CountedShapedReadyAt certified program runtime projectionIds P primitives functions
            callee pointers cells claims (signature.locals d.name) false
            (fun leaf => ContractLine.checkCounted excluded checked leaf = true) callee.code)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    (arrays :
      ∀ directContext caller,
        TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
          projectionIds P primitives directContext caller R)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result → finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result → finalState = state ∧ result = value entry.1)
    (refined :
      CallsRefineWith
        (fun name => EntriesRun
          (ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds) P name)
        P functions R) :
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
        state.HeapBelowNext →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
          (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state
          (Source.Model.leave state bodyState) result := by
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length := fun d member _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _, _⟩ := callees d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  intro d member code isCode function mapped arguments state entryState result bodyState typed
    shaped below bound execution reserved allocation memory argumentValues caller callerLocals
    callerTemps continuation temporary relation holds reservedValid warmed related casted
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, placed, ready⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases isCode.symm.trans callee.value
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  exact
    ClightCallRunAt.of_locatedRecursiveOn_warm callee (primitives := { primitives with call := R })
      (good := WithCounts 0 good) (pre := WithCounts 0 good) (premise := WithCounts 0 good)
      (warm := fun reserved allocation memory =>
        warm reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
      (invariant := some (HeapInvariant (signature.locals callee.declaration.name)))
      (fun reserved _ memory _ ⟨callerWarm, valid⟩ entryLocals allocated rootAllocation
          extension =>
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
        ready.countedRecursiveAtWithin checkedProgramInput baseContext_eq closed keeps
          keepsIncrement keepsStore keepsPreserve keepsLet
          (within := RootFrame.WarmWithin warm reserved memory callee.declaration.type entryLocals
            rootAllocation)
          (CallsRefineWith.ofEntries
            (run := fun function resultTyped arguments =>
              ClightCallRunAt _ program runtime projectionIds function resultTyped arguments)
            (fun _ _ _ _ _ _ _ length filtered ran =>
              ClightCallRunAt.allArguments length filtered ran)
            length warmEntries)
          warmEntries (arrays _ _) tagRuns callee.returnTypesReady allocated (placed rootWarm)
          staticReads valueTyped
          (fun member _ _ initSymbol =>
            RootFrame.OnceFilled.of_warm (cellsWarm rootWarm)
              (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) valid
              initSymbol)
          onceReads
          (fun _ _ _ _ _ _ extension existing within =>
            RootFrame.WarmWithin.existing extension existing within)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ lookup assignment within =>
            RootFrame.WarmWithin.assign lookup assignment within)
          (fun _ _ _ premises extension preserved => ⟨premises, rootWarm, extension, preserved⟩)
          (fun tails => nomatch tails))
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
        bound)
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ _ _ => HeapInvariant.bindParams_enter shaped below bound)
      (fun _ _ _ _ _ entryRelation both extension preserved =>
        ⟨both.1.of_bindParams entryRelation bound extension preserved,
          keeps.heap (keeps.preserve both.2 entryRelation extension preserved) boundHeap⟩)
      execution (fun _ _ both => ⟨both.1, keeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid ⟨warmed, reservedValid⟩ related casted

/--
**The counted shaped members of a module with ground and once reads run from warm caller worlds
with the calls of the module closed.** Under the premises of `bodiesRefineShapedAtWarm_of_calls`
on the callees, `good` and `warm` over the primitives with the partial applications at the arities
of `P`, in a module whose bodies pass the shape check under `signature` (`module`) and whose
primitives keep the shapes (`literal`, `boxing`, `primitiveCalls`), when every closed call of the
name of a ground static (`staticReads`) or of a cell (`onceReads`) leaves the state unchanged and
returns its value, no primitive call is at the name of a declaration of `P` (`outside`) and the
typed primitive calls refine under `WithCounts 0 good` (`primitiveRuns`): every terminating run of
the body `code` of a declaration `d` of `P` in the model of `primitives.closeCalls P`, entered with
arguments of the parameter types and shapes of `d` bound in the frame `Source.Model.enter state`
of a state below its heap frontier, is a `ClightCallRunAtWarm (WithCounts 0 good) warm` of the
function that `functions` maps the name of `d` to, from `state` to
`Source.Model.leave state bodyState`.

The run under the closed calls is a run under their calls on shaped arguments
(`HeapInvariant.exec_shapedCalls`). Those calls refine by the call knot on shaped arguments
(`callsRefineShapedWith_closeCalls`) at the run from the arguments that the C functions take
(`EntriesRun`): the primitive calls refine from every warm caller world and, being at no name of
`P`, at the entries (`CallsRefineWith.entries`); the bodies refine on shaped arguments
(`BodiesRefineShapedWith.of_module`) by `bodiesRefineShapedAtWarm_of_calls` at every call relation
within the closed calls, which is within those with the `Array` calls
(`closedCall_withArrayCalls`) and where no call of the table runs
(`TableCallsRefineAt.of_closedCall`). The body of `d` is then `bodiesRefineShapedAtWarm_of_calls`
under the shaped closed calls, from the non-void entries of the arguments, which is the run from
all of them (`ClightCallRunAtWarm.allArguments`). It holds for every program, every module, every
pair of tables and every such `warm`.
-/
theorem closedCallRunShapedAtWarm_of_ready
    (checkedProgramInput : program.input = certified.program) {P : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    {claims : ObjectShape → Prop} {signature : ShapeSignature}
    {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CountedShapedReadyAt certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee pointers cells
            claims (signature.locals d.name) false
            (fun leaf => ContractLine.checkCounted excluded checked leaf = true) callee.code)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    (literal :
      CertiLean.Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing :
      CertiLean.Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (primitiveCalls :
      CallsShaped P signature (primitives.withPartialApply (GlobalInfo.ofDecls P)).call)
    (module : ModuleShaped P signature)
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
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions primitives.call)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (isCode : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
      state.HeapBelowNext →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) d.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
        (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
        result := by
  intro arguments state entryState result bodyState typed shaped below bound execution
  have bodies := fun
      {R : Source.CallRel
        (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))}
      (closed :
        ∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) =>
    bodiesRefineShapedAtWarm_of_calls (R := R) checkedProgramInput value callees keeps
      keepsIncrement keepsStore keepsPreserve keepsLet transport mono valueTyped cellsWarm tagRuns
      (fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
      (fun _ _ => TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
      (fun entry member _ _ _ _ call => staticReads entry member (closed _ _ _ _ _ call))
      (fun entry member _ _ _ _ call => onceReads entry member (closed _ _ _ _ _ call))
  have refined :=
    callsRefineShapedWith_closeCalls
      (run := fun name => EntriesRun
        (ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds) P name)
      (fun _ _ _ _ _ _ _ _ weaken entries =>
        EntriesRun.imp entries fun _ run reserved allocation memory argumentValues caller
            callerLocals callerTemps continuation temporary relation holds reservedValid warmed
            related casted =>
          let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
              finalGood, valueRelated, resultTyped⟩ :=
            run reserved allocation memory argumentValues caller callerLocals callerTemps
              continuation temporary relation holds reservedValid warmed related casted
          ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
            finalGood, valueRelated, weaken resultTyped⟩)
      (CallsRefineWith.shaped
        (CallsRefineWith.entries
          (run := ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds)
          outside
          (CallsRefineWith.imp
            (run := fun _ function resultTyped arguments =>
              ClightCallRunAt (WithCounts 0 good) program runtime projectionIds function
                resultTyped arguments)
            primitiveRuns fun _ _ _ _ _ _ _ run reserved allocation memory argumentValues caller
                callerLocals callerTemps continuation temporary relation holds reservedValid _
                related casted =>
              run reserved allocation memory argumentValues caller callerLocals callerTemps
                continuation temporary relation holds reservedValid related casted)))
      (BodiesRefineShapedWith.of_module literal boxing primitiveCalls module
        fun R closed refined d member body value function mapped arguments state entryState
            result bodyState typed shaped below bound execution =>
          .inl ⟨d, member, rfl, bodies closed refined d member body value function mapped
            arguments state entryState result bodyState typed shaped below bound execution⟩)
  have restricted :=
    HeapInvariant.exec_shapedCalls (primitives := primitives.closeCalls P) literal
      ⟨boxing.box, boxing.unbox⟩ (closedCall_callsShaped literal boxing primitiveCalls module)
      execution (module d member code isCode) (HeapInvariant.bindParams_enter shaped below bound)
  have length : (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
      function.parameters.length := by
    obtain ⟨callee, rfl, _, functionLookup, _, _⟩ := callees d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  exact ClightCallRunAtWarm.allArguments (bindParams_length_eq_of_some bound) length
    (bodies (R := shapedCalls P signature (primitives.closeCalls P).call)
      (fun _ _ _ _ _ call => call.1) refined d member code isCode function mapped arguments state
      entryState result bodyState typed shaped below
      ((Source.bindParams_withCall
          (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (primitives.closeCalls P).call _ _ _).symm.trans bound)
      restricted)

end WarmShaped

end CertiLean.CompCert.V318.Concrete.Runtime
