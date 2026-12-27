/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.OnceModule
public import CertiLean.EndToEnd.Certify.ArrayClosing
public import CertiLean.EndToEnd.Closing.Ground
public import CertiLean.EndToEnd.Closing.Ground.String

/-!
# The claim of a body with `Array` calls that reads statics

A body that reads a static (`CalleeBodyReadyAt … pointers`, the `groundRead` case) refines only
from the caller worlds that place the table of its statics (`StaticCallRefines`), and a body that
calls an operation of the `Array` table refines only at the source model with the `Array` calls
under the tie of the array route (`ArrayCallRefines`). A body that does both, as a comparison of
its argument with closed strings (`String.decEq` after the reads of the strings), has the claim
of both: the source model is that of the statics with the `Array` calls, the C side is the run
under the tie of the array route from the caller worlds that place the table.

* `ArrayStaticModuleCallRefinesAt`: the claim of a declaration of a module at a runtime and
  projection naming, over the statics with source values (`Primitives.withWarmCells
  StaticValues.stored`) with the `Array` calls under the calls of the module, as a
  `ClightCallRunAtWarm (RouteTie (StringsDefined program))` from the caller worlds that place the
  table at the signatures of a direct context (`StaticValues.PlacedAt`); `ArrayStaticCallRefinesAt`
  is the claim at the module of one declaration.
* `ArrayGroundCallRefines`: the claim at the runtime of the array route at every ghost
  (`arrayRuntime`) over the ground statics (`Primitives.withGroundStatics`), from the caller
  worlds that place their addresses (`GroundStatics.Placed`).
* `ArrayStaticCallRefines`: `ArrayStaticCallRefinesAt` at the runtime of the array route at every
  ghost and the projection identifiers `dispatcherIds`.
* `ArrayStaticModuleCallRefines`: `ArrayStaticModuleCallRefinesAt` at the runtime of the array
  route at every ghost and the projection identifiers `dispatcherIds`.
* `ArrayGroundStringInitialRefines`: `ArrayGroundCallRefines` at the initial memory of the program,
  with the values of string statics: the world of the initial memory, which places the table
  (`GroundStringInitialWorld`), and the claim at the source addresses of that world.
* `arrayStaticModuleCallRunAt`: **the claim of the certified bodies of a module with `Array` calls
  and static reads**, for every module whose declarations have generated callees with certified
  bodies, every runtime that includes the contracts of `arrayEntries`, every program whose
  definitions at the C names of the operations are their callees and every table of statics that
  the context calls as no standard extern, the function map maps none of and has no name of an
  operation, at every source value of each static. The bodies refine by
  `bodiesRefineAtWarm_withArrayCalls` at the warm premise `StaticValues.PlacedAt` and no once cell;
  the knot is `callsRefineEntriesWith_closeCalls`, whose primitive calls refine because the
  function map maps none of their names.
* `Closing.Input.CalleeEntryReady.arrayStaticCallRunAt`: its instance at the module of one
  declaration whose callee entry is ready and whose table passes `Closing.Input.staticTableCheck`.
* `Closing.Input.CalleeEntryReady.arrayGroundCallRefines`: its instance at the heap values of the
  addresses of a table that passes `Closing.Input.groundTableCheck`
  (`Primitives.withGroundStatics_eq_withWarmCells`, `GroundStatics.placed_iff`), with
  `ArrayCallees.Externals` for the definitions of the operations.
* `Closing.Input.CalleeEntryReady.arrayStaticCallRefines`: its instance at the runtime of the
  array route at every ghost, at the source values of a table of object or scalar statics.
* `Closing.Input.CalleeEntryReady.arrayGroundStringInitialRefines`: `arrayGroundCallRefines` at the
  world of the initial memory (`Closing.Input.groundStringInitialWorld`), for a table of ground
  string statics whose pointer globals pass `Closing.Input.groundReadCheck` and whose strings pass
  `Closing.Input.groundStringCheck`: the program places the table itself.

## Scope

Every input, every program and every table of statics that meets the premises: the theorems are
not about one example.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall (RouteTie CountedTie StringsDefined arrayEntries)

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body `code`
of the declaration `declaration` under the closed calls of the module `P`, over the statics
`statics` with source values and the `Array` calls, under the tie `good`, in the
runtime interface `runtime` at the projection identifiers `projectionIds`: in the model of the
top-half primitives whose calls of the names of `statics` return their values
(`Primitives.withWarmCells statics.stored`), with the calls of the `Array` table
(`Primitives.withArrayCalls`) and whose calls of the declarations of `P` run their bodies
(`Primitives.closeCalls P`), every terminating run of `code` entered with arguments of the
parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to `result` in
`bodyState` is a `ClightCallRunAtWarm good` of `function` from the
caller worlds that place the table at the signatures of the direct context `context`
(`StaticValues.PlacedAt`), from the arguments of the parameters that are not void
(`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState` with `result`, which has
the generated type of the result type of `declaration`.
-/
def ArrayStaticModuleRunsAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (context : Direct.Context)
    (statics : StaticValues) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).withArrayCalls.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).withArrayCalls.closeCalls P))
        .empty entryState code (.returned result bodyState) →
    ClightCallRunAtWarm good (statics.PlacedAt context program.input) program runtime
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/--
`ArrayStaticModuleRunsAt` under the tie of the array route (`RouteTie (StringsDefined program)`):
the claim of a declaration of the module `P` that reads the statics `statics`.
-/
def ArrayStaticModuleCallRefinesAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (context : Direct.Context)
    (statics : StaticValues) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ArrayStaticModuleRunsAt (RouteTie (StringsDefined program)) program runtime projectionIds context
    statics P function declaration code

/--
`ArrayStaticModuleCallRefinesAt` at the module `[declaration]`: the claim of one declaration that
reads the statics `statics`, whose calls of its own name run its body, at the source model of the
statics with the `Array` calls (`(Source.Model.prims.withWarmCells statics.stored).withArrayCalls
.closeCalls [declaration]`), from the caller worlds that place the table at the signatures of the
direct context `context` (`StaticValues.PlacedAt`).
-/
def ArrayStaticCallRefinesAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (context : Direct.Context)
    (statics : StaticValues) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ArrayStaticModuleCallRefinesAt program runtime projectionIds context statics [declaration]
    function declaration code

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body `code`
of the declaration `declaration` with its calls closed, over the ground statics `statics` and the
`Array` calls, under the tie of the array route: at every ghost, in the model of the top-half
primitives whose calls of the names of `statics` read their static objects
(`Primitives.withGroundStatics statics.staticAddress`), with the calls of the `Array` table and
whose calls of `declaration` run its body, every terminating run of `code` entered with arguments
of the parameter types of `declaration` is a `ClightCallRunAtWarm (RouteTie (StringsDefined
program))` of `function` in `clightModel program (arrayRuntime program ghost)` at the projection
identifiers `dispatcherIds`, from the caller worlds in which the table is placed
(`GroundStatics.Placed`), from the arguments of the parameters that are not void, with a result of
the generated type of the result type of `declaration`.
-/
def ArrayGroundCallRefines (program : CheckedProgram) (statics : GroundStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost, ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withGroundStatics statics.staticAddress).withArrayCalls.closeCalls
            [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withGroundStatics statics.staticAddress).withArrayCalls.closeCalls
            [declaration]))
        .empty entryState code (.returned result bodyState) →
    ClightCallRunAtWarm (RouteTie (StringsDefined program)) (statics.Placed program.input) program
      (arrayRuntime program ghost) dispatcherIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body `code`
of the declaration `declaration` with its calls closed, over the statics `statics` with source
values and the `Array` calls, under the tie of the array route, at every ghost: the claim
`ArrayStaticCallRefinesAt` in `clightModel program (arrayRuntime program ghost)` at the projection
identifiers `dispatcherIds`, from the caller worlds that place the table at the signatures of the
direct context `context` (`StaticValues.PlacedAt`).
-/
def ArrayStaticCallRefines (program : CheckedProgram) (context : Direct.Context)
    (statics : StaticValues) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost, ArrayStaticCallRefinesAt program (arrayRuntime program ghost) dispatcherIds
    context statics function declaration code

/--
`ArrayStaticModuleCallRefinesAt` at the runtime of the array route at every ghost and the
projection identifiers `dispatcherIds`: the claim of the declarations of a module `P` that read the
statics `statics`, from the caller worlds that place the table at the signatures of the direct
context `context`.
-/
def ArrayStaticModuleCallRefines (program : CheckedProgram) (context : Direct.Context)
    (statics : StaticValues) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost, ArrayStaticModuleCallRefinesAt program (arrayRuntime program ghost)
    dispatcherIds context statics P function declaration code

/--
The claim of the declarations of a module `P` with `Array` calls and count steps that read the
statics `statics`: `ArrayStaticModuleRunsAt` under the tie of the array route and the counts
(`CountedTie True (StringsDefined program)`) at the runtime of the array route at every ghost and
the projection identifiers `dispatcherIds`, from the caller worlds that place the table at the
signatures of the direct context `context`.
-/
def CountedArrayStaticModuleCallRefines (program : CheckedProgram) (context : Direct.Context)
    (statics : StaticValues) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost, ArrayStaticModuleRunsAt (CountedTie True (StringsDefined program)) program
    (arrayRuntime program ghost) dispatcherIds context statics P function declaration code

/--
The claim of a body with `Array` calls that reads ground string statics, at the initial memory of
the program: `program` has an initial memory `memory`, and for some source addresses `address` of
the names of `pointers`, world `allocation` and text `text` the facts of the world of the initial
memory with the values of the statics hold (`GroundStringInitialWorld`: the table is placed in
`memory`, and the source state `GroundStatics.initialSource` with that text is related to the world
and holds, at the address of each static, the ground string object of its string, whose bytes the
block of that address holds), and the Clight function `function` refines the body `code` of
`declaration` over the ground statics at those addresses with the `Array` calls, under the tie of
the array route, from every caller world that places the table (`ArrayGroundCallRefines`), the
world of the initial memory among them.
-/
def ArrayGroundStringInitialRefines (program : CheckedProgram)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (text : SourceAddress → String),
      GroundStringInitialWorld program declarations pointers strings memory address allocation
          text ∧
        ArrayGroundCallRefines program ⟨pointers, address⟩ function declaration code

/--
**The certified bodies of a module with `Array` calls that read statics refine under a tie.**

For a checked program assembled from `certified` (`checkedProgramInput`), a direct context
`context` with the function signatures of the certificate's context (`contextInfo`), a table
`pointers` of statics none of whose names the context calls as a standard extern (`externs`), the
function map maps (`unmappedStatic`) or is the name of an operation (`apart`), and a module `P`
each of whose declarations has a generated callee, which `functions` maps its name to, with a body
certified at the table at `counted` over the top-half primitives with the partial applications at
the arities of `P` (`CalleeBodyReadyAt … counted pointers`, `callees`) that passes
`ContractLine.checkCounted excluded checked` with count steps and `ContractLine.check excluded
checked` without (`lines`), in a function map that maps no name of a modeled extern (`notExtern`)
and no name of an operation (`notArray`), under a tie `good` with the laws of `TieKeeps` (`keeps`)
and with count steps those of the counts (`counts`), at which the calls of the operations of the
`Array` table refine at every call relation within the closed calls of `P` (`arrays`, under
`WithCounts 0 good` with count steps): for every source value `value` of each name of the table,
every declaration of `P` whose name `functions` maps to `function` refines its body over the table
with those values and the `Array` calls under the calls of `P` from every caller world that places
them at the signatures of `context` (`ArrayStaticModuleRunsAt` at `good`, at `WithCounts 0 good`
with count steps). A body may call a declaration of `P`.

The bodies hold over the primitives that read the table (`CalleeBodyReadyWith.withWarmCells`, at
the signatures of each callee's context, which has those of `context`); they refine by
`bodiesRefineAtWarm_withArrayCalls` at the warm premise `StaticValues.PlacedAt` at `context`, which
passes to later worlds and larger sets of reserved blocks and to the context of each callee
(`StaticValues.PlacedAt.of_functionInfo`), and no once cell, with the calls of the operations of
`arrays` and the reads of the table, which are no call of an operation (`apart`) nor of a
declaration of `P` (whose names `functions` maps); the knot is `callsRefineEntriesWith_closeCalls`,
whose primitive calls refine because `functions` maps no name of a static, of a modeled extern or
of an operation.
-/
theorem arrayStaticModuleRunAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program) {context : Direct.Context}
    (contextInfo : context.functionInfo = (resolved.context runtimeBoundary).functionInfo)
    {pointers : List (Name × Clight.Ident)}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyAt certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee counted
          pointers callee.code)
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
    (arrays :
      ∀ (primitives : CertiLean.Runtime.Primitives)
        (R : Source.CallRel (CertiLean.Runtime.model primitives)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table
            (bif counted then WithCounts 0 good else good) program runtime projectionIds P
            primitives directContext caller R)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    (externs :
      ∀ entry ∈ pointers, ∀ info cName,
        Direct.requireFunction context entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (unmappedStatic : ∀ entry ∈ pointers, functions entry.1 = none)
    (apart :
      ∀ entry ∈ pointers, entry.1 ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (value : Name → SourceValue)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ArrayStaticModuleRunsAt (bif counted then WithCounts 0 good else good) program runtime
      projectionIds context ⟨pointers, value⟩ P function declaration code := by
  have unmappedStored : ∀ name, ((StaticValues.mk pointers value).stored name).isSome = true →
      functions name = none := fun name found => by
    obtain ⟨identifier, entryMember⟩ := StaticValues.exists_mem_of_stored found
    exact unmappedStatic _ entryMember
  have required : ∀ callee : GeneratedCallee program runtime,
      callee.baseContext = resolved.context runtimeBoundary → ∀ name,
        Direct.requireFunction callee.directContext name = Direct.requireFunction context name := by
    intro callee baseContext_eq name
    have infoEq : callee.directContext.functionInfo = context.functionInfo := by
      rw [callee.context_eq, baseContext_eq, contextInfo]
    unfold Direct.requireFunction
    rw [infoEq]
  have bodies :
      BodiesRefineEntriesWith
        (ClightCallRunAtWarm (bif counted then WithCounts 0 good else good)
          ((StaticValues.mk pointers value).PlacedAt context program.input)
          program runtime projectionIds)
        P
        (((Source.Model.prims.withWarmCells
          (StaticValues.mk pointers value).stored).withArrayCalls).withPartialApply
            (GlobalInfo.ofDecls P))
        functions :=
    bodiesRefineAtWarm_withArrayCalls (certified := certified)
      (primitives := (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls P)).withWarmCells (StaticValues.mk pointers value).stored)
      (cells := []) checkedProgramInput value
      (fun d inP => by
        obtain ⟨callee, named, baseContext_eq, lookup, ready⟩ := callees d inP
        exact ⟨callee, named, baseContext_eq, lookup,
          fun _ _ _ placed entry entryMember => by
            obtain ⟨block, word, symbol, reservedBlock, typed, load, related⟩ :=
              placed entry entryMember
            exact ⟨block, word, symbol, reservedBlock, fun info found =>
              typed info (by rw [← required callee baseContext_eq]; exact found), load, related⟩,
          CalleeBodyReadyWith.withWarmCells (stored := (StaticValues.mk pointers value).stored)
            (fun name info cName found found' => by
              obtain ⟨identifier, entryMember⟩ := StaticValues.exists_mem_of_stored found
              exact externs _ entryMember info cName
                (by rw [← required callee baseContext_eq]; exact found'))
            unmappedStored ready⟩)
      lines keeps counts
      (StaticValues.PlacedAt.warmTransport _ _ _) (StaticValues.PlacedAt.warmMono _ _ _)
      (fun _ member => nomatch member) (fun _ _ _ _ => OnceStatics.warm_nil _ _ _ _ _)
      (fun R closed directContext caller => arrays _ R closed directContext caller)
      (fun entry entryMember _ _ _ _ call => by
        obtain ⟨name, identifier⟩ := entry
        rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
        · rcases prim with warmCall | ⟨op, named, -⟩
          · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
              (StaticValues.stored_of_mem entryMember) warmCall
          · exact (apart _ entryMember
              (named ▸ List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op))).elim
        · obtain ⟨callee, -, -, lookup, -⟩ := callees d dMember
          have unmappedName := unmappedStatic _ entryMember
          rw [← named] at unmappedName
          rw [unmappedName] at lookup
          cases lookup)
      (fun _ member => nomatch member)
  have unmapped : ∀ name arguments state finalState result,
      ((Source.Model.prims.withWarmCells
          (StaticValues.mk pointers value).stored).withArrayCalls).call name arguments state
          finalState result →
        functions name = none := by
    intro name _ _ _ _ call
    rcases call with warmCall | ⟨op, named, -⟩
    · cases found : (StaticValues.mk pointers value).stored name with
      | some _ => exact unmappedStored name (by rw [found]; rfl)
      | none =>
          rw [CertiLean.Runtime.Primitives.withWarmCells_call_other found] at warmCall
          exact notExtern name (Source.Model.Prim.mem_primNames warmCall)
    · exact named ▸ notArray op
  have entries :
      CallsRefineWith
        (fun name => EntriesRun
          (ClightCallRunAtWarm (bif counted then WithCounts 0 good else good)
            ((StaticValues.mk pointers value).PlacedAt context program.input)
            program runtime projectionIds)
          P name)
        P functions
        (((Source.Model.prims.withWarmCells
          (StaticValues.mk pointers value).stored).withArrayCalls).closeCalls P).call :=
    callsRefineEntriesWith_closeCalls
      (fun _ _ _ _ _ _ _ weaken run reserved allocation memory argumentValues caller callerLocals
          callerTemps continuation temporary relation holds reservedValid warmed related casted =>
        let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
            finalGood, valueRelated, resultTyped⟩ :=
          run reserved allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary relation holds reservedValid warmed related casted
        ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
          finalGood, valueRelated, weaken resultTyped⟩)
      (fun name _ _ _ _ call _ called => by
        rw [unmapped name _ _ _ _ call.2] at called
        cases called)
      bodies
  intro arguments state entryState result bodyState typed bound execution
  exact bodies
    (((Source.Model.prims.withWarmCells
      (StaticValues.mk pointers value).stored).withArrayCalls).closeCalls P).call
    (fun _ _ _ _ _ call => call) entries declaration member code isCode function mapped arguments
    state entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (((Source.Model.prims.withWarmCells
          (StaticValues.mk pointers value).stored).withArrayCalls).withPartialApply
            (GlobalInfo.ofDecls P)))
      (((Source.Model.prims.withWarmCells
        (StaticValues.mk pointers value).stored).withArrayCalls).closeCalls P).call
      _ _ _).symm.trans bound)
    execution

/--
**The claim of the certified bodies of a module with `Array` calls that read statics.**

`arrayStaticModuleRunAt` without count steps under the tie of the array route
(`RouteTie.keeps`), in a program whose definitions at the identifiers of the C names of the
operations of the table are their callees (`defines`) and that defines no owned read (`notOwned`),
at a runtime that includes the contracts of `arrayEntries` at a ghost `ghost` (`includes`): the
calls of the operations refine by `RouteTie.arrayCallsRefineAt`, and every declaration of `P` whose
name `functions` maps to `function` refines its body over the table with the values `value` and the
`Array` calls under the calls of `P` from every caller world that places them at the signatures of
`context` (`ArrayStaticModuleCallRefinesAt`).
-/
theorem arrayStaticModuleCallRunAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program) {context : Direct.Context}
    (contextInfo : context.functionInfo = (resolved.context runtimeBoundary).functionInfo)
    {pointers : List (Name × Clight.Ident)}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyAt certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee false
          pointers callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined program)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    (externs :
      ∀ entry ∈ pointers, ∀ info cName,
        Direct.requireFunction context entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (unmappedStatic : ∀ entry ∈ pointers, functions entry.1 = none)
    (apart :
      ∀ entry ∈ pointers, entry.1 ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (value : Name → SourceValue)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ArrayStaticModuleCallRefinesAt program runtime projectionIds context ⟨pointers, value⟩ P
      function declaration code :=
  arrayStaticModuleRunAt (counted := false) checkedProgramInput contextInfo callees lines
    (RouteTie.keeps _ projectionIds) (fun counted => nomatch counted)
    (fun _ _ closed _ _ => RouteTie.arrayCallsRefineAt includes defines closed notOwned) notExtern
    notArray externs unmappedStatic apart value member isCode mapped

namespace Closing.Input

variable {input : Input}

/--
**The claim of a certified body with `Array` calls that reads statics.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a
runtime `runtime` that includes the contracts of `arrayEntries` at a ghost `ghost` (`includes`), a
program whose definitions at the identifiers of the C names of the operations of the table are
their callees `callee op` (`defines`) and that defines no owned read (`notOwned`), a declaration
whose name is no name of an operation (`notArray`) and a table `pointers` of statics that passes
`staticTableCheck` and none of whose names is the name of an operation (`apart`): if the body
`input.code` is certified at the table over the generated callee of the declaration at `runtime`
and `projectionIds` for the top-half primitives with the partial applications at the arities of
the declaration and the function map `input.functions` (`CalleeBodyReadyAt`) and passes
`ContractLine.check excluded`, then for every source value `value` of each name of the table it
refines over the table with those values and the `Array` calls under the tie of the array route
from every caller world that places them at the signatures of the context of the declaration
(`ArrayStaticCallRefinesAt`).

`arrayStaticModuleCallRunAt` at the module `[input.declaration]`: `staticTableCheck` gives that the
context calls no name of the table as a standard extern and that no name of the table is the
declaration's, which `input.functions` maps alone (`CalleeEntryReady.functions_unmapped`).
-/
theorem CalleeEntryReady.arrayStaticCallRunAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ input.program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {pointers : List (Name × Clight.Ident)} (checked : input.staticTableCheck pointers = true)
    (apart :
      ∀ entry ∈ pointers, entry.1 ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program runtime projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee body input.program runtime) false pointers input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    (value : Name → SourceValue) :
    ArrayStaticCallRefinesAt input.program runtime projectionIds input.directContext
      ⟨pointers, value⟩ input.function input.declaration input.code := by
  obtain ⟨own, externs⟩ := of_staticTableCheck checked
  exact arrayStaticModuleCallRunAt (certified := input.programCertificate) rfl rfl
    (fun d member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨ready.callee body input.program runtime, rfl, rfl, ite_eq_left rfl, bodyReady⟩)
    (fun d member code value => by
      rw [List.mem_singleton] at member
      subst member
      cases value.symm.trans ready.value
      exact line)
    includes defines notOwned (ready.functions_unmapped notArray).1
    (ready.functions_unmapped notArray).2 externs
    (fun entry member => ite_eq_right fun same => own _ member same) apart value
    (List.mem_singleton_self _) ready.value (ite_eq_left rfl)

/--
**The claim of a certified body with `Array` calls that reads ground statics.**

`CalleeEntryReady.arrayStaticCallRunAt` at the heap values of the addresses of the table
(`GroundStatics.values`), at the runtime of the array route at every ghost
(`ContractLayer.includesOf_union`), when the definitions of the program at the operations are the
externals of the table (`ArrayCallees.Externals`, which gives `defines` by
`ArrayCallees.Externals.defines`) and the table passes `groundTableCheck`: for every source
address of each name of the table, the body refines over the ground statics with the `Array` calls
(`ArrayGroundCallRefines`). The primitives are those of the heap values
(`Primitives.withGroundStatics_eq_withWarmCells`, `GroundStatics.values_stored`), and a world
that places the addresses places their heap values (`GroundStatics.placed_iff`) at the signatures
of the context, which gives each name only object signatures (`objects_of_groundTableCheck`,
`StaticValues.Placed.placedAt`).
-/
theorem CalleeEntryReady.arrayGroundCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {pointers : List (Name × Clight.Ident)} (checked : input.groundTableCheck pointers = true)
    (apart :
      ∀ entry ∈ pointers, entry.1 ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReadyAt input.programCertificate input.program (arrayRuntime input.program ghost)
          dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions (ready.callee body input.program (arrayRuntime input.program ghost))
          false pointers input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    (address : Name → SourceAddress) :
    ArrayGroundCallRefines input.program ⟨pointers, address⟩ input.function input.declaration
      input.code := by
  unfold ArrayGroundCallRefines
  rw [CertiLean.Runtime.Primitives.withGroundStatics_eq_withWarmCells,
    ← GroundStatics.values_stored]
  intro ghost arguments state entryState result bodyState typed bound execution reserved
    allocation memory argumentValues caller callerLocals callerTemps continuation temporary
    relation holds reservedValid placed
  exact ready.arrayStaticCallRunAt body (ContractLayer.includesOf_union arrayEntries _ ghost)
    externals.defines notArray (objects_of_groundTableCheck checked).1 apart (bodyReady ghost) line
    notOwned (GroundStatics.values ⟨pointers, address⟩).value arguments state entryState result
    bodyState typed bound execution reserved allocation memory argumentValues caller callerLocals
    callerTemps continuation temporary relation holds reservedValid
    ((GroundStatics.placed_iff.mp placed).placedAt (objects_of_groundTableCheck checked).2)

/--
**The claim of a certified body with `Array` calls that reads ground string statics, at the
initial memory of its program.**

`CalleeEntryReady.arrayGroundCallRefines` at the source addresses of the world of the initial
memory (`groundStringInitialWorld`), for a table that passes `groundTableCheck` and is the table of
the names `names` with the LP64 identifiers of their C names, whose pointer globals pass
`groundReadCheck` and whose strings `strings` pass `groundStringCheck`: the program places the
table itself, and the claim (`ArrayGroundStringInitialRefines`) states that world beside the run
from every world that places the table.
-/
theorem CalleeEntryReady.arrayGroundStringInitialRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {pointers : List (Name × Clight.Ident)} (checked : input.groundTableCheck pointers = true)
    (apart :
      ∀ entry ∈ pointers, entry.1 ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReadyAt input.programCertificate input.program (arrayRuntime input.program ghost)
          dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions (ready.callee body input.program (arrayRuntime input.program ghost))
          false pointers input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (stringRead : input.groundStringCheck names strings = true) :
    ArrayGroundStringInitialRefines input.program input.recording.internalized.declarations.toList
      pointers strings input.function input.declaration input.code := by
  obtain ⟨memory, initialized, address, allocation, text, world⟩ :=
    groundStringInitialWorld table read stringRead
  exact ⟨memory, initialized, address, allocation, text, world,
    ready.arrayGroundCallRefines body externals notArray checked apart bodyReady line notOwned
      address⟩

/--
**The claim of a certified body with `Array` calls that reads statics, at the runtime of the array
route.**

`CalleeEntryReady.arrayStaticCallRunAt` at the runtime of the array route at every ghost
(`ContractLayer.includesOf_union`), when the definitions of the program at the operations are the
externals of the table (`ArrayCallees.Externals`, which gives `defines` by
`ArrayCallees.Externals.defines`): for every source value of each name of the table, the body
refines over the table with those values and the `Array` calls from every caller world that places
them at the signatures of the context of the declaration (`ArrayStaticCallRefines`). The table may
hold statics of object or scalar types.
-/
theorem CalleeEntryReady.arrayStaticCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {pointers : List (Name × Clight.Ident)} (checked : input.staticTableCheck pointers = true)
    (apart :
      ∀ entry ∈ pointers, entry.1 ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReadyAt input.programCertificate input.program (arrayRuntime input.program ghost)
          dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions (ready.callee body input.program (arrayRuntime input.program ghost))
          false pointers input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    (value : Name → SourceValue) :
    ArrayStaticCallRefines input.program input.directContext ⟨pointers, value⟩ input.function
      input.declaration input.code := fun ghost =>
  ready.arrayStaticCallRunAt body (ContractLayer.includesOf_union arrayEntries _ ghost)
    externals.defines notArray checked apart (bodyReady ghost) line notOwned value

end Closing.Input

end CertiLean.EndToEnd
