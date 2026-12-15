/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.OnceStored
import CertiLean.Simulation.Concrete.Body.RunValidate
import CertiLean.Simulation.Concrete.Heap.StaticsCall

/-!
# The checked counted route on owned locals beside statics and once cells

`BodyProfile.checkRun` at a table of statics and a list of once targets takes the `let`s of
ground reads of the table (`LocalsRunReady.closedRead`) and of once reads of the targets
(`LocalsRunReady.onceRead`), whose values are persistent, beside nonpersistent decrements of
owned locals. This module states the claim of such a body and proves it for every body the check
accepts:

* `LocalsRunReady.withCall`: a run over the primitives `primitives` is a run over every set of
  primitives that differs from it only in its calls, since no step of `LocalsRunReady` constrains
  a call.
* `StaticsCountedRefines`: the Clight function refines the body in the model whose calls of the
  names of the table of statics and of a table of once cells return their values
  (`Primitives.withWarmCells StaticValues.storedWithCells`), from every caller whose arguments are
  `Runtime.CountedArgumentsReady`, in whose heap the value of every entry is persistent, and whose
  world places the statics (`StaticValues.PlacedAt`) and has the cells warm (`OnceStatics.Warm`).
* `OnceTarget.statics`: the table of once cells of a list of once targets, and `OnceTarget.cast`:
  a once target of a checked program as one of an equal program.
* `BodyProfile.checkRun_staticsCountedRefines`: every function whose body passes the run check at
  the table and at a list of once targets on its parameters, all owned, has that claim beside the
  once cells of the targets, when no global of the table and no identifier of a target is a local
  of the function and the value of each target's name has its IR type
  (`BodyProfile.checkRun_sound`, `LocalsRunReady.countedClightCallReturnAt`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A run over the primitives `primitives` is a run over the primitives
`{ primitives with call := call }`, for every `call` each of whose calls on arguments is one of
`primitives` (`agree`): the steps of `LocalsRunReady` constrain the literal, decrement and deletion
steps of the primitives, and a call node only the calls of its name on its arguments. -/
theorem LocalsRunReady.withCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom headroom : Nat}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    {owned borrowed : List FVarId} {code : Code .impure}
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (agree :
      ∀ {name : Name} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name values state finalState result →
          values = [] ∨ primitives.call name values state finalState result)
    {strict : Bool}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed code) :
    LocalsRunReady certified program runtime projectionIds { primitives with call := call }
      directContext returnType finalHeadroom pointers cells strict headroom owned borrowed
      code := by
  induction ready with
  | dec decrement release projectionIds_eq includes objectLayout _ next =>
      exact .dec ⟨decrement.decrement, decrement.delete⟩ release projectionIds_eq includes
        objectLayout next
  | decCall decrement header includes _ next =>
      exact .decCall ⟨decrement.decrement, decrement.delete⟩ header includes next
  | decKnown decrement header includes fit _ next =>
      exact .decKnown ⟨decrement.decrement, decrement.delete⟩ header includes fit next
  | persistentDec decrement _ next =>
      exact .persistentDec ⟨decrement.decrement, decrement.delete⟩ next
  | call valueShape argumentsShape objectType member nodup argumentTypes resultEmission
      resultTranslation infoRequired callMode referenceMode parametersPresent globalEmission
      identifierResolution functionTypeTranslation parameterCount parametersNonempty covers keeps
      callRun callPersistent fresh notTail _ parameterTypes next =>
      exact .call valueShape argumentsShape objectType member nodup argumentTypes resultEmission
        resultTranslation infoRequired callMode referenceMode parametersPresent globalEmission
        identifierResolution functionTypeTranslation parameterCount parametersNonempty
        (fun called => (agree called).elim .inl covers) keeps callRun callPersistent fresh notTail
        next parameterTypes
  | _ =>
      first
        | (apply LocalsRunReady.return <;> assumption)
        | (apply LocalsRunReady.projection <;> assumption)
        | (apply LocalsRunReady.constructor <;> assumption)
        | (apply LocalsRunReady.scalarLiteral <;> assumption)
        | (apply LocalsRunReady.scalarIf <;> assumption)
        | (apply LocalsRunReady.scalarSwitch <;> assumption)
        | (apply LocalsRunReady.inc <;> assumption)
        | (apply LocalsRunReady.persistentInc <;> assumption)
        | (apply LocalsRunReady.perm <;> assumption)
        | (apply LocalsRunReady.closedRead <;> assumption)
        | (apply LocalsRunReady.onceRead <;> assumption)
        | (apply LocalsRunReady.boxedScalar <;> assumption)

/--
`StaticsCountedRefines program runtime projectionIds primitives context statics cells function
declaration code headroom finalHeadroom`: the Clight function `function` of `program` refines the
impure LCNF body `code` of `declaration` beside the statics `statics` and the once cells `cells`.
In the model of the primitives `primitives` whose calls of the names of both tables return their
values (`Primitives.withWarmCells (statics.storedWithCells cells)`: no arguments, the state
unchanged, a persistent value), every terminating run of `code` entered with arguments of the
parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to `result` in
`bodyState` is a `CountedClightCallReturnAt` of `function` in `clightModel program runtime` at
`projectionIds`, from `headroom` to `finalHeadroom`, from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result
type of `declaration`, from every caller world that places the statics at the signatures of
`context` (`StaticValues.PlacedAt`) and in which the cells are warm (`OnceStatics.Warm`), when the
arguments are `Runtime.CountedArgumentsReady` in `state` and the value of every entry of both
tables is persistent in `state`.
-/
def StaticsCountedRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (context : Direct.Context) (statics : StaticValues) (cells : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (headroom finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
    CertiLean.Runtime.CountedArgumentsReady arguments state →
    (∀ entry ∈ statics.pointers, state.Persistent (statics.value entry.1)) →
    (∀ entry ∈ cells.cells, state.Persistent (cells.value entry.1)) →
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model (primitives.withWarmCells (statics.storedWithCells cells)))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.withWarmCells (statics.storedWithCells cells)))
        JoinEnv.empty entryState code (.returned result bodyState) →
    CountedClightCallReturnAt
      (fun reserved allocation memory =>
        statics.PlacedAt context program.input reserved allocation memory ∧
          cells.Warm program.input reserved allocation memory)
      program runtime projectionIds function (GeneratedValueType · declaration.type) headroom
      finalHeadroom arguments state (Source.Model.leave state bodyState) result

/-- The table of once cells of a list of once targets, with the values `value`: the name of each
target with the identifiers of its global and its once cell. -/
def OnceTarget.statics {program : CheckedProgram} (onces : List (OnceTarget program))
    (value : Name → SourceValue) : OnceStatics :=
  ⟨onces.map fun target => (target.name, target.slot, target.cell), value⟩

/-- A once target of the checked program `left` as a once target of the equal program `right`:
the same closed term, identifiers and types, with the facts of `left` carried over. -/
def OnceTarget.cast {left right : CheckedProgram} (same : left = right)
    (target : OnceTarget left) : OnceTarget right where
  name := target.name
  typeName := target.typeName
  once := target.once
  ids := target.ids
  surface := target.surface
  valueType := target.valueType
  slot := target.slot
  cell := target.cell
  init := target.init
  surfaceEmission := target.surfaceEmission
  slotLowering := target.slotLowering
  readName := target.readName
  onceResolution := target.onceResolution
  cellIdentifiers := target.cellIdentifiers
  onceMember := same ▸ target.onceMember
  separated := target.separated
  stateOffset := same ▸ target.stateOffset
  initDefined := same ▸ target.initDefined

/--
**A generated function whose body passes the run check beside statics and once cells refines it
(claim level (1)).** When the body of `callee` passes `BodyProfile.checkRun` at the table
`statics.pointers`, the once targets `onces` and the run call targets `runCalls` against a witness
from `headroom` with all its parameters owned and no borrowed local, the parameters have distinct
names, no global of the table is a parameter or variable of `callee.lowered.function` (`notLocal`),
no identifier of a once target (its once read, global, once cell and initializer) is one either
(`cellsNotLocal`), no identifier of a definition of the program is one (`globalsAbsent`) and the
value of the name of every once target has the target's IR type (`cellsTyped`), the function has
`StaticsCountedRefines` from `headroom` to `finalHeadroom` at the direct context of `callee`, beside
the once cells of `onces` with the values of `statics` (`OnceTarget.statics`): the run
(`BodyProfile.checkRun_sound`) over the primitives with the warm reads of both tables
(`LocalsRunReady.withCall`), whose calls of their names return their values
(`Primitives.withWarmCells_call_stored`), simulated by `LocalsRunReady.countedClightCallReturnAt`,
whose cells are filled at the caller's root frame (`RootFrame.OnceFilled.of_warm`; the initializer
of each target is a definition of the program, so it names a block). This holds for every body the
check accepts; with no once target, the cells are the empty table, warm in every memory
(`OnceStatics.warm_nil`).
-/
theorem BodyProfile.checkRun_staticsCountedRefines
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {finalHeadroom : Nat}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {statics : StaticValues} {onces : List (OnceTarget program)}
    {runCalls : List (RunCallTarget program runtime projectionIds primitives)}
    {strict : Bool}
    {witness : BodyWitness} {headroom : Nat}
    (checked :
      profile.checkRun release decHeader callee statics.pointers onces runCalls strict finalHeadroom
        witness headroom (callee.declaration.params.toList.map Param.fvarId) [] callee.code =
          true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (notLocal :
      ∀ entry ∈ statics.pointers,
        entry.2 ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst)
    (cellsNotLocal :
      ∀ target ∈ onces,
        ∀ identifier ∈ [target.ids.once, target.slot, target.cell, target.init],
          identifier ∉
            (callee.lowered.function.parameters ++ callee.lowered.function.variables).map
              Prod.fst)
    (globals : globalsAbsent program callee.lowered.function = true)
    (cellsTyped :
      ∀ target ∈ onces,
        GeneratedValueType (statics.value target.name) (.const target.typeName [])) :
    StaticsCountedRefines program runtime projectionIds primitives callee.directContext statics
      (OnceTarget.statics onces statics.value) callee.lowered.function callee.declaration
      callee.code headroom finalHeadroom := by
  obtain ⟨pointers, value⟩ := statics
  intro _ _ _ _ _ entry persistent cellsPersistent typed bound execution
    reserved allocation memory argumentValues relation counts reservedValid ⟨placed, warm⟩
  have cellStored :
      ∀ target ∈ onces,
        (StaticValues.mk pointers value).storedWithCells (OnceTarget.statics onces value)
          target.name = some (value target.name) := fun target member =>
    StaticValues.storedWithCells_of_cell
      (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) member)
  exact
    LocalsRunReady.countedClightCallReturnAt
      (primitives := primitives.withWarmCells
        ((StaticValues.mk pointers value).storedWithCells (OnceTarget.statics onces value)))
      (staticValue := value) callee
      ((BodyProfile.checkRun_sound (certified := certified) baseContext_eq
          (by rw [checkedProgramInput]; exact certified.definitionNamesNodup) witness headroom _ []
          callee.code callee.returnTypesReady checked).withCall
        (call := (primitives.withWarmCells
          ((StaticValues.mk pointers value).storedWithCells
            (OnceTarget.statics onces value))).call)
        fun called => by
          unfold CertiLean.Runtime.Primitives.withWarmCells at called
          dsimp only at called
          split at called
          · cases called
            exact .inl rfl
          · exact .inr called)
      checkedProgramInput baseContext_eq
      (fun _ member _ _ _ _ call => by
        have found := StaticValues.storedWithCells_of_static
          (cells := OnceTarget.statics onces value) member
        rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored found] at call
        cases call with
        | read stored _ => exact ⟨rfl, Option.some.inj (stored.symm.trans found)⟩)
      notLocal
      (fun _ member => by
        obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
        exact cellsTyped target found)
      (fun _ member _ _ _ _ call => by
        obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
        have stored := cellStored target found
        simp only [OnceTarget.runEntry] at call ⊢
        rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored stored] at call
        cases call with
        | read read _ => exact ⟨rfl, Option.some.inj (read.symm.trans stored)⟩)
      (fun _ member => by
        obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
        exact cellsNotLocal target found)
      (globalsAbsent_sound globals) entry persistent
      (fun _ member => by
        obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
        exact cellsPersistent _
          (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) found))
      nodup typed bound execution reserved allocation memory argumentValues relation counts
      reservedValid
      ⟨placed, fun _ member => by
        obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
        obtain ⟨_, initSymbol⟩ :=
          Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
            program.input.definitions target.init target.initDefined
        exact RootFrame.OnceFilled.of_warm warm
          (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) found)
          reservedValid initSymbol⟩

end CertiLean.CompCert.V318.Concrete.Runtime
