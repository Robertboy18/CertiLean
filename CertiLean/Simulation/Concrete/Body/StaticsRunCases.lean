/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.RunCases
public import CertiLean.Simulation.Concrete.Body.StaticsRun

/-!
# Run bodies after object `cases` beside statics and once cells

`BodyProfile.checkRunCases` at a table of statics and a list of once targets takes a tree of object
`cases` whose leaves pass `BodyProfile.checkRun` at the same table and targets, so a leaf may read a
static of the table (`LocalsRunReady.closedRead`) or the once cell of a target
(`LocalsRunReady.onceRead`). This module states the claim of such a body and proves it for every
body the check accepts:

* `RunCasesReady.withCall`: a `RunCasesReady` body over the primitives `primitives` is one over
  every set of primitives that differs from it only in its calls: `LocalsRunReady.withCall` at each
  leaf, and a `cases` constrains no call.
* `TaggedStaticsCountedRefines`: `StaticsCountedRefines` from the callers whose entry frame is
  `ConstructorsTagged` and whose arguments are constructor values (`ObjectTagDiscriminant`), the
  premises of `TaggedArgumentsCountedRefines`. It is a claim about one call, with the once cells
  warm in the caller world by premise.
* `BodyProfile.checkRunCases_taggedStaticsCountedRefines`: every function whose body passes
  `checkRunCases` at the table and the once targets, on its parameters, all owned, has
  `TaggedStaticsCountedRefines` at every runtime with the object-tag layer, under the premises of
  `BodyProfile.checkRun_staticsCountedRefines`.

Every program, function, table of statics and list of once targets.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A `RunCasesReady` body over the primitives `primitives` is one over the primitives
`{ primitives with call := call }`, for every `call` each of whose calls on arguments is one of
`primitives` (`agree`): each leaf by `LocalsRunReady.withCall`, and a `cases` constrains no call. -/
theorem RunCasesReady.withCall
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
    {strict : Bool} {owned borrowed : List FVarId} {extra : CertiLean.Runtime.State → Prop}
    {code : Code .impure}
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (agree :
      ∀ {name : Name} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name values state finalState result →
          values = [] ∨ primitives.call name values state finalState result)
    (ready :
      RunCasesReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed extra code) :
    RunCasesReady certified program runtime projectionIds { primitives with call := call }
      directContext returnType finalHeadroom pointers cells strict headroom owned borrowed extra
      code := by
  induction ready with
  | run ready => exact .run (ready.withCall agree)
  | objectCases discriminantLookup objectType discriminantShape joinPoints _ ih =>
      exact .objectCases discriminantLookup objectType discriminantShape joinPoints ih

/--
`TaggedStaticsCountedRefines program runtime projectionIds primitives context statics cells
function declaration code headroom finalHeadroom`: `StaticsCountedRefines` from the caller states
whose entry frame `Source.Model.enter state` is `ConstructorsTagged` and in which every argument is
a constructor value (`ObjectTagDiscriminant`). In the model of the primitives `primitives` whose
calls of the names of both tables return their values
(`Primitives.withWarmCells (statics.storedWithCells cells)`), every terminating run of `code`
entered with such arguments of the parameter types of `declaration` to `result` in `bodyState` is
a `CountedClightCallReturnAt` of `function` from `headroom` to `finalHeadroom`, from every caller
world that places the statics at the signatures of `context` and in which the cells are warm, when
the arguments are `Runtime.CountedArgumentsReady` in `state` and the value of every entry of both
tables is persistent in `state`.

This is a claim about one call: the caller world places the statics and holds the once cells warm
by premise (`OnceStatics.Warm`). Nothing here fills a cold cell or says what the start of the
module puts in memory.
-/
def TaggedStaticsCountedRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (context : Direct.Context) (statics : StaticValues) (cells : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (headroom finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
    CertiLean.Runtime.CountedArgumentsReady arguments state →
    ConstructorsTagged (Source.Model.enter state) →
    (∀ argument ∈ arguments, ObjectTagDiscriminant (Source.Model.enter state) argument) →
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

/--
**A generated function whose body passes `checkRunCases` beside statics and once cells refines it
(compiler IR → C refinement).** Under the premises of `BodyProfile.checkRun_staticsCountedRefines` with
`checkRunCases` in place of `checkRun`, at a runtime with the object-tag layer `layer`, the function
has `TaggedStaticsCountedRefines` from `headroom` to `finalHeadroom` at the direct context of
`callee`, beside the once cells of `onces` with the values of `statics`: the body is
`RunCasesReady` at `ConstructorsTagged` (`BodyProfile.checkRunCases_sound`) over the primitives
with the warm reads of both tables (`RunCasesReady.withCall`), whose calls of their names return
their values (`Primitives.withWarmCells_call_stored`), simulated by
`RunCasesReady.countedReturnRecursiveWith` from the entry state, which binding constructor values
in a `ConstructorsTagged` frame keeps `ConstructorsTagged` (`ConstructorsTagged.bindParams`), with
the cells filled at the caller's root frame (`RootFrame.OnceFilled.of_warm`) and no local of the
function shadowing `lean_obj_tag` (`objectTagLocalAbsent`). This holds for every body the check
accepts.
-/
theorem BodyProfile.checkRunCases_taggedStaticsCountedRefines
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
    {strict : Bool} {witness : BodyWitness} {headroom : Nat}
    (layer : ObjectTagLayer program runtime)
    (checked :
      profile.checkRunCases release decHeader callee statics.pointers onces runCalls strict
        finalHeadroom headroom (callee.declaration.params.toList.map Param.fvarId) [] witness
        callee.code = true)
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
    TaggedStaticsCountedRefines program runtime projectionIds primitives callee.directContext
      statics (OnceTarget.statics onces statics.value) callee.lowered.function callee.declaration
      callee.code headroom finalHeadroom := by
  obtain ⟨pointers, value⟩ := statics
  intro _ state _ _ _ entry tagged argumentsTagged persistent cellsPersistent typed bound execution
    reserved allocation memory argumentValues relation counts reservedValid ⟨placed, warm⟩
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
  have cellStored :
      ∀ target ∈ onces,
        (StaticValues.mk pointers value).storedWithCells (OnceTarget.statics onces value)
          target.name = some (value target.name) := fun target member =>
    StaticValues.storedWithCells_of_cell
      (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) member)
  have ready :=
    (BodyProfile.checkRunCases_sound (certified := certified) baseContext_eq
        (by rw [checkedProgramInput]; exact certified.definitionNamesNodup)
        callee.returnTypesReady checked).withCall
      (call := (primitives.withWarmCells
        ((StaticValues.mk pointers value).storedWithCells (OnceTarget.statics onces value))).call)
      fun called => by
        unfold CertiLean.Runtime.Primitives.withWarmCells at called
        dsimp only at called
        split at called
        · cases called
          exact .inl rfl
        · exact .inr called
  have cellsHeld :
      ∀ entry ∈ onces.map OnceTarget.runEntry, state.Persistent (value entry.1) :=
    fun _ member => by
      obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
      exact cellsPersistent _
        (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) found)
  exact
    CountedClightCallReturnAt.of_countedReturnRecursive callee
      (premise := fun reserved allocation memory =>
        (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
          allocation memory ∧
        ∀ entry ∈ onces.map OnceTarget.runEntry,
          RootFrame.OnceFilled (some ⟨reserved, memory, default⟩) program.input allocation
            (value entry.1) entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2)
      (fun _ _ _ ⟨placedAt, filled⟩ _ allocated _ extension =>
        ready.countedReturnRecursiveWith (staticValue := value) checkedProgramInput directTarget
          callee.functionNames
          (Simulation.programNatLiteralTargetCompatibilityAtDeclaration certified
            directContext_eq rfl)
          (placedAt.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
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
          (fun entry member _ _ extended preserves =>
            filled entry member (extension.trans extended) preserves)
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
          (globalsAbsent_sound globals) layer
          (callee.functionNames.objectTagLocalAbsent allocated
            (GeneratedMain.InlineHeaderClight.objectTagIdentifiers layer.ids) layer.identifier))
      bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      ⟨⟨CertiLean.Runtime.OwnedPersistentReady.of_bindParams nodup bound
          (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl),
        fun _ member => by
          rcases List.mem_append.mp member with member | member <;>
            obtain ⟨entry, found, rfl⟩ := List.mem_map.mp member
          · exact (persistent entry found).of_keeps fun _ object lookup uncounted =>
              ⟨object, by rw [heap_eq]; exact lookup, uncounted⟩
          · exact (cellsHeld entry found).of_keeps fun _ object lookup uncounted =>
              ⟨object, by rw [heap_eq]; exact lookup, uncounted⟩⟩,
        ConstructorsTagged.bindParams bound argumentsTagged tagged⟩
      execution reserved allocation memory argumentValues relation counts reservedValid
      ⟨placed, fun _ member => by
        obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
        obtain ⟨_, initSymbol⟩ :=
          Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
            program.input.definitions target.init target.initDefined
        exact RootFrame.OnceFilled.of_warm warm
          (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) found)
          reservedValid initSymbol⟩

end CertiLean.CompCert.V318.Concrete.Runtime
