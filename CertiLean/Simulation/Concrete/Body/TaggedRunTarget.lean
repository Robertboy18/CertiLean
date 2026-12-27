/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.StaticsRunCases
public import CertiLean.Simulation.Concrete.Heap.Run.TaggedCall

/-!
# Calls of members whose runs start from tagged callers

A `RunCallTarget` runs its calls from every caller state. The calls of a member whose body begins
with object `cases` run only from callers whose locals and constructor objects hold constructor
values (`ConstructorsTagged`), on arguments that are values of locals, and from the caller worlds
of a world `warm` (for a member that reads statics or once cells: the worlds that place the statics
and hold the cells warm, from caller states in which the values of the tables are persistent).
This module states such a target and the check of a body that begins with a call of it:

* `TaggedRunCallTarget`: the facts of a call target whose calls run from the caller states of a
  predicate `extra` and the caller worlds of `warm`.
* `TablesTagged`: the caller states that are `ConstructorsTagged` and in which the values of a
  table of statics and a table of once cells are persistent.
* `TaggedRunCallTarget.module`: its call table.
* `BodyProfile.checkRunTaggedCall`: the check of a body `let y := f xs; next` whose call is an
  ordinary call of the target on owned locals, from the headroom of the target with no borrowed
  local, where `next` passes `BodyProfile.checkRun` on the remaining owned locals and `y`.
* `BodyProfile.checkRunTaggedCall_countedReturnRecursive`: such a body has the counted simulation
  from the fact of `LocalsRunReady.countedReturnRecursiveWith` and `extra`, from the
  caller worlds of a `WarmRoot` of `warm` (`LocalsRunReady.countedReturnRecursiveCallAbove`).
* `BodyProfile.checkRunTaggedCall_taggedStaticsCountedRefines`: every function whose body passes
  `checkRunTaggedCall` on its parameters, all owned, in every model equal to the one with the warm
  reads of a table of statics and once cells, against a target whose calls run from the
  `TablesTagged` callers and the caller worlds that place the statics and hold the cells warm, has
  `TaggedStaticsCountedRefines`.

Every program, member and caller.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A call target whose calls run as counted runs of its function from the caller states of `extra`
(for a member that begins with object `cases`: `ConstructorsTagged` states), on arguments that are
values of locals, and from the caller worlds of `warm`; otherwise the facts of `RunCallTarget`. -/
structure TaggedRunCallTarget (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (extra : Runtime.State → Prop) : Type where
  /-- The called declaration. -/
  declaration : Decl .impure
  /-- The identifier the program defines the function under. -/
  identifier : Clight.Ident
  /-- The Clight function of the declaration. -/
  function : Clight.Function
  /-- The program defines the function under `identifier`. -/
  member : (identifier, .function (.internal function)) ∈ program.input.definitions
  /-- The definition names of the assembled program are distinct. -/
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup
  /-- The headroom of the counts before a call. -/
  headroom : Nat
  /-- The headroom of the counts after a call. -/
  finalHeadroom : Nat
  /-- The calls of the declaration. -/
  calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop
  /-- Every call of `primitives` at the declaration's name on arguments is one of `calls`. -/
  covers :
    ∀ {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
      primitives.call declaration.name values state finalState result →
        values = [] ∨ calls declaration.name values state finalState result
  /-- The calls keep the locals and every frame of `CountedArgumentsReady` values. -/
  keeps : Runtime.RunCallsKeep calls declaration.name headroom finalHeadroom
  /-- The calls on arguments of the parameter types that are values of locals, from a caller state
  of `extra`, are counted runs of `function` from the caller worlds of `warm`. -/
  callRun :
    ∀ {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
      calls declaration.name values state finalState result →
        ParametersTyped declaration.params.toList values →
        Runtime.CountedArgumentsReady values state → extra state →
        (∀ value ∈ values, ∃ fvarId, state.read fvarId = some value) →
          CountedClightCallRunAbove warm (fun _ _ _ => True) program runtime projectionIds
            function (fun value => GeneratedValueType value declaration.type) headroom
            finalHeadroom values state finalState result
  /-- The calls from a heap below its next address keep every persistent value persistent. -/
  callPersistent :
    ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
      {result value : Runtime.Value},
      calls declaration.name values state finalState result → state.HeapBelowNext →
        state.Persistent value → finalState.Persistent value

/-- The call table of a tagged run call target: its function at the name of its declaration. -/
def TaggedRunCallTarget.module {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : Runtime.State → Prop}
    (target : TaggedRunCallTarget program runtime projectionIds primitives warm extra) :
    BodyModule program
      (fun name => if name = target.declaration.name then some target.function else none) :=
  .ofTargets
    [{ name := target.declaration.name, identifier := target.identifier,
       function := target.function, functionLookup := by simp,
       member := target.member, definitionNamesNodup := target.definitionNamesNodup }]

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives}
  {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
  {extra : Runtime.State → Prop}

/-- `profile.checkRunTaggedCall release decHeader callee statics onces runCalls target strict
finalHeadroom witness headroom owned code`: `code` is `let y := f xs; next`, an ordinary call of
`target` that passes `BodyModule.checkCall` against its call table, from the
headroom of the target, on owned locals `xs` that it consumes, binding a name of no other owned
local, and `next` passes `BodyProfile.checkRun` against `witness` at the final headroom of the
target on the other owned locals and `y`, with no borrowed local. -/
def BodyProfile.checkRunTaggedCall
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))))
    (callee : GeneratedCallee program runtime) (statics : List (Name × Clight.Ident))
    (onces : List (OnceTarget program))
    (runCalls : List (RunCallTarget program runtime projectionIds primitives))
    (target : TaggedRunCallTarget program runtime projectionIds primitives warm extra)
    (strict : Bool) (finalHeadroom : Nat) (witness : BodyWitness) (headroom : Nat)
    (owned : List FVarId) : Code .impure → Bool
  | .let declaration rest =>
      match declaration.value with
      | .fap name arguments =>
          target.module.checkCall profile [target.declaration] callee 0 declaration rest &&
            (match Direct.requireFunction callee.directContext name with
              | .ok info =>
                  match info.callMode with
                  | .ordinary => true
                  | _ => false
              | .error _ => false) &&
            decide (headroom = target.headroom) &&
            match OwnedLocals.ofArguments arguments.toList with
            | some argumentIds =>
                match OwnedLocals.takeAll argumentIds owned with
                | some others =>
                    OwnedLocals.fresh declaration.fvarId others &&
                      BodyProfile.checkRun profile release decHeader callee statics onces runCalls
                        strict finalHeadroom witness target.finalHeadroom
                        (declaration.fvarId :: others) [] rest
                | none => false
            | none => false
      | _ => false
  | _ => false

end

/--
**A body that passes `checkRunTaggedCall` has the counted simulation from a tagged state, for all
programs.** Under the premises of `LocalsRunReady.countedReturnRecursiveWith` and a `WarmRoot` of
`warm` at the root, a body of `callee` that passes `BodyProfile.checkRunTaggedCall` from `headroom`
on the owned locals `owned` has the counted simulation from `headroom` to `finalHeadroom` at the
fact of `LocalsRunReady.countedReturnRecursiveWith` and `extra`: the call is
`LocalsRunReady.countedReturnRecursiveCallAbove` at the facts of `target`, after the locals are
reordered with the arguments first, and the rest is `BodyProfile.checkRun_sound`.
-/
theorem BodyProfile.checkRunTaggedCall_countedReturnRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {finalHeadroom : Nat}
    {pointers : List (Name × Clight.Ident)} {onces : List (OnceTarget program)}
    {runCalls : List (RunCallTarget program runtime projectionIds primitives)} {strict : Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : Runtime.State → Prop}
    {target : TaggedRunCallTarget program runtime projectionIds primitives warm extra}
    {witness : BodyWitness} {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code)
    (checked :
      profile.checkRunTaggedCall release decHeader callee pointers onces runCalls target strict
        finalHeadroom witness headroom owned code = true)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility callee.directContext
        LP64ClightContext.context)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (notLocal :
      ∀ entry ∈ pointers,
        entry.2 ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst)
    (cellsTyped :
      ∀ entry ∈ onces.map OnceTarget.runEntry, GeneratedValueType (staticValue entry.1) entry.2.1)
    (filled :
      ∀ entry ∈ onces.map OnceTarget.runEntry,
        RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input rootAllocation
          (staticValue entry.1) entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2)
    (cellReads :
      ∀ entry ∈ onces.map OnceTarget.runEntry, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (cellsNotLocal :
      ∀ entry ∈ onces.map OnceTarget.runEntry,
        ∀ identifier ∈ [entry.2.2.1, entry.2.2.2.1, entry.2.2.2.2.1, entry.2.2.2.2.2],
        identifier ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst)
    (warmRoot : WarmRoot warm reserved rootAllocation rootMemory)
    (root : Option LexicalRoot := none) :
    CountedReturnRecursive program runtime primitives projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory callee.declaration.type sourceJoins sourceResult headroom finalHeadroom
      (fun state =>
        (CertiLean.Runtime.OwnedPersistentReady owned [] [] state ∧
          ∀ name ∈ pointers.map Prod.fst ++ (onces.map OnceTarget.runEntry).map Prod.fst,
            state.Persistent (staticValue name)) ∧
          extra state)
      code root := by
  cases code with
  | «let» declaration rest =>
      simp only [BodyProfile.checkRunTaggedCall] at checked
      split at checked
      · rename_i name arguments valueShape
        simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
        obtain ⟨⟨⟨called, ordinaryMode⟩, headroom_eq⟩, taking⟩ := checked
        subst headroom_eq
        split at taking
        · rename_i argumentIds argumentsFound
          split at taking
          · rename_i others taken
            simp only [Bool.and_eq_true] at taking
            obtain ⟨fresh, nextChecked⟩ := taking
            have nextReady :=
              BodyProfile.checkRun_sound (certified := certified) baseContext_eq namesNodup
                witness target.finalHeadroom (declaration.fvarId :: others) [] rest
                returns.letDecl_next nextChecked
            refine BodyModule.checkCall_elim called
              (fun call parametersChecked _ resultType => ?_)
              (fun call _ _ _ _ => ?_)
            · have lookup := call.functionLookup
              split at lookup
              · rename_i named
                have function_eq : target.function = call.function := Option.some.inj lookup
                have value := call.value_eq
                rw [valueShape] at value
                injection value with _ arguments_eq
                have callRun :
                    ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
                      {result : Runtime.Value},
                      target.calls call.name values state finalState result →
                        ParametersTyped target.declaration.params.toList values →
                        Runtime.CountedArgumentsReady values state → extra state →
                        (∀ value ∈ values, ∃ fvarId, state.read fvarId = some value) →
                        CountedClightCallRunAbove warm (fun _ _ _ => True) program runtime
                          projectionIds call.function
                          (fun value => GeneratedValueType value declaration.type)
                          target.headroom target.finalHeadroom values state finalState result := by
                  rw [named, ← function_eq]
                  intro _ _ _ _ run parametersTyped counted tagged locals
                  exact (target.callRun run parametersTyped counted tagged locals).mono
                    (fun typed => CallResultType.of_checkModule resultType _ fun _ =>
                      ⟨target.declaration, List.mem_singleton_self _, named.symm, typed⟩)
                    (Nat.le_refl _) (Nat.le_refl _)
                have recursive :=
                  LocalsRunReady.countedReturnRecursiveCallAbove
                    (calls := target.calls) (parameters := target.declaration.params.toList)
                    (extra := extra) call.value_eq
                    (by
                      rw [← arguments_eq]
                      exact OwnedLocals.eq_of_ofArguments argumentsFound)
                    call.member call.definitionNamesNodup call.argumentTypes
                    call.resultEmission call.resultTranslation call.infoRequired call.callMode
                    call.referenceMode call.parametersPresent call.globalEmission
                    call.identifierResolution call.functionTypeTranslation
                    call.parameterCount call.parametersNonempty
                    (by rw [named]; exact target.covers) (by rw [named]; exact target.keeps)
                    callRun (by rw [named]; exact target.callPersistent)
                    (OwnedLocals.ne_of_fresh fresh)
                    (BodyModule.checkCall_isTailCall_eq_false called) nextReady
                    (CallParameterTypes.of_checkModule parametersChecked _
                      (List.mem_singleton_self _) named.symm)
                    checkedProgramInput directTarget functionNames compatibility
                    (functionContinuation := functionContinuation)
                    (executionContinuation := executionContinuation)
                    (targetLocals := targetLocals) (sourceJoins := sourceJoins)
                    (sourceResult := sourceResult)
                    placed reads notLocal cellsTyped filled cellReads cellsNotLocal callsNotLocal
                    warmRoot root
                exact CountedLocatedRecursiveWith.of_cases
                  (fun _ holds =>
                    .inl ⟨⟨holds.1.1.perm (OwnedLocals.perm_of_takeAll taken), holds.1.2⟩,
                      holds.2⟩)
                  recursive recursive
              · cases lookup
            · exfalso
              have value := call.value_eq
              rw [valueShape] at value
              injection value with name_eq
              simp [name_eq, call.infoRequired, call.callMode] at ordinaryMode
          · cases taking
        · cases taking
      · cases checked
  | _ => simp [BodyProfile.checkRunTaggedCall] at checked

/-- The source states that are `ConstructorsTagged` and in which the value of every entry of the
table of statics `statics` and of the table of once cells `cells` is persistent: the caller states
from which `TaggedStaticsCountedRefines` runs a member. -/
structure TablesTagged (statics : StaticValues) (cells : OnceStatics) (state : Runtime.State) :
    Prop where
  /-- The values of the statics are persistent. -/
  pointers : ∀ entry ∈ statics.pointers, state.Persistent (statics.value entry.1)
  /-- The values of the once cells are persistent. -/
  cells : ∀ entry ∈ cells.cells, state.Persistent (cells.value entry.1)
  /-- The state is `ConstructorsTagged`. -/
  tagged : ConstructorsTagged state

/--
**A generated function whose body begins with a call of a tagged run call target refines it
(compiler IR → C refinement).** In a model `warmModel` equal to the model of the primitives with the warm
reads of the table `statics` and the once cells of `onces` (`warmModel_eq`), a function whose body
passes `BodyProfile.checkRunTaggedCall` on its parameters, all owned, against a target whose calls
run from the `TablesTagged` caller states and the caller worlds that place the statics and hold the
cells warm, has `TaggedStaticsCountedRefines` from `headroom` to `finalHeadroom`:
`BodyProfile.checkRunTaggedCall_countedReturnRecursive` from the entry state, which binding
constructor values in a `ConstructorsTagged` frame keeps `ConstructorsTagged`
(`ConstructorsTagged.bindParams`) and whose heap is that of the caller, with the world of the
target passed from the caller world to the root world (`WarmRoot`), the cells filled at the
caller's root frame (`RootFrame.OnceFilled.of_warm`), and the calls of the names of both tables
returning their values (`Primitives.withWarmCells_call_stored`). This holds for every body the check accepts.
-/
theorem BodyProfile.checkRunTaggedCall_taggedStaticsCountedRefines
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {finalHeadroom : Nat}
    {statics : StaticValues} {onces : List (OnceTarget program)}
    {warmModel : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader warmModel}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {runCalls : List (RunCallTarget program runtime projectionIds warmModel)}
    {target :
      TaggedRunCallTarget program runtime projectionIds warmModel
        (fun reserved allocation memory =>
          statics.PlacedAt callee.directContext program.input reserved allocation memory ∧
            (OnceTarget.statics onces statics.value).Warm program.input reserved allocation memory)
        (TablesTagged statics (OnceTarget.statics onces statics.value))}
    {strict : Bool} {witness : BodyWitness} {headroom : Nat}
    (checked :
      profile.checkRunTaggedCall release decHeader callee statics.pointers onces runCalls target
        strict finalHeadroom witness headroom (callee.declaration.params.toList.map Param.fvarId)
        callee.code = true)
    (warmModel_eq :
      primitives.withWarmCells (statics.storedWithCells (OnceTarget.statics onces statics.value)) =
        warmModel)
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
  subst warmModel_eq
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
  have cellsHeld :
      ∀ entry ∈ onces.map OnceTarget.runEntry, state.Persistent (value entry.1) :=
    fun _ member => by
      obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
      exact cellsPersistent _
        (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) found)
  exact
    CountedClightCallReturnAt.of_countedReturnRecursive callee
      (premise := fun reserved allocation memory =>
        ((StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
            allocation memory ∧
          (OnceTarget.statics onces value).Warm program.input reserved allocation memory) ∧
        ∀ entry ∈ onces.map OnceTarget.runEntry,
          RootFrame.OnceFilled (some ⟨reserved, memory, default⟩) program.input
            allocation (value entry.1) entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2)
      (fun _ _ _ ⟨⟨placedAt, cellsWarm⟩, filled⟩ _ _ _ extension =>
        BodyProfile.checkRunTaggedCall_countedReturnRecursive (certified := certified)
          baseContext_eq (by rw [checkedProgramInput]; exact certified.definitionNamesNodup)
          callee.returnTypesReady checked checkedProgramInput directTarget callee.functionNames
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
          (globalsAbsent_sound globals)
          ⟨(StaticValues.PlacedAt.warmTransport _ _ _).and (OnceStatics.Warm.warmTransport _ _),
            (StaticValues.PlacedAt.warmMono _ _ _).and (OnceStatics.Warm.warmMono _ _),
            placedAt.transport extension (Memory.State.PreservesReservedBlocks.refl _ _),
            cellsWarm.transport extension (Memory.State.PreservesReservedBlocks.refl _ _)⟩)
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
        ⟨fun entry found => (persistent entry found).of_keeps fun _ object lookup uncounted =>
            ⟨object, by rw [heap_eq]; exact lookup, uncounted⟩,
          fun entry found => (cellsPersistent entry found).of_keeps fun _ object lookup uncounted =>
            ⟨object, by rw [heap_eq]; exact lookup, uncounted⟩,
          ConstructorsTagged.bindParams bound argumentsTagged tagged⟩⟩
      execution reserved allocation memory argumentValues relation counts reservedValid
      ⟨⟨placed, warm⟩, fun _ member => by
        obtain ⟨target, found, rfl⟩ := List.mem_map.mp member
        obtain ⟨_, initSymbol⟩ :=
          Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
            program.input.definitions target.init target.initDefined
        exact RootFrame.OnceFilled.of_warm warm
          (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) found)
          reservedValid initSymbol⟩

end CertiLean.CompCert.V318.Concrete.Runtime
