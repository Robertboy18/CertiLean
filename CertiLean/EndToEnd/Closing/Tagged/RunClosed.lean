/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Covered.Wrapper
public import CertiLean.Simulation.Concrete.Body.RunClosed
public import CertiLean.Simulation.Concrete.Body.TaggedRunTarget
public import CertiLean.Simulation.Concrete.Heap.Covered.Above

import all Lean.Compiler.LCNF.Basic

/-!
# Tagged run call targets of the warm closed model of a module

The warm closed model of a module `P` beside a table of statics and a table of once cells is
`(Source.Model.prims.withWarmCells stored).closeCallsAt globals P`, where `stored` gives the names
of both tables their values: a call of a declaration of `P` runs its body, a read of a table
returns its value and leaves the state unchanged (`WarmCellRead`), and every other call is a
modeled extern. For every program and module whose declarations have no stored value:

* `Primitives.withWarmCells_of_reads`, `Primitives.withWarmCells_closeCallsAt`: the warm closed
  model is its own `withWarmCells stored`, so the claims stated over `withWarmCells stored`
  (`TaggedStaticsCountedRefines`) speak of its runs.
* `warmClosed_heapBelowNext`: its calls keep the heap below its next address
  (`closeCallsAt_heapBelowNextWith`); `warmClosed_reads`: its reads of the tables leave the state
  unchanged.
* `StaticValues.PlacedAt.of_functionInfo`: placed statics are placed at the signatures of every
  direct context with the same function signatures.
* `RunCasesReady.keepsWith`, `RunCasesReady.persistentWith`: a run after object `cases` keeps the
  caller's frame and every persistent value, as its run does (`LocalsRunReady.keepsWith`,
  `LocalsRunReady.persistentWith`), since the `cases` change no state.
* `TaggedRunCallTarget.ofClosedCases`: the tagged run call target of a function of the module
  whose body passes the strict `checkRunCases` beside both tables: its calls are its body runs, and
  they run from the `TablesTagged` callers and the caller worlds that place the statics and hold
  the cells warm (`BodyProfile.checkRunCases_taggedStaticsCountedRefines` through
  `ConstructorsTagged.enter`).
* `BodyProfile.checkRunTaggedCall_closedCases`: every function of the module whose body passes
  `checkRunTaggedCall` against such a target, on its parameters, all owned, has
  `TaggedStaticsCountedRefines` in the warm closed model
  (`BodyProfile.checkRunTaggedCall_taggedStaticsCountedRefines`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation

namespace CertiLean.Runtime

/-- A model whose calls of the names with a stored value in `cells` are the warm reads of `cells`
is its own `withWarmCells cells`. -/
theorem Primitives.withWarmCells_of_reads {primitives : Primitives}
    {cells : Lean.Name → Option Value}
    (reads : ∀ name, (cells name).isSome = true → primitives.call name = WarmCellRead cells name) :
    primitives.withWarmCells cells = primitives := by
  have call_eq :
      (fun name arguments state state' result =>
        if (cells name).isSome then WarmCellRead cells name arguments state state' result
        else primitives.call name arguments state state' result) = primitives.call := by
    funext name arguments state state' result
    by_cases stored : (cells name).isSome = true
    · rw [ite_eq_left stored, reads name stored]
    · rw [ite_eq_right stored]
  unfold Primitives.withWarmCells
  rw [call_eq]

/-- **The warm closed model is its own warm model.** When no declaration of `P` has a stored value
in `cells`, the closed model of `P` over `primitives.withWarmCells cells` is its own
`withWarmCells cells`: a closed call of a stored name is no body run, so it is the warm read
(`Source.closedCall_cases`, `Source.closedCall_prim`). It holds for every module and model. -/
theorem Primitives.withWarmCells_closeCallsAt {primitives : Primitives} {globals : GlobalInfo}
    {P : List (Decl .impure)} {cells : Lean.Name → Option Value}
    (unstored : ∀ declaration ∈ P, cells declaration.name = none) :
    ((primitives.withWarmCells cells).closeCallsAt globals P).withWarmCells cells =
      (primitives.withWarmCells cells).closeCallsAt globals P :=
  Primitives.withWarmCells_of_reads fun name stored => by
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp stored
    funext arguments state state' result
    apply propext
    constructor
    · intro called
      rcases Source.closedCall_cases called with primitive | ⟨declaration, member, named, _⟩
      · rwa [Primitives.withWarmCells_call_stored found] at primitive
      · rw [← named, unstored declaration member] at found
        cases found
    · intro read
      apply Source.closedCall_prim
      rw [Primitives.withWarmCells_call_stored found]
      exact read

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- Every call of the warm closed model of a module keeps the heap below its next address: a warm
read leaves the state unchanged, an extern keeps it by `Source.Model.Prim.frame`
(`closeCallsAt_heapBelowNextWith`). -/
theorem warmClosed_heapBelowNext {globals : GlobalInfo} {P : List (Decl .impure)}
    {cells : Name → Option CertiLean.Runtime.Value} {name : Name}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (called :
      ((Source.Model.prims.withWarmCells cells).closeCallsAt globals P).call name values state
        finalState result)
    (below : state.HeapBelowNext) : finalState.HeapBelowNext :=
  closeCallsAt_heapBelowNextWith (call := (Source.Model.prims.withWarmCells cells).call)
    (fun call below => by
      unfold CertiLean.Runtime.Primitives.withWarmCells at call
      dsimp only at call
      split at call
      · cases call
        exact below
      · exact (Source.Model.Prim.frame below call).2.1)
    called below

/-- Every call of the warm closed model of a module whose declarations have no stored value at the
name of an entry of the table of statics or of the table of once cells of `onces` leaves the state
unchanged: it is the warm read of the entry (`Primitives.withWarmCells_closeCallsAt`). -/
theorem warmClosed_reads {program : CheckedProgram} {globals : GlobalInfo}
    {P : List (Decl .impure)} {statics : StaticValues} {onces : List (OnceTarget program)}
    (unstored :
      ∀ declaration ∈ P,
        statics.storedWithCells (OnceTarget.statics onces statics.value) declaration.name = none) :
    ∀ name ∈ statics.pointers.map Prod.fst ++ (onces.map OnceTarget.runEntry).map Prod.fst,
      ∀ {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        ((Source.Model.prims.withWarmCells
              (statics.storedWithCells (OnceTarget.statics onces statics.value))).closeCallsAt
            globals P).call name arguments state finalState result → finalState = state := by
  obtain ⟨pointers, value⟩ := statics
  intro name member arguments state finalState result called
  have found :
      ∃ stored,
        (StaticValues.mk pointers value).storedWithCells (OnceTarget.statics onces value) name =
          some stored := by
    rcases List.mem_append.mp member with static | cell
    · obtain ⟨⟨_, _⟩, entry, rfl⟩ := List.mem_map.mp static
      exact ⟨_, StaticValues.storedWithCells_of_static entry⟩
    · obtain ⟨_, entry, rfl⟩ := List.mem_map.mp cell
      obtain ⟨target, found, rfl⟩ := List.mem_map.mp entry
      exact ⟨_, StaticValues.storedWithCells_of_cell
        (List.mem_map_of_mem (f := fun target => (target.name, target.slot, target.cell)) found)⟩
  obtain ⟨_, found⟩ := found
  rw [← CertiLean.Runtime.Primitives.withWarmCells_closeCallsAt unstored,
    CertiLean.Runtime.Primitives.withWarmCells_call_stored found] at called
  cases called
  rfl

/-- Statics placed at the signatures of a direct context are placed at the signatures of every
direct context with the same function signatures: `PlacedAt` reads a context only through
`requireFunction`. -/
theorem StaticValues.PlacedAt.of_functionInfo {context context' : Direct.Context}
    {input : Clight.ProgramInput} {statics : StaticValues} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    (same : context'.functionInfo = context.functionInfo)
    (placed : statics.PlacedAt context input reserved allocation memory) :
    statics.PlacedAt context' input reserved allocation memory := by
  have required :
      ∀ name, Direct.requireFunction context' name = Direct.requireFunction context name := by
    intro name
    unfold Direct.requireFunction
    rw [same]
  intro entry member
  obtain ⟨block, word, symbol, reservedBlock, typed, load, related⟩ := placed entry member
  exact ⟨block, word, symbol, reservedBlock,
    fun info found => typed info (by rw [← required]; exact found), load, related⟩

section Cases

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {finalHeadroom headroom : Nat} {owned borrowed : List FVarId}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}

/-- **Runs after object `cases` keep their caller's frame.** `LocalsRunReady.keepsWith` for a
strict `RunCasesReady` body at tables whose reads leave the state unchanged: each `cases` runs the
selected alternative from the same state. It holds for every program, code and frame. -/
theorem RunCasesReady.keepsWith
    (ready :
      RunCasesReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells true headroom owned borrowed extra code)
    (reads :
      ∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
        ∀ {arguments : List CertiLean.Runtime.Value}
          {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          primitives.call name arguments state finalState result → finalState = state)
    {joins : JoinEnv} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value}
    (fact : CertiLean.Runtime.OwnedPersistentReady owned borrowed [] state)
    (frameReady :
      CertiLean.Runtime.CountedArgumentsReady (owned.filterMap state.read ++ frame) state)
    (fits : CountsFit headroom state)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Runtime.CountedArgumentsReady (result :: frame) finalState ∧
      CountsFit finalHeadroom finalState := by
  induction ready generalizing state with
  | run ready => exact ready.keepsWith reads fact frameReady fits execution
  | objectCases _ _ _ _ _ ih =>
      obtain ⟨_, _, _, _, _, selection, bodyExecution⟩ :=
        (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
      exact ih alternative member fact frameReady fits bodyExecution

/-- **Runs after object `cases` keep persistent values.** `LocalsRunReady.persistentWith` for a
`RunCasesReady` body at tables whose reads leave the state unchanged, when every call keeps the
heap below its next address: each `cases` runs the selected alternative from the same state. It
holds for every program and code. -/
theorem RunCasesReady.persistentWith {strict : Bool}
    (ready :
      RunCasesReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed extra code)
    (reads :
      ∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
        ∀ {arguments : List CertiLean.Runtime.Value}
          {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          primitives.call name arguments state finalState result → finalState = state)
    (callBelow :
      ∀ {name values state finalState result},
        primitives.call name values state finalState result →
          CertiLean.Runtime.State.HeapBelowNext state →
            CertiLean.Runtime.State.HeapBelowNext finalState)
    {joins : JoinEnv} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (below : state.HeapBelowNext)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState)) :
    finalState.HeapBelowNext ∧ ∀ value, state.Persistent value → finalState.Persistent value := by
  induction ready generalizing state with
  | run ready => exact ready.persistentWith reads callBelow below execution
  | objectCases _ _ _ _ _ ih =>
      obtain ⟨_, _, _, _, _, selection, bodyExecution⟩ :=
        (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
      exact ih alternative member below bodyExecution

end Cases

/-- **The tagged run call target of a cases member of the module.** For a generated function
`callee` whose declaration is a member of a list `P` of declarations with distinct names and no
stored value in the tables, whose name the modeled externs answer only on no arguments, and whose
body passes the strict `checkRunCases` beside the statics `statics` and the once cells of `onces`
on its parameters from `headroom` to `finalHeadroom` in the warm closed model
`(Source.Model.prims.withWarmCells stored).closeCallsAt globals P`, at a runtime with the
object-tag layer `layer`: the tagged run call target of that model whose calls are the body runs
of `callee`, from the `TablesTagged` callers and the caller worlds that place the statics at the
signatures of a direct context `context` with the function signatures of the module and hold the
cells warm. Its calls run by `BodyProfile.checkRunCases_taggedStaticsCountedRefines` (the model is
its own warm model, `Primitives.withWarmCells_closeCallsAt`; the entry frame is
`ConstructorsTagged` by `ConstructorsTagged.enter`; the arguments, values of locals, hold
constructor values), keep the caller's frame by `RunCasesReady.keepsWith` and persistent values by
`RunCasesReady.persistentWith`. It holds for every program, module and callee. -/
noncomputable def TaggedRunCallTarget.ofClosedCases
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)}
    {statics : StaticValues} {onces : List (OnceTarget program)}
    {callee : GeneratedCallee program runtime}
    {runCalls :
      List
        (RunCallTarget program runtime projectionIds
          ((Source.Model.prims.withWarmCells
            (statics.storedWithCells (OnceTarget.statics onces statics.value))).closeCallsAt
              globals P))}
    {profile :
      BodyProfile program runtime projectionIds runtimeHeader
        ((Source.Model.prims.withWarmCells
          (statics.storedWithCells (OnceTarget.statics onces statics.value))).closeCallsAt
            globals P)}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {witness : BodyWitness} {headroom finalHeadroom : Nat} {context : Direct.Context}
    (layer : ObjectTagLayer program runtime)
    (checked :
      profile.checkRunCases release decHeader callee statics.pointers onces runCalls true
        finalHeadroom headroom (callee.declaration.params.toList.map Param.fvarId) [] witness
        callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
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
    (globalsOk : globalsAbsent program callee.lowered.function = true)
    (cellsTyped :
      ∀ target ∈ onces,
        GeneratedValueType (statics.value target.name) (.const target.typeName []))
    {identifier : Clight.Ident}
    (member :
      (identifier, .function (.internal callee.lowered.function)) ∈ program.input.definitions)
    (declared : callee.declaration ∈ P) (namesNodup : (P.map (·.name)).Nodup)
    (unstored :
      ∀ declaration ∈ P,
        statics.storedWithCells (OnceTarget.statics onces statics.value) declaration.name = none)
    (notPrimitive :
      ∀ {values state finalState result},
        Source.Model.prims.call callee.declaration.name values state finalState result →
          values = [])
    (contextInfo : context.functionInfo = (resolved.context runtimeBoundary).functionInfo) :
    TaggedRunCallTarget program runtime projectionIds
      ((Source.Model.prims.withWarmCells
        (statics.storedWithCells (OnceTarget.statics onces statics.value))).closeCallsAt globals P)
      (fun reserved allocation memory =>
        statics.PlacedAt context program.input reserved allocation memory ∧
          (OnceTarget.statics onces statics.value).Warm program.input reserved allocation memory)
      (TablesTagged statics (OnceTarget.statics onces statics.value)) :=
  have warm_eq := CertiLean.Runtime.Primitives.withWarmCells_closeCallsAt
    (primitives := Source.Model.prims) (globals := globals) unstored
  have ready :=
    BodyProfile.checkRunCases_sound (certified := certified) baseContext_eq
      (by rw [checkedProgramInput]; exact certified.definitionNamesNodup)
      callee.returnTypesReady checked
  have claim :=
    BodyProfile.checkRunCases_taggedStaticsCountedRefines (certified := certified) layer checked
      checkedProgramInput baseContext_eq callee.parametersNodup notLocal cellsNotLocal globalsOk
      cellsTyped
  have infoEq : callee.directContext.functionInfo = context.functionInfo := by
    rw [callee.context_eq, baseContext_eq, contextInfo]
  { declaration := callee.declaration
    identifier := identifier
    function := callee.lowered.function
    member := member
    definitionNamesNodup := definitionNamesNodup_of certified checkedProgramInput
    headroom := headroom
    finalHeadroom := finalHeadroom
    calls :=
      RunCallTarget.bodyRuns
        ((Source.Model.prims.withWarmCells
          (statics.storedWithCells (OnceTarget.statics onces statics.value))).closeCallsAt
            globals P)
        callee.declaration callee.code
    covers := fun called =>
      RunCallTarget.closed_covers declared callee.value namesNodup
        (fun primitive => by
          rw [CertiLean.Runtime.Primitives.withWarmCells_call_other
            (unstored _ declared)] at primitive
          exact notPrimitive primitive)
        called
    keeps :=
      RunCallTarget.bodyRuns_keepsWith
        (fun fact frameReady fits execution =>
          ready.keepsWith (warmClosed_reads unstored) fact frameReady fits execution)
        callee.parametersNodup
    callRun := fun called typed entry tagged locals => by
      obtain ⟨_, entryState, bodyState, bound, execution, rfl⟩ := called
      exact CountedClightCallReturnAt.callRunAbove
        (fun _ _ _ ⟨placed, cellsWarm⟩ _ => ⟨placed.of_functionInfo infoEq, cellsWarm⟩)
        (claim _ _ entryState _ bodyState entry tagged.tagged.enter
          (fun argument found => by
            obtain ⟨fvarId, read⟩ := locals argument found
            exact (tagged.tagged.locals read).of_heap_eq (by rfl))
          tagged.pointers tagged.cells typed (by rw [warm_eq]; exact bound)
          (by rw [warm_eq]; exact execution))
    callPersistent := fun called below persists =>
      RunCallTarget.bodyRuns_persistentWith
        (fun execution entryBelow =>
          (ready.persistentWith (warmClosed_reads unstored)
            (fun called below => warmClosed_heapBelowNext called below) entryBelow
            execution).2)
        called below persists }

/-- **A function of the module that calls a cases member refines it (compiler IR → C refinement).** In the
warm closed model of a module `P` whose declarations have no stored value in the tables, every
generated function `caller` whose body `let y := f xs; next` passes `checkRunTaggedCall` beside
the statics `statics` and the once cells of `onces`, on its parameters, all owned, against the
tagged run call target `TaggedRunCallTarget.ofClosedCases` of a member `callee` of `P` (at the
direct context of `caller`), has `TaggedStaticsCountedRefines` from `headroom` to
`finalHeadroom`: `BodyProfile.checkRunTaggedCall_taggedStaticsCountedRefines` in the model that is
its own warm model (`Primitives.withWarmCells_closeCallsAt`). It holds for every program, module,
caller and member. -/
theorem BodyProfile.checkRunTaggedCall_closedCases
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)}
    {statics : StaticValues} {onces : List (OnceTarget program)}
    {caller callee : GeneratedCallee program runtime}
    {runCalls calleeRunCalls :
      List
        (RunCallTarget program runtime projectionIds
          ((Source.Model.prims.withWarmCells
            (statics.storedWithCells (OnceTarget.statics onces statics.value))).closeCallsAt
              globals P))}
    {profile calleeProfile :
      BodyProfile program runtime projectionIds runtimeHeader
        ((Source.Model.prims.withWarmCells
          (statics.storedWithCells (OnceTarget.statics onces statics.value))).closeCallsAt
            globals P)}
    {release calleeRelease : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader calleeDecHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {witness calleeWitness : BodyWitness}
    {strict : Bool} {headroom finalHeadroom calleeHeadroom calleeFinalHeadroom : Nat}
    (layer : ObjectTagLayer program runtime)
    (calleeChecked :
      calleeProfile.checkRunCases calleeRelease calleeDecHeader callee statics.pointers onces
        calleeRunCalls true calleeFinalHeadroom calleeHeadroom
        (callee.declaration.params.toList.map Param.fvarId) [] calleeWitness callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (calleeBaseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (calleeNotLocal :
      ∀ entry ∈ statics.pointers,
        entry.2 ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst)
    (calleeCellsNotLocal :
      ∀ target ∈ onces,
        ∀ identifier ∈ [target.ids.once, target.slot, target.cell, target.init],
          identifier ∉
            (callee.lowered.function.parameters ++ callee.lowered.function.variables).map
              Prod.fst)
    (calleeGlobals : globalsAbsent program callee.lowered.function = true)
    (cellsTyped :
      ∀ target ∈ onces,
        GeneratedValueType (statics.value target.name) (.const target.typeName []))
    {identifier : Clight.Ident}
    (member :
      (identifier, .function (.internal callee.lowered.function)) ∈ program.input.definitions)
    (declared : callee.declaration ∈ P) (namesNodup : (P.map (·.name)).Nodup)
    (unstored :
      ∀ declaration ∈ P,
        statics.storedWithCells (OnceTarget.statics onces statics.value) declaration.name = none)
    (notPrimitive :
      ∀ {values state finalState result},
        Source.Model.prims.call callee.declaration.name values state finalState result →
          values = [])
    (baseContext_eq : caller.baseContext = resolved.context runtimeBoundary)
    (checked :
      profile.checkRunTaggedCall release decHeader caller statics.pointers onces runCalls
        (TaggedRunCallTarget.ofClosedCases (context := caller.directContext) layer calleeChecked
          checkedProgramInput calleeBaseContext_eq calleeNotLocal calleeCellsNotLocal
          calleeGlobals cellsTyped member declared namesNodup unstored notPrimitive
          (by rw [caller.context_eq, baseContext_eq]))
        strict finalHeadroom witness headroom (caller.declaration.params.toList.map Param.fvarId)
        caller.code = true)
    (notLocal :
      ∀ entry ∈ statics.pointers,
        entry.2 ∉
          (caller.lowered.function.parameters ++ caller.lowered.function.variables).map Prod.fst)
    (cellsNotLocal :
      ∀ target ∈ onces,
        ∀ identifier ∈ [target.ids.once, target.slot, target.cell, target.init],
          identifier ∉
            (caller.lowered.function.parameters ++ caller.lowered.function.variables).map
              Prod.fst)
    (globalsOk : globalsAbsent program caller.lowered.function = true) :
    TaggedStaticsCountedRefines program runtime projectionIds
      ((Source.Model.prims.withWarmCells
        (statics.storedWithCells (OnceTarget.statics onces statics.value))).closeCallsAt globals P)
      caller.directContext statics (OnceTarget.statics onces statics.value)
      caller.lowered.function caller.declaration caller.code headroom finalHeadroom :=
  BodyProfile.checkRunTaggedCall_taggedStaticsCountedRefines (certified := certified) checked
    (CertiLean.Runtime.Primitives.withWarmCells_closeCallsAt unstored) checkedProgramInput
    baseContext_eq caller.parametersNodup notLocal cellsNotLocal globalsOk cellsTyped

end CertiLean.CompCert.V318.Concrete.Runtime
